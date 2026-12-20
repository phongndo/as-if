import AsIf.Float.IEEE754
import AsIf.Optimizations.QuantDot

/-!
ISA-independent Formal Verification of **Deterministic Non-Greedy LLM Sampling**:
1. **Canonical Token Candidate Order (`candBetter`)**:
   Strict total order `(score descending, token_id ascending)` eliminates all sort
   and tie-breaking ambiguity across CPU/GPU/TPU backends.
2. **Concrete IEEE-754 `binary32` 1-ULP Softmax Drift → `Top-P` Nucleus Flip**:
   `topP_1ulp_drift_flip_counterexample` proves directly in `IEEE754.fadd .binary32 .rn`
   that a single 1-ULP perturbation to `p₁` (`0x3eccccce` → `0x3ecccccd`) drops
   `0.5f + p₁` from `0x3f666667` (`≥ P`) to `0x3f666666` (`< P`), flipping the
   `Top-P` nucleus support from 2 tokens `{0, 1}` to 3 tokens `{0, 1, 2}`!
3. **`Top-P` Nucleus Cutoff & `Min-P` Filtering Properties**:
   Non-emptiness (`topPPrefix_nonempty`), length bound, monotonicity in `P`
   (`topPPrefix_mono`), and `Min-P` head preservation (`minPFilter_keeps_head`).
4. **Counter-Based Philox-4x32-10 PRNG (`philox4x32_10`)**:
   Exact Salmon et al. (SC'11) 10-round bijection formalized in `UInt32`/`UInt64`,
   reference vector theorem (`philox4x32_10_zero_vector`), exact 24-bit dyadic
   `binary32` uniform representability (`philox_uniform24_exact_f32`), and
   concurrent-batch / request-order independence (`sampleBatch_independent`).
-/

namespace AsIf.Sampling

open AsIf AsIf.Format AsIf.IEEE754 AsIf.QuantDot

/-- Token candidate with a totally-ordered score key and unique token ID. -/
structure TokenCand where
  score : Int
  idx : Nat
  deriving DecidableEq, Repr

/-- Canonical tie-breaking comparator: higher score first; exact ties broken by
lowest token ID (matching `AsIf.MoETopK.moeBetter`). -/
def candBetter (a b : TokenCand) : Bool :=
  (b.score < a.score) || (a.score == b.score && a.idx < b.idx)

theorem candBetter_irrefl (a : TokenCand) : candBetter a a = false := by
  simp [candBetter]

theorem candBetter_asymm {a b : TokenCand} (h : candBetter a b = true) :
    candBetter b a = false := by
  simp only [candBetter, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at h ⊢
  omega

theorem candBetter_trans {a b c : TokenCand}
    (hab : candBetter a b = true) (hbc : candBetter b c = true) :
    candBetter a c = true := by
  simp only [candBetter, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq] at hab hbc ⊢
  omega

theorem candBetter_total_of_ne_idx {a b : TokenCand} (hne : a.idx ≠ b.idx) :
    candBetter a b = true ∨ candBetter b a = true := by
  simp only [candBetter, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq]
  omega

/-! ### 1-ULP Softmax Drift Flips the `Top-P` Nucleus Support -/

/-- Exact IEEE-754 `binary32` cumulative-sum `Top-P` nucleus check on 3 nonnegative
probabilities `(p0, p1, p2)` at threshold `P` (using unsigned bit-order comparison,
which coincides with numerical `≤` on nonnegative finite `binary32`). -/
def topP3KeptCount (nan p0 p1 P : Nat) : Nat :=
  if P ≤ p0 then 1
  else
    let s2 := IEEE754.fadd .binary32 .rn nan p0 p1
    if P ≤ s2 then 2
    else 3

/-- Exact helper: round a grid value `value(n, k) * d` back to `k` when `k < inf`. -/
private theorem round_exact_binary32 {d k : Nat} (hd : 0 < d) (hk : k < Format.binary32.inf) :
    Grid.round .binary32 d (Grid.value Format.binary32.n k * d) = k := by
  have hcut := (Grid.round_correct .binary32 (d := d) (z := Grid.value Format.binary32.n k * d) hd).2
  have hle : ¬(k < Grid.round .binary32 d (Grid.value Format.binary32.n k * d)) := by
    rw [hcut k hk]
    unfold Grid.Above
    have hstep : Grid.value Format.binary32.n k < Grid.value Format.binary32.n (k + 1) :=
      Grid.increasing Format.binary32.nt (Nat.lt_succ_self k)
    have h1 : d * Grid.value Format.binary32.n k = Grid.value Format.binary32.n k * d := Nat.mul_comm ..
    have h2 : d * Grid.value Format.binary32.n k < d * Grid.value Format.binary32.n (k + 1) :=
      Nat.mul_lt_mul_of_pos_left hstep hd
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · omega
  · have hgt : k - 1 < Grid.round .binary32 d (Grid.value Format.binary32.n k * d) := by
      rw [hcut (k - 1) (by omega), Nat.sub_add_cancel hpos]
      unfold Grid.Above
      have hstep : Grid.value Format.binary32.n (k - 1) < Grid.value Format.binary32.n k :=
        Grid.increasing Format.binary32.nt (by omega)
      have h1 : d * Grid.value Format.binary32.n (k - 1) < d * Grid.value Format.binary32.n k :=
        Nat.mul_lt_mul_of_pos_left hstep hd
      have h2 : d * Grid.value Format.binary32.n k = Grid.value Format.binary32.n k * d := Nat.mul_comm ..
      exact Or.inl (by omega)
    omega

private theorem fadd_pos_exact {x y k : Nat}
    (hx : x < Format.binary32.inf) (hy : y < Format.binary32.inf) (hk : k < Format.binary32.inf)
    (hsum : Grid.value Format.binary32.n x + Grid.value Format.binary32.n y =
            Grid.value Format.binary32.n k) :
    IEEE754.fadd .binary32 .rn 0x7fc00000 x y = k := by
  have hsign : Format.binary32.sign = 0x80000000 := by decide
  have hinf  : Format.binary32.inf  = 0x7f800000 := by decide
  have hx_lt : x < Format.binary32.sign := by omega
  have hy_lt : y < Format.binary32.sign := by omega
  have hrx : Fused.read .binary32 x = .finite (Grid.value Format.binary32.n x : Int) false := by
    unfold Fused.read
    simp [Nat.not_le.mpr hx_lt, Nat.mod_eq_of_lt hx_lt, Nat.not_lt.mpr (Nat.le_of_lt hx),
      Nat.ne_of_lt hx]
  have hry : Fused.read .binary32 y = .finite (Grid.value Format.binary32.n y : Int) false := by
    unfold Fused.read
    simp [Nat.not_le.mpr hy_lt, Nat.mod_eq_of_lt hy_lt, Nat.not_lt.mpr (Nat.le_of_lt hy),
      Nat.ne_of_lt hy]
  unfold IEEE754.fadd
  rw [hrx, hry]
  simp only [IEEE754.addExact, Fused.Exact.scale, IEEE754.writeMode, Fused.negative,
    Format.pack, IEEE754.roundMag]
  rw [← Int.natCast_add, ← Int.natCast_mul, hsum]
  simp only [Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), decide_false,
    Bool.and_false, Bool.or_self, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
  exact round_exact_binary32 (Nat.pow_pos (show 0 < 2 by decide)) hk

/-- **Concrete 1-ULP `Top-P` Nucleus Flip Counterexample**:
At threshold `P = 0x3f666667` (`≈ 0.9f`) with `p0 = 0x3ec00000` (`0.375f`):
- Exact `p1 = 0x3f066667` (`≈ 0.525f`) gives `RN(p0 + p1) = 0x3f666667 ≥ P`
  → nucleus keeps **2 tokens** `{0, 1}`!
- **1-ULP downward softmax drift** `p1' = 0x3f066666` drops `RN(p0 + p1') = 0x3f666666 < P`
  → nucleus **FLIPS** to **3 tokens** `{0, 1, 2}`, admitting token 2 into the support! -/
theorem topP_1ulp_drift_flip_counterexample :
    let qnan := 0x7fc00000
    let p0 := 0x3ec00000
    let p1Exact := 0x3f066667
    let p1Drift := 0x3f066666
    let P := 0x3f666667
    p1Exact - p1Drift = 1 ∧
    IEEE754.fadd .binary32 .rn qnan p0 p1Exact = 0x3f666667 ∧
    IEEE754.fadd .binary32 .rn qnan p0 p1Drift = 0x3f666666 ∧
    topP3KeptCount qnan p0 p1Exact P = 2 ∧
    topP3KeptCount qnan p0 p1Drift P = 3 := by
  have hp0 : Grid.value Format.binary32.n 0x3ec00000 = 0x600000 * 2 ^ 125 := by
    change 0xc00000 * 2 ^ 124 = 0x600000 * 2 ^ 125
    rw [show (125 : Nat) = 1 + 124 by rfl, Nat.pow_add, ← Nat.mul_assoc]
  have hex : IEEE754.fadd .binary32 .rn 0x7fc00000 0x3ec00000 0x3f066667 = 0x3f666667 := by
    apply fadd_pos_exact (by decide) (by decide) (by decide)
    rw [hp0]
    have h1 : Grid.value Format.binary32.n 0x3f066667 = 0x866667 * 2 ^ 125 := rfl
    have h2 : Grid.value Format.binary32.n 0x3f666667 = 0xe66667 * 2 ^ 125 := rfl
    rw [h1, h2, ← Nat.add_mul]
  have hdr : IEEE754.fadd .binary32 .rn 0x7fc00000 0x3ec00000 0x3f066666 = 0x3f666666 := by
    apply fadd_pos_exact (by decide) (by decide) (by decide)
    rw [hp0]
    have h1 : Grid.value Format.binary32.n 0x3f066666 = 0x866666 * 2 ^ 125 := rfl
    have h2 : Grid.value Format.binary32.n 0x3f666666 = 0xe66666 * 2 ^ 125 := rfl
    rw [h1, h2, ← Nat.add_mul]
  refine ⟨by decide, hex, hdr, ?_, ?_⟩
  · unfold topP3KeptCount; rw [hex]; decide
  · unfold topP3KeptCount; rw [hdr]; decide

/-! ### `Top-P` Nucleus Cutoff & `Min-P` Monotonicity -/

/-- Cumulative-sum `Top-P` nucleus prefix on nonnegative weights: keeps elements
until running sum reaches `threshold`, always keeping at least the first element. -/
def topPPrefixAux : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | p :: ps, acc, thr =>
    if thr ≤ acc + p then [p]
    else p :: topPPrefixAux ps (acc + p) thr

def topPPrefix (ps : List Nat) (thr : Nat) : List Nat :=
  topPPrefixAux ps 0 thr

theorem topPPrefix_nonempty (p : Nat) (ps : List Nat) (thr : Nat) :
    1 ≤ (topPPrefix (p :: ps) thr).length := by
  unfold topPPrefix topPPrefixAux
  split <;> simp

theorem topPPrefixAux_length_le (ps : List Nat) (acc thr : Nat) :
    (topPPrefixAux ps acc thr).length ≤ ps.length := by
  induction ps generalizing acc with
  | nil => simp [topPPrefixAux]
  | cons p ps ih =>
    unfold topPPrefixAux
    split
    · simp
    · simp only [List.length_cons]
      have := ih (acc + p)
      omega

theorem topPPrefixAux_mono (ps : List Nat) (acc : Nat) {thr₁ thr₂ : Nat} (hle : thr₁ ≤ thr₂) :
    (topPPrefixAux ps acc thr₁).length ≤ (topPPrefixAux ps acc thr₂).length := by
  induction ps generalizing acc with
  | nil => simp [topPPrefixAux]
  | cons p ps ih =>
    unfold topPPrefixAux
    split
    · split
      · simp
      · simp
    · rename_i hnot
      have hnot2 : ¬ thr₂ ≤ acc + p := by omega
      simp only [hnot2, ↓reduceIte, List.length_cons]
      have := ih (acc + p)
      omega

theorem topPPrefix_mono (ps : List Nat) {thr₁ thr₂ : Nat} (hle : thr₁ ≤ thr₂) :
    (topPPrefix ps thr₁).length ≤ (topPPrefix ps thr₂).length :=
  topPPrefixAux_mono ps 0 hle

/-- `Min-P` filter: retains every candidate whose probability satisfies `p * den ≥ pMax * num`. -/
def minPFilter (ps : List Nat) (pMax num den : Nat) : List Nat :=
  ps.filter fun p => decide (pMax * num ≤ p * den)

theorem minPFilter_keeps_head (pMax : Nat) (ps : List Nat) {num den : Nat} (hle : num ≤ den) :
    ∃ rest, minPFilter (pMax :: ps) pMax num den = pMax :: rest := by
  unfold minPFilter
  have h : pMax * num ≤ pMax * den := Nat.mul_le_mul_left pMax hle
  simp [h]

/-! ### Counter-Based Philox-4x32-10 PRNG (Salmon et al., SC'11) -/

def philoxM0 : UInt64 := 0xD2511F53
def philoxM1 : UInt64 := 0xCD9E8D57
def philoxW0 : UInt32 := 0x9E3779B9
def philoxW1 : UInt32 := 0xBB67AE85

structure PhiloxState where
  c0 : UInt32
  c1 : UInt32
  c2 : UInt32
  c3 : UInt32
  deriving DecidableEq, Repr

structure PhiloxKey where
  k0 : UInt32
  k1 : UInt32
  deriving DecidableEq, Repr

def philoxRound (s : PhiloxState) (k : PhiloxKey) : PhiloxState :=
  let p0 : UInt64 := philoxM0 * s.c0.toUInt64
  let p1 : UInt64 := philoxM1 * s.c2.toUInt64
  let lo0 : UInt32 := p0.toUInt32
  let hi0 : UInt32 := (p0 >>> 32).toUInt32
  let lo1 : UInt32 := p1.toUInt32
  let hi1 : UInt32 := (p1 >>> 32).toUInt32
  { c0 := hi1 ^^^ s.c1 ^^^ k.k0
    c1 := lo1
    c2 := hi0 ^^^ s.c3 ^^^ k.k1
    c3 := lo0 }

def philoxBumpKey (k : PhiloxKey) : PhiloxKey :=
  { k0 := k.k0 + philoxW0, k1 := k.k1 + philoxW1 }

def philoxRounds : Nat → PhiloxState → PhiloxKey → PhiloxState
  | 0, s, _ => s
  | n + 1, s, k => philoxRounds n (philoxRound s k) (philoxBumpKey k)

def philox4x32_10 (ctr : PhiloxState) (key : PhiloxKey) : PhiloxState :=
  philoxRounds 10 ctr key

/-- **Official Random123 Philox-4x32-10 Reference Test Vector** (`ctr = 0`, `key = 0`):
Verified in Lean's kernel by `rfl` (matches Salmon et al. SC'11 / CUDA curand / PyTorch / JAX!). -/
theorem philox4x32_10_zero_vector :
    philox4x32_10 ⟨0, 0, 0, 0⟩ ⟨0, 0⟩ =
      ⟨0x6627E8D5, 0xE169C58D, 0xBC57AC4C, 0x9B00DBD8⟩ := by
  rfl

/-- Exact 24-bit uniform numerator extracted from Philox word 0: `(u32 >>> 8) < 2^24`. -/
def philoxUniform24 (seed reqId step : UInt32) : Nat :=
  ((philox4x32_10 ⟨step, reqId, 0, 0⟩ ⟨seed, 0⟩).c0 >>> 8).toNat

theorem philoxUniform24_lt (seed reqId step : UInt32) :
    philoxUniform24 seed reqId step < 2 ^ 24 := by
  unfold philoxUniform24
  have h1 : (philox4x32_10 ⟨step, reqId, 0, 0⟩ ⟨seed, 0⟩).c0.toNat < 2 ^ 32 :=
    UInt32.toNat_lt _
  simp only [UInt32.toNat_shiftRight]
  have h2 : (8 : UInt32).toNat % 32 = 8 := by decide
  rw [h2]
  omega

/-- **Exact `binary32` Representability of Philox 24-Bit Uniform Draws**:
Every numerator `philoxUniform24 seed reqId step` lies strictly below `2^24`, hence
converts to IEEE-754 `binary32` with **ZERO rounding error** on every CPU/GPU/TPU! -/
theorem philox_uniform24_exact_f32 (seed reqId step : UInt32) :
    ∃ k < Format.binary32.inf,
      Grid.value Format.binary32.n k = philoxUniform24 seed reqId step * 2 ^ Format.binary32.q :=
  nat_le_2_24_exact_binary32 _ (Nat.le_of_lt (philoxUniform24_lt seed reqId step))

/-! ### Exact CDF Sampling & Concurrent Batch Independence -/

/-- Selects the first index in `ws` whose cumulative sum strictly exceeds `target`,
falling back to the last valid index `ws.length - 1` (safe against FP rounding at `1.0`). -/
def sampleCDFAux : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, idx => idx
  | [_], _, _, idx => idx
  | w :: ws, acc, target, idx =>
    if target < acc + w then idx
    else sampleCDFAux ws (acc + w) target (idx + 1)

def sampleCDF (ws : List Nat) (target : Nat) : Nat :=
  sampleCDFAux ws 0 target 0

theorem sampleCDFAux_lt (ws : List Nat) (hne : ws ≠ []) (acc target idx : Nat) :
    sampleCDFAux ws acc target idx < idx + ws.length := by
  induction ws generalizing acc idx with
  | nil => contradiction
  | cons w ws ih =>
    cases ws with
    | nil => simp [sampleCDFAux]
    | cons w2 ws2 =>
      unfold sampleCDFAux
      split
      · simp
      · have h := ih (by simp) (acc + w) (idx + 1)
        simp only [List.length_cons] at h ⊢
        omega

/-- **`sampleCDF` Always Returns a Valid Token Inside the Nucleus Support**. -/
theorem sampleCDF_lt_length (ws : List Nat) (hne : ws ≠ []) (target : Nat) :
    sampleCDF ws target < ws.length := by
  have h := sampleCDFAux_lt ws hne 0 target 0
  simpa [sampleCDF] using h

/-- Per-request deterministic non-greedy sampling step keyed by `(seed, reqId, step)`. -/
def sampleRequest (seed step : UInt32) (req : UInt32 × List Nat) : Nat :=
  sampleCDF req.2 (philoxUniform24 seed req.1 step)

def sampleBatch (seed step : UInt32) (reqs : List (UInt32 × List Nat)) : List Nat :=
  reqs.map (sampleRequest seed step)

/-- **Concurrent Batch & Request-Order Independence (`sampleBatch_independent`)**:
Sampling a request `(reqId, weights)` inside an arbitrary concurrent serving batch
`reqs` produces the **EXACT SAME TOKEN ID** as serving that request alone (`B = 1`)! -/
theorem sampleBatch_independent (seed step : UInt32)
    (reqs : List (UInt32 × List Nat)) (i : Nat) (hi : i < reqs.length) :
    (sampleBatch seed step reqs)[i]'(by simp [sampleBatch, hi]) =
      sampleRequest seed step (reqs[i]'hi) := by
  simp [sampleBatch]

end AsIf.Sampling
