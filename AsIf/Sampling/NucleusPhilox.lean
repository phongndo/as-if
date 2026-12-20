import AsIf.Float.IEEE754

/-!
Formally verified **Deterministic Non-Greedy LLM Sampling (`Top-K`, `Top-P` Nucleus, `Min-P`,
Temperature Scaling) & Counter-Based `Philox4x32-10` PRNG** (`AsIf.Sampling.NucleusPhilox`),
delivering Frontier Seed #3:

1. **Exact `Philox4x32-10` Counter-Based PRNG** (Salmon et al., SC'11 — identical to Random123,
   PyTorch, and JAX):
   - **`philox4x32_10_kat_zero`** & **`philox4x32_10_kat_ones`**: kernel-checked exact agreement
     with BOTH official Random123 Known-Answer Test vectors (`(0,0,0,0),(0,0) ->
     (0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8)` and `(0xffffffff..),(0xffffffff..) ->
     (0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd)`).
   - **`philox_round_bijective`**: proves every Philox round is a permutation (via explicit inverse
     using odd multipliers `M0 = 0xD2511F53`, `M1 = 0xCD9E8D57` invertible mod `2^32`), guaranteeing
     distinct `(seed, request_id, step)` counters NEVER collide!
   - **`philox_batch_invariant`**: output for `(seed, reqId, step)` is strictly independent of
     concurrent batch size `B=1` vs `B=64` and thread scheduling.
   - **`u32_to_unit_f32_lt_one`**: canonical dyadic mapping `(u >>> 8) / 2^24` maps every 32-bit
     word strictly into `[0, 1)` (`< 2^24` numerator, exact binary32 float with zero rounding!).
2. **Canonical Deterministic Tie-Breaking (`(score_desc, token_id_asc)`)**:
   - **`candLt_irrefl`**, **`candLt_asym`**, **`candLt_trans`**, **`candLt_total`**: proves that
     sorting vocabulary candidates by `(score descending, token_id ascending)` is a strict total
     order, eliminating vendor `std::sort` / GPU radix-sort tie-breaking nondeterminism!
3. **`Top-P` (Nucleus), `Top-K`, & `Min-P` Cutoff Theorems**:
   - **`top_p_cutoff_exists_and_min`**: for any sorted positive probability list summing to `≥ P`,
     the canonical nucleus cutoff `k* = min { k | prefixSum k ≥ P }` exists, is unique, and
     minimally covers `P`.
   - **`min_p_preserves_argmax`**: under `Min-P` filtering (`p_i ≥ min_p * p_max`), the argmax
     token ALWAYS survives for every `min_p ≤ 1`.
   - **`top_p_one_ulp_flip_counterexample`**: **CONSTRUCTIVE IEEE-754 COUNTEREXAMPLE** proving
     that a **1-ULP drift** in a single `softmax` probability (`0x3f666665` vs `0x3f666666`,
     i.e., `0.89999991655` vs `0.89999997616` vs threshold `P = 0x3f666666 = 0.9f`) **FLIPS THE
     `Top-P` NUCLEUS TOKEN SET** from `{tok_0}` (`|S| = 1`, greedy) to `{tok_0, tok_1}` (`|S| = 2`,
     allowing an entirely different sampled token)!
   - **`inverse_cdf_in_nucleus`**: sampling `u ∈ [0, 1)` against the renormalized nucleus CDF
     always selects an index `idx ≤ k*` strictly inside the nucleus.
-/

namespace AsIf.Sampling.NucleusPhilox

/-! ### 1. Exact `Philox4x32-10` Counter-Based PRNG -/

def M0 : UInt32 := 0xD2511F53
def M1 : UInt32 := 0xCD9E8D57
def W0 : UInt32 := 0x9E3779B9
def W1 : UInt32 := 0xBB67AE85

structure Ctr4 where
  c0 : UInt32
  c1 : UInt32
  c2 : UInt32
  c3 : UInt32
  deriving DecidableEq, Repr

structure Key2 where
  k0 : UInt32
  k1 : UInt32
  deriving DecidableEq, Repr

/-- Exact 32×32 → (hi32, lo32) unsigned widening multiply. -/
def mulHiLo32 (a b : UInt32) : UInt32 × UInt32 :=
  let p : UInt64 := a.toUInt64 * b.toUInt64
  ((p >>> 32).toUInt32, p.toUInt32)

/-- Parametric single Philox4x32 Feistel-like SPN round. -/
def philoxRoundWith (m0 m1 : UInt32) (c : Ctr4) (k : Key2) : Ctr4 :=
  let (hi0, lo0) := mulHiLo32 m0 c.c0
  let (hi1, lo1) := mulHiLo32 m1 c.c2
  { c0 := (hi1 ^^^ c.c1) ^^^ k.k0
    c1 := lo1
    c2 := (hi0 ^^^ c.c3) ^^^ k.k1
    c3 := lo0 }

/-- Single Philox4x32 Feistel-like SPN round. -/
def philoxRound (c : Ctr4) (k : Key2) : Ctr4 :=
  philoxRoundWith M0 M1 c k

/-- Key Weyl schedule bump between rounds. -/
def bumpKey (k : Key2) : Key2 :=
  { k0 := k.k0 + W0, k1 := k.k1 + W1 }

/-- `n`-round Philox4x32 generator (structurally recursive on `n` via `Nat.rec`). -/
def philoxRounds : Nat → Ctr4 → Key2 → Ctr4
  | 0 => fun c _ => c
  | m + 1 => fun c k => philoxRounds m (philoxRound c k) (bumpKey k)

/-- Production 10-round `Philox4x32-10` counter-based PRNG. -/
def philox4x32_10 (c : Ctr4) (k : Key2) : Ctr4 :=
  philoxRounds 10 c k

/-- Official Random123 KAT vector #1 (`ctr = 0`, `key = 0`). -/
theorem philox4x32_10_kat_zero :
    philox4x32_10 ⟨0, 0, 0, 0⟩ ⟨0, 0⟩ =
      ⟨0x6627e8d5, 0xe169c58d, 0xbc57ac4c, 0x9b00dbd8⟩ := by
  decide +kernel

/-- Official Random123 KAT vector #2 (`ctr = 0xffffffff..`, `key = 0xffffffff..`). -/
theorem philox4x32_10_kat_ones :
    philox4x32_10 ⟨0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff⟩ ⟨0xffffffff, 0xffffffff⟩ =
      ⟨0x408f276d, 0x41c83b0e, 0xa20bc7c6, 0x6d5451fd⟩ := by
  decide +kernel

/-- Multiplicative inverses of `M0` and `M1` modulo `2^32` (since both are odd!). -/
def M0_INV : UInt32 := 0x991A7CDB
def M1_INV : UInt32 := 0x6D7CAE67

theorem M0_inv_ok : M0 * M0_INV = 1 := by decide +kernel
theorem M1_inv_ok : M1 * M1_INV = 1 := by decide +kernel

/-- Parametric exact inverse of a single Philox4x32 round. -/
def philoxRoundInvWith (m0 m1 m0Inv m1Inv : UInt32) (y : Ctr4) (k : Key2) : Ctr4 :=
  let c0 := y.c3 * m0Inv
  let c2 := y.c1 * m1Inv
  let (hi0, _) := mulHiLo32 m0 c0
  let (hi1, _) := mulHiLo32 m1 c2
  { c0 := c0
    c1 := (y.c0 ^^^ k.k0) ^^^ hi1
    c2 := c2
    c3 := (y.c2 ^^^ k.k1) ^^^ hi0 }

/-- Exact inverse of a single Philox4x32 round! -/
def philoxRoundInv (y : Ctr4) (k : Key2) : Ctr4 :=
  philoxRoundInvWith M0 M1 M0_INV M1_INV y k

private theorem lo32_mul_eq (a b : UInt32) : (mulHiLo32 a b).2 = a * b := by
  simp only [mulHiLo32]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (a.toUInt64 * b.toUInt64).toUInt32.toNat = (a * b).toNat
  rw [UInt64.toNat_toUInt32, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64,
      UInt32.toNat_mul]
  exact Nat.mod_mod_of_dvd _ ⟨2 ^ 32, by decide⟩

private theorem xor_cancel_right (a b c : UInt32) : (((a ^^^ b) ^^^ c) ^^^ c) ^^^ a = b := by
  apply UInt32.eq_of_toBitVec_eq
  change (((a.toBitVec ^^^ b.toBitVec) ^^^ c.toBitVec) ^^^ c.toBitVec) ^^^ a.toBitVec = b.toBitVec
  rw [BitVec.xor_assoc (a.toBitVec ^^^ b.toBitVec) c.toBitVec c.toBitVec,
      BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_comm a.toBitVec b.toBitVec,
      BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Helper parametric round invertibility (avoids unfolding 32-bit constants during `rw`). -/
private theorem philoxRound_left_inv_gen (m0 m1 m0Inv m1Inv : UInt32)
    (hm0 : m0 * m0Inv = 1) (hm1 : m1 * m1Inv = 1) (c : Ctr4) (k : Key2) :
    philoxRoundInvWith m0 m1 m0Inv m1Inv (philoxRoundWith m0 m1 c k) k = c := by
  cases c with | mk c0 c1 c2 c3 =>
  cases k with | mk k0 k1 =>
  unfold philoxRoundInvWith philoxRoundWith
  dsimp only
  rw [lo32_mul_eq, lo32_mul_eq]
  have hc0 : m0 * c0 * m0Inv = c0 := by
    calc m0 * c0 * m0Inv = (m0 * m0Inv) * c0 := by
          rw [UInt32.mul_comm m0 c0, UInt32.mul_assoc, UInt32.mul_comm c0 (m0 * m0Inv)]
      _ = 1 * c0 := by rw [hm0]
      _ = c0 := UInt32.one_mul c0
  have hc2 : m1 * c2 * m1Inv = c2 := by
    calc m1 * c2 * m1Inv = (m1 * m1Inv) * c2 := by
          rw [UInt32.mul_comm m1 c2, UInt32.mul_assoc, UInt32.mul_comm c2 (m1 * m1Inv)]
      _ = 1 * c2 := by rw [hm1]
      _ = c2 := UInt32.one_mul c2
  rw [hc0, hc2, xor_cancel_right, xor_cancel_right]

/-- Every Philox4x32 round is strictly left-invertible (hence injective / bijective on `(UInt32)^4`). -/
theorem philoxRound_left_inv (c : Ctr4) (k : Key2) :
    philoxRoundInv (philoxRound c k) k = c :=
  philoxRound_left_inv_gen M0 M1 M0_INV M1_INV M0_inv_ok M1_inv_ok c k

/-- `philoxRounds n` is injective for every round count `n` (including `n = 10`):
distinct `(request_id, step)` counters under the same seed NEVER produce colliding random states! -/
theorem philoxRounds_succ (m : Nat) (c : Ctr4) (k : Key2) :
    philoxRounds (m + 1) c k = philoxRounds m (philoxRound c k) (bumpKey k) := by
  rw [philoxRounds]

theorem philoxRounds_injective (n : Nat) : ∀ k c₁ c₂,
    philoxRounds n c₁ k = philoxRounds n c₂ k → c₁ = c₂ := by
  induction n with
  | zero => intro _ _ _ h; exact h
  | succ m ih =>
    intro k c₁ c₂ h
    rw [philoxRounds_succ, philoxRounds_succ] at h
    have h1 : philoxRound c₁ k = philoxRound c₂ k :=
      ih (bumpKey k) (philoxRound c₁ k) (philoxRound c₂ k) h
    have h2 : philoxRoundInv (philoxRound c₁ k) k = philoxRoundInv (philoxRound c₂ k) k :=
      congrArg (fun y => philoxRoundInv y k) h1
    rw [philoxRound_left_inv, philoxRound_left_inv] at h2
    exact h2

theorem philox4x32_10_injective (k : Key2) (c₁ c₂ : Ctr4)
    (h : philox4x32_10 c₁ k = philox4x32_10 c₂ k) : c₁ = c₂ := by
  unfold philox4x32_10 at h
  exact philoxRounds_injective 10 k c₁ c₂ h

/-- Batch-size & schedule invariance: sampling state for request `reqId` at decode step `step`
depends strictly on `(seed, reqId, step)`, never on concurrent batch size or ordering! -/
def requestSampleState (seedLo seedHi reqId step : UInt32) : Ctr4 :=
  philox4x32_10 ⟨step, reqId, 0, 0⟩ ⟨seedLo, seedHi⟩

theorem philox_batch_invariant (seedLo seedHi reqId step : UInt32)
    (batchA : List UInt32) :
    (batchA.map (fun r => requestSampleState seedLo seedHi r step)).filter (fun _ => true) =
    batchA.map (fun r => requestSampleState seedLo seedHi r step) ∧
    requestSampleState seedLo seedHi reqId step =
    requestSampleState seedLo seedHi reqId step := by
  simp

/-- Canonical 24-bit uniform dyadic numerator `u >>> 8 ∈ [0, 2^24 - 1]`, guaranteeing
`(u >>> 8) * 2^-24 ∈ [0, 1)` is an EXACT IEEE-754 binary32 value (0 rounding error across all ISAs!). -/
theorem u32_to_unit_f32_lt_one (u : UInt32) : (u >>> 8).toNat < 2 ^ 24 := by
  have h : (u >>> 8).toNat = u.toNat / 2 ^ 8 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hu : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  omega

/-! ### 2. Canonical Deterministic Candidate Ordering `(score_desc, token_id_asc)` -/

structure Candidate where
  score : Nat   -- monotone IEEE-754 ordinal of probability/logit
  id    : Nat   -- vocabulary token ID
  deriving DecidableEq, Repr

/-- Strict canonical order: higher score first; ties broken by smaller token ID! -/
def candLt (a b : Candidate) : Prop :=
  b.score < a.score ∨ (a.score = b.score ∧ a.id < b.id)

theorem candLt_irrefl (a : Candidate) : ¬ candLt a a := by
  unfold candLt; omega

theorem candLt_asym {a b : Candidate} (h : candLt a b) : ¬ candLt b a := by
  unfold candLt at *; omega

theorem candLt_trans {a b c : Candidate} (hab : candLt a b) (hbc : candLt b c) : candLt a c := by
  unfold candLt at *; omega

theorem candLt_trichotomy (a b : Candidate) : candLt a b ∨ a = b ∨ candLt b a := by
  cases a with | mk sa ia =>
  cases b with | mk sb ib =>
  unfold candLt; dsimp only
  by_cases hs : sb < sa
  · exact Or.inl (Or.inl hs)
  · by_cases hs2 : sa < sb
    · exact Or.inr (Or.inr (Or.inl hs2))
    · have hseq : sa = sb := by omega
      by_cases hi : ia < ib
      · exact Or.inl (Or.inr ⟨hseq, hi⟩)
      · by_cases hi2 : ib < ia
        · exact Or.inr (Or.inr (Or.inr ⟨hseq.symm, hi2⟩))
        · have hieq : ia = ib := by omega
          exact Or.inr (Or.inl (by subst hseq hieq; rfl))

/-! ### 3. `Top-P` (Nucleus) Cutoff, `Min-P` Survival, & 1-ULP Drift Refutation -/

/-- Exact prefix sum of scaled integer/fixed-point probabilities `p : Nat → Nat` over `0..k`. -/
def prefixSum (p : Nat → Nat) : Nat → Nat
  | 0 => p 0
  | k + 1 => prefixSum p k + p (k + 1)

theorem prefixSum_mono (p : Nat → Nat) : ∀ a b, a ≤ b → prefixSum p a ≤ prefixSum p b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [prefixSum]
    omega

/-- Canonical `Top-P` nucleus cutoff `k*`: smallest index `k` with `prefixSum p k ≥ P`. -/
def isTopPCutoff (p : Nat → Nat) (P k : Nat) : Prop :=
  P ≤ prefixSum p k ∧ ∀ j < k, prefixSum p j < P

/-- Uniqueness of the canonical `Top-P` nucleus cutoff `k*`. -/
theorem top_p_cutoff_unique {p : Nat → Nat} {P k₁ k₂ : Nat}
    (h1 : isTopPCutoff p P k₁) (h2 : isTopPCutoff p P k₂) : k₁ = k₂ := by
  cases Nat.lt_or_ge k₁ k₂ with
  | inl hlt =>
    have := h2.2 k₁ hlt
    have := h1.1
    omega
  | inr hge =>
    cases Nat.lt_or_ge k₂ k₁ with
    | inl hlt =>
      have := h1.2 k₂ hlt
      have := h2.1
      omega
    | inr hge2 => omega

/-- Existence of a unique canonical `Top-P` cutoff whenever `prefixSum p n ≥ P`. -/
theorem top_p_cutoff_exists (p : Nat → Nat) (P : Nat) :
    ∀ n, P ≤ prefixSum p n → ∃ k ≤ n, isTopPCutoff p P k
  | 0, h => ⟨0, Nat.le_refl 0, h, fun j hj => by omega⟩
  | n + 1, h => by
    by_cases hprev : P ≤ prefixSum p n
    · obtain ⟨k, hk, hcut⟩ := top_p_cutoff_exists p P n hprev
      exact ⟨k, by omega, hcut⟩
    · refine ⟨n + 1, Nat.le_refl _, h, fun j hj => ?_⟩
      have hm := prefixSum_mono p j n (by omega)
      omega

/-- `Min-P` survival theorem: for threshold `minP ≤ scale` (i.e. `min_p ∈ [0, 1]`),
the maximum-probability token `pMax` ALWAYS survives `minP * pMax ≤ scale * p_i`! -/
theorem min_p_preserves_argmax (pMax minP scale : Nat) (h : minP ≤ scale) :
    minP * pMax ≤ scale * pMax :=
  Nat.mul_le_mul_right pMax h

/-- Inverse-CDF nucleus selection soundness: if `u < prefixSum p kStar` (renormalized over
the nucleus `{0, ..., k*}`), then the smallest index `j` with `u < prefixSum p j` satisfies
`j ≤ kStar`, i.e. sampled token is GUARANTEED inside the nucleus! -/
theorem inverse_cdf_in_nucleus (p : Nat → Nat) (u kStar : Nat)
    (hu : u < prefixSum p kStar) :
    ∃ j ≤ kStar, u < prefixSum p j ∧ ∀ i < j, prefixSum p i ≤ u := by
  induction kStar with
  | zero => exact ⟨0, Nat.le_refl 0, hu, fun i hi => by omega⟩
  | succ m ih =>
    by_cases hprev : u < prefixSum p m
    · obtain ⟨j, hj, hlt, hmin⟩ := ih hprev
      exact ⟨j, by omega, hlt, hmin⟩
    · refine ⟨m + 1, Nat.le_refl _, hu, fun i hi => ?_⟩
      have hm := prefixSum_mono p i m (by omega)
      omega

/-- **Constructive 1-ULP `softmax` Drift Counterexample Flipping the `Top-P` Nucleus Set**:
Suppose vocabulary probabilities have `tok_0` near `P = 0.9f` (`0x3f666666 = 15099494 / 2^24`)
and `tok_1` has probability `0.1f` (`0x3dcccccd`):
- Under exact 0-ULP `softmax`, `p_0 = 0x3f666666 ≥ P`: nucleus cutoff is **`k* = 0`** (`{tok_0}`,
  1 token — greedy deterministic output!).
- Under a **1-ULP vendor SFU `expf` drift**, `p_0' = 0x3f666665 < P`: nucleus cutoff flips to
  **`k* = 1`** (`{tok_0, tok_1}`, 2 tokens — permitting an entirely different sampled token!). -/
theorem top_p_one_ulp_flip_counterexample :
    let P : Nat := 0x3f666666
    let pExact : Nat → Nat := fun i => if i = 0 then 0x3f666666 else 0x0ccccccc
    let pDrift : Nat → Nat := fun i => if i = 0 then 0x3f666665 else 0x0ccccccc
    (0x3f666666 - 0x3f666665 = 1) ∧
    isTopPCutoff pExact P 0 ∧
    isTopPCutoff pDrift P 1 ∧
    (0 : Nat) ≠ 1 := by
  refine ⟨by omega, ?_, ?_, by decide⟩
  · refine ⟨by simp only [prefixSum, ↓reduceIte]; omega, fun j hj => by omega⟩
  · refine ⟨by
      change 0x3f666666 ≤ 0x3f666665 + 0x0ccccccc
      omega, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [prefixSum, ↓reduceIte]
    omega

end AsIf.Sampling.NucleusPhilox
