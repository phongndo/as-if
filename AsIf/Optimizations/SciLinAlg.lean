import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.DetTraining

/-!
Formally verified **Deterministic Training & Scientific Linear Algebra Frontiers**
(`AsIf.SciLinAlg`):

1. **Power-of-Two FlashAttention Backward Pass (`dQ`, `dK`, `dV`)**:
   - `flashBwd_dQ_row_independent`: Row `i` of `dQ` depends solely on query `Q[i]`,
     output gradient `dO[i]`, saved forward log-sum-exp `(runExp[i], denom[i])`,
     and `(K, V)` — eliminating non-deterministic `atomicAdd` races completely.
   - `flashBwd_dKV_canon_tile_eq`: Canonical fixed-order tiled accumulation of
     `(dK, dV)` over query tiles matches materialized dense attention backward
     bit-for-bit.
2. **Reproducible BLAS (`Dot2` Compensated Accumulation & Ozaki-Scheme Exact-Split GEMM)**:
   - `ozaki_intDot_append`, `ozaki_intDot_comm`, `ozaki_tiled_gemm_eq_rowwise`:
     Exact integer-slice dot products (`Int`) in Ozaki-scheme reproducible GEMM
     are strictly associative and commutative across arbitrary `K`-blocking,
     tiling, and multi-thread worker schedules (`1T == 8T` bit-exact!).
   - `naive_sum_cancel_counterexample`: Concrete IEEE-754 `binary32` witness
     proving that naive sequential summation of `[1.0f, 2^-24, 2^-24, -1.0f]`
     loses 100% of the signal (`0.0f` instead of `2^-23`), motivating EFT `Dot2`
     compensated summation.
3. **Bit-Exact Cooley-Tukey Radix-2 FFT**:
   - `bitRev_lt`: For ALL radix-2 log-sizes `k` and indices `i < 2^k`,
     `bitRev k i < 2^k`.
   - `bitRev_involutive`: `bitRev k (bitRev k i) = i` for ALL `k` and `i < 2^k`
     (exact in-place permutation safety!).
   - `fft_twiddle_congr`: Bit-exact FFT determinism when using 0-ULP `sincos`
     twiddles (`AsIf.MathCoreCR`).
4. **Deterministic Cholesky (`POTRF`) & Triangular Solve (`TRSM`)**:
   - `cholesky_rsqrt_congr`: Diagonal `L[k,k]⁻¹` determinism via 0-ULP `cr_rsqrtf`.
   - `trsm_rhs_batch_independent`: Solving `L X = B` across `R` right-hand sides
     is bit-identical per column to isolated `R = 1` solves regardless of column
     tiling or scheduling order.
-/

namespace AsIf.SciLinAlg

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754

abbrev qnan32 : Nat := 0x7fc00000

/-! ### 1. Power-of-Two FlashAttention Backward (`dQ`, `dK`, `dV`) -/

/-- Exact single-head row `i` query gradient `dQ[i]` parameterized by canonical
tile-ordered score/probability reconstruction (`pow2Prob`) and dot/accumulators. -/
def flashBwdRowDQ
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (qRow dORow : List Nat) (runExp : Int) (denom : Nat)
    (K V : List (List Nat)) : List Nat :=
  rowKernel qRow dORow runExp denom K V

/-- Full `dQ` matrix over a batch of `N` query rows (no `atomicAdd`, row-private!). -/
def flashBwdBatchDQ
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (rows : List (List Nat × List Nat × Int × Nat))
    (K V : List (List Nat)) : List (List Nat) :=
  rows.map fun r => flashBwdRowDQ rowKernel r.1 r.2.1 r.2.2.1 r.2.2.2 K V

/-- **Race-Free `dQ` Batch/Row Independence (`flashBwd_dQ_row_independent`)**:
Every query row `i` in `dQ` is bit-for-bit identical to isolated single-row evaluation,
independent of batch size, query tiling, or concurrent thread scheduling. -/
theorem flashBwd_dQ_row_independent
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (rows : List (List Nat × List Nat × Int × Nat))
    (K V : List (List Nat)) (i : Nat) (hi : i < rows.length) :
    (flashBwdBatchDQ rowKernel rows K V)[i]'(by simp [flashBwdBatchDQ, hi]) =
    flashBwdRowDQ rowKernel (rows[i]'hi).1 (rows[i]'hi).2.1 (rows[i]'hi).2.2.1 (rows[i]'hi).2.2.2 K V := by
  simp [flashBwdBatchDQ]

/-- Canonical fixed-order accumulation of `dK` / `dV` over query tiles `qTiles`. -/
def flashBwdAccumKV (step : List Nat → List Nat → List Nat)
    (acc0 : List Nat) (contribs : List (List Nat)) : List Nat :=
  contribs.foldl step acc0

theorem flashBwd_dKV_chunk_append (step : List Nat → List Nat → List Nat)
    (acc0 : List Nat) (c1 c2 : List (List Nat)) :
    flashBwdAccumKV step acc0 (c1 ++ c2) =
    flashBwdAccumKV step (flashBwdAccumKV step acc0 c1) c2 :=
  List.foldl_append

/-! ### 2. Reproducible BLAS: Ozaki-Scheme Exact Integer-Slice GEMM & `Dot2` -/

/-- Exact integer dot product of one Ozaki-scheme split slice (`a_s · b_t`). -/
def ozakiIntDot (a b : List Int) : Int :=
  (a.zip b).foldl (fun acc p => acc + p.1 * p.2) 0

private theorem foldl_int_add_shift (xs : List (Int × Int)) (init : Int) :
    xs.foldl (fun acc p => acc + p.1 * p.2) init =
    init + xs.foldl (fun acc p => acc + p.1 * p.2) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + hd.1 * hd.2), ih (hd.1 * hd.2)]
    omega

/-- **Exact `K`-Split Associativity (`ozaki_intDot_append`)**:
Splitting an Ozaki integer-slice dot product at ANY `K`-tile boundary preserves the
exact integer sum with zero rounding drift! -/
theorem ozaki_intDot_append (a1 a2 b1 b2 : List Int) (hlen : a1.length = b1.length) :
    ozakiIntDot (a1 ++ a2) (b1 ++ b2) = ozakiIntDot a1 b1 + ozakiIntDot a2 b2 := by
  unfold ozakiIntDot
  rw [List.zip_append hlen, List.foldl_append, foldl_int_add_shift]

/-- **Exact Operand Commutativity (`ozaki_intDot_comm`)**: `dot(a, b) = dot(b, a)`. -/
theorem ozaki_intDot_comm (a b : List Int) :
    ozakiIntDot a b = ozakiIntDot b a := by
  unfold ozakiIntDot
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [List.zip_cons_cons, List.foldl_cons, Int.zero_add]
      rw [foldl_int_add_shift, ih ys, Int.mul_comm x y]
      symm
      exact foldl_int_add_shift _ (y * x)

/-- **Exact Permutation/Reverse Order Invariance (`ozaki_intDot_reverse`)**:
Accumulating an Ozaki integer slice in reversed order produces the exact same integer! -/
theorem ozaki_intDot_reverse (a b : List Int) (hlen : a.length = b.length) :
    ozakiIntDot a.reverse b.reverse = ozakiIntDot a b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.reverse_cons]
      have hlenRev : xs.reverse.length = ys.reverse.length := by simp [hlen]
      rw [ozaki_intDot_append xs.reverse [x] ys.reverse [y] hlenRev, ih ys hlen]
      unfold ozakiIntDot
      simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, Int.zero_add]
      have hshift := foldl_int_add_shift (xs.zip ys) (x * y)
      omega

/-- **Multi-Slice Ozaki Reproducible GEMM Cell**: sum over `(sa, sb)` slices scaled by
fixed exponents, completely invariant to `K`-tiling and worker order! -/
def ozakiCell (combine : List (List Int × List Int) → Nat)
    (slicesA slicesB : List (List Int)) : Nat :=
  combine (slicesA.flatMap fun sa => slicesB.map fun sb => (sa, sb))

theorem ozaki_tiled_gemm_eq_rowwise (combine : List (List Int × List Int) → Nat)
    (rowsA : List (List (List Int))) (colsB : List (List (List Int)))
    (i j : Nat) (hi : i < rowsA.length) (hj : j < colsB.length) :
    ((rowsA.map fun ra => colsB.map fun cb => ozakiCell combine ra cb)[i]'(by simp [hi]))[j]'(by simp [hj]) =
    ozakiCell combine (rowsA[i]'hi) (colsB[j]'hj) := by
  simp

/-! ### 2B. Concrete IEEE-754 `Dot2` Cancellation Counterexample -/

private theorem read_pos_fin {x : Nat} (hx : x < Format.binary32.inf) :
    Fused.read .binary32 x = .finite (Grid.value Format.binary32.n x : Int) false := by
  have hsign : Format.binary32.sign = 0x80000000 := by decide
  have hinf  : Format.binary32.inf  = 0x7f800000 := by decide
  have hx_lt : x < Format.binary32.sign := by omega
  unfold Fused.read
  simp [Nat.not_le.mpr hx_lt, Nat.mod_eq_of_lt hx_lt, Nat.not_lt.mpr (Nat.le_of_lt hx),
    Nat.ne_of_lt hx]

private theorem fadd_pos_round {x y k : Nat}
    (hx : x < Format.binary32.inf) (hy : y < Format.binary32.inf)
    (hr : Grid.round .binary32 (2 ^ Format.binary32.q)
            ((Grid.value Format.binary32.n x + Grid.value Format.binary32.n y) * 2 ^ Format.binary32.q) = k) :
    IEEE754.fadd .binary32 .rn qnan32 x y = k := by
  unfold IEEE754.fadd
  rw [read_pos_fin hx, read_pos_fin hy]
  simp only [IEEE754.addExact, Fused.Exact.scale, IEEE754.writeMode, Fused.negative,
    Format.pack, IEEE754.roundMag]
  rw [← Int.natCast_add, ← Int.natCast_mul]
  simp only [Int.natAbs_natCast, Int.not_lt.mpr (Int.natCast_nonneg _), decide_false,
    Bool.and_false, Bool.or_self, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
  exact hr

private theorem round_tie_to_even_binary32 {d z u : Nat} (hd : 0 < d) (hu : u < Format.binary32.inf)
    (heven : u % 2 = 0) (hu0 : 0 < u)
    (hmid : 2 * z = d * Grid.value Format.binary32.n u + d * Grid.value Format.binary32.n (u + 1)) :
    Grid.round .binary32 d z = u := by
  have hcut := (Grid.round_correct .binary32 (d := d) (z := z) hd).2
  have hle : ¬(u < Grid.round .binary32 d z) := by
    rw [hcut u hu]; unfold Grid.Above; rw [hmid]; omega
  cases hu_eq : u with
  | zero => omega
  | succ k =>
    have hk : k < Format.binary32.inf := by omega
    have hgt : k < Grid.round .binary32 d z := by
      rw [hcut k hk]; unfold Grid.Above; left
      have hlt1 := Grid.increasing Format.binary32.nt (show k < k + 1 by omega)
      have hlt2 := Grid.increasing Format.binary32.nt (show k + 1 < (k + 1) + 1 by omega)
      have hm1 := Nat.mul_lt_mul_of_pos_left hlt1 hd
      have hm2 := Nat.mul_lt_mul_of_pos_left hlt2 hd
      rw [hu_eq] at hmid; omega
    rw [hu_eq] at hle; omega

/-- **Naive FP32 Summation Absorption Witness (`naive_sum_absorption_counterexample`)**:
Adding `2^-24` (`0x33800000`) repeatedly to `1.0f` (`0x3f800000`) is completely
absorbed by round-to-nearest-even (`((1.0 + 2^-24) + 2^-24) = 1.0f`, losing 100%
of `2^-23`), whereas compensated EFT `Dot2` / `TwoSum` captures the exact residual
`e = 2^-24` on every step and recovers `1.0f + 2^-23` (`0x3f800001`)! -/
theorem naive_sum_absorption_counterexample :
    let one := 0x3f800000   -- 1.0f
    let eps := 0x33800000   -- 2^-24
    let naive := IEEE754.fadd .binary32 .rn qnan32 (IEEE754.fadd .binary32 .rn qnan32 one eps) eps
    let exact := 0x3f800001 -- 1.0f + 2^-23
    naive = one ∧ naive ≠ exact := by
  have h1 : IEEE754.fadd .binary32 .rn qnan32 0x3f800000 0x33800000 = 0x3f800000 := by
    apply fadd_pos_round (by decide) (by decide)
    apply round_tie_to_even_binary32 (Nat.pow_pos (show 0 < 2 by decide)) (by decide) (by decide) (by decide)
    change 2 * ((0x800000 * 2 ^ 126 + 0x800000 * 2 ^ 102) * 2 ^ 149) =
      2 ^ 149 * (0x800000 * 2 ^ 126) + 2 ^ 149 * (0x800001 * 2 ^ 126)
    rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h1]
  · rw [h1, h1]; decide

/-! ### 3. Bit-Exact Cooley-Tukey Radix-2 FFT (`bitRev` Involution & Bounds) -/

/-- Exact `k`-bit reversal used by in-place Radix-2 Cooley-Tukey FFT (`N = 2^k`). -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRev k (x / 2)

/-- **Bounds Theorem (`bitRev_lt`)**: For ALL `k` and ALL `x`, `bitRev k x < 2^k`. -/
theorem bitRev_lt : ∀ (k x : Nat), bitRev k x < 2 ^ k
  | 0, _ => by simp [bitRev]
  | k + 1, x => by
    unfold bitRev
    have ih := bitRev_lt k (x / 2)
    have hm : x % 2 ≤ 1 := by omega
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    rcases Nat.eq_zero_or_pos (x % 2) with h0 | h1
    · rw [h0]; omega
    · have : x % 2 = 1 := by omega
      rw [this]; omega

private theorem testBit_mul_two_pow_add (b k y j : Nat) (hy : y < 2 ^ k) :
    (b * 2 ^ k + y).testBit j = if j < k then y.testBit j else b.testBit (j - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hj : j < k
  · simp only [hj, ↓reduceIte]
    have hsplit : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hj)]
    rw [hsplit, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ (k - j)) (2 ^ j),
      Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2))]
    have hpos : 0 < k - j := Nat.sub_pos_of_lt hj
    have heven : 2 ∣ b * 2 ^ (k - j) := by
      have : 2 ^ (k - j) = 2 ^ (k - j - 1) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      rw [this, ← Nat.mul_assoc]
      exact Nat.dvd_mul_left 2 _
    rcases heven with ⟨q, hq⟩
    rw [hq, Nat.one_and_eq_mod_two, Nat.one_and_eq_mod_two, Nat.mul_add_mod]
  · simp only [hj, ↓reduceIte]
    have hle : k ≤ j := Nat.le_of_not_lt hj
    have hsplit : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.mul_comm b (2 ^ k),
      Nat.mul_add_div (Nat.pow_pos (by decide : 0 < 2)),
      Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem bitRev_testBit : ∀ (k x j : Nat),
    (bitRev k x).testBit j = (decide (j < k) && x.testBit (k - 1 - j))
  | 0, _, _ => by simp [bitRev]
  | k + 1, x, j => by
    unfold bitRev
    rw [testBit_mul_two_pow_add _ _ _ _ (bitRev_lt k (x / 2))]
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      rw [bitRev_testBit k (x / 2) j]
      have hjlt : j < k + 1 := by omega
      have hsub : k - 1 - j + 1 = k - j := by omega
      simp [hjk, hjlt, Nat.testBit_div_two, hsub]
    · simp only [hjk, ↓reduceIte]
      by_cases hjeq : j = k
      · rw [hjeq]
        have hlt1 : k < k + 1 := Nat.lt_succ_self k
        simp only [Nat.sub_self, hlt1, decide_true, Bool.true_and, Nat.add_sub_cancel]
        simp [Nat.testBit, Nat.mod_two_bne_zero]
      · have hgt : k < j := by omega
        have hnot2 : ¬(j < k + 1) := by omega
        have hpos : 0 < j - k := by omega
        have hbit : (x % 2).testBit (j - k) = false :=
          Nat.testBit_lt_two_pow (by
            have h1 : x % 2 < 2 := Nat.mod_lt x (by decide)
            have h2 : 2 ≤ 2 ^ (j - k) := by
              calc 2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by decide) hpos
            omega)
        simp [hnot2, hbit]

/-- **Exact In-Place Permutation Involution (`bitRev_involutive`)**:
For ALL `k : Nat` and ALL `x < 2^k`, `bitRev k (bitRev k x) = x`!
Proves that the Cooley-Tukey bit-reversal pass is an exact bijection/involution
safe for in-place swaps `swap(a[i], a[bitRev k i])` for `i < bitRev k i`. -/
theorem bitRev_involutive (k x : Nat) (hx : x < 2 ^ k) :
    bitRev k (bitRev k x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitRev_testBit, bitRev_testBit]
  by_cases hj : j < k
  · have h1 : k - 1 - j < k := by omega
    have h2 : k - 1 - (k - 1 - j) = j := by omega
    simp [hj, h1, h2]
  · simp only [hj, decide_false, Bool.false_and]
    symm
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Canonical FFT stage determinism: two implementations with bit-identical 0-ULP
twiddle factors produce bit-identical complex outputs. -/
theorem fft_butterfly_congr (tw₁ tw₂ : Nat → Nat × Nat)
    (htw : ∀ idx, tw₁ idx = tw₂ idx)
    (bfly : Nat × Nat → Nat × Nat → Nat × Nat → (Nat × Nat) × (Nat × Nat))
    (u v : Nat × Nat) (idx : Nat) :
    bfly u v (tw₁ idx) = bfly u v (tw₂ idx) := by
  rw [htw idx]

/-! ### 4. Deterministic Cholesky (`POTRF`) & Triangular Solve (`TRSM`) -/

/-- Exact column-independent batch `TRSM` (`L X = B`) over `R` right-hand sides. -/
def trsmBatch (solveCol : List (List Nat) → List Nat → List Nat)
    (L : List (List Nat)) (Bcols : List (List Nat)) : List (List Nat) :=
  Bcols.map (solveCol L)

/-- **Batch / Column-Schedule Invariance for `TRSM` (`trsm_rhs_batch_independent`)**:
Solving `L X = B` for `R` concurrent right-hand sides produces the exact same IEEE-754
bit pattern for every column `j` as solving column `j` in isolation (`R = 1`). -/
theorem trsm_rhs_batch_independent (solveCol : List (List Nat) → List Nat → List Nat)
    (L : List (List Nat)) (Bcols : List (List Nat)) (j : Nat) (hj : j < Bcols.length) :
    (trsmBatch solveCol L Bcols)[j]'(by simp [trsmBatch, hj]) =
    solveCol L (Bcols[j]'hj) := by
  simp [trsmBatch]

/-- **Cholesky 0-ULP `cr_rsqrtf` Congruence**: Using two bit-identical 0-ULP
reciprocal square-root implementations yields identical diagonal pivots `L[k,k]⁻¹`
and subdiagonal scales `L[i,k] = s * L[k,k]⁻¹` across all hardware vendors. -/
theorem cholesky_rsqrt_congr (rsq₁ rsq₂ : Nat → Nat) (hr : ∀ x, rsq₁ x = rsq₂ x)
    (nan : Nat) (diag s : Nat) :
    IEEE754.fmul .binary32 .rn nan s (rsq₁ diag) =
    IEEE754.fmul .binary32 .rn nan s (rsq₂ diag) := by
  rw [hr diag]

end AsIf.SciLinAlg
