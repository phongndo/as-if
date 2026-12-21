import AsIf.Float.IEEE754
import AsIf.Optimizations.OnlineSoftmax
import AsIf.Optimizations.DetTraining

/-!
Models used by the attention-backward, reproducible BLAS, FFT and triangular
solve kernels.

The substantive results are `bitRev_lt` and `bitRev_involutive` for bit
reversal of any width, the order laws for integer slice products, and
`naive_sum_absorption_counterexample`. The remaining theorems are list indexing,
`foldl` over an append, or substitution of equals. They describe a model in
which each row or column is computed alone from arbitrary function arguments.
None covers the C or GPU code.
-/

namespace AsIf.SciLinAlg

open AsIf.Grid AsIf.Format AsIf.Fused AsIf.IEEE754

abbrev qnan32 : Nat := 0x7fc00000

/-! ### Attention backward -/

/-- Gradient of one query row, given by an arbitrary function `rowKernel`. -/
def flashBwdRowDQ
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (qRow dORow : List Nat) (runExp : Int) (denom : Nat)
    (K V : List (List Nat)) : List Nat :=
  rowKernel qRow dORow runExp denom K V

/-- `rowKernel` applied to each row. -/
def flashBwdBatchDQ
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (rows : List (List Nat × List Nat × Int × Nat))
    (K V : List (List Nat)) : List (List Nat) :=
  rows.map fun r => flashBwdRowDQ rowKernel r.1 r.2.1 r.2.2.1 r.2.2.2 K V

/-- Row `i` of the batch is the kernel applied to row `i`. This is indexing into
`List.map`. -/
theorem flashBwd_dQ_row_independent
    (rowKernel : List Nat → List Nat → Int → Nat → List (List Nat) → List (List Nat) → List Nat)
    (rows : List (List Nat × List Nat × Int × Nat))
    (K V : List (List Nat)) (i : Nat) (hi : i < rows.length) :
    (flashBwdBatchDQ rowKernel rows K V)[i]'(by simp [flashBwdBatchDQ, hi]) =
    flashBwdRowDQ rowKernel (rows[i]'hi).1 (rows[i]'hi).2.1 (rows[i]'hi).2.2.1 (rows[i]'hi).2.2.2 K V := by
  simp [flashBwdBatchDQ]

/-- Fold the contributions in list order. -/
def flashBwdAccumKV (step : List Nat → List Nat → List Nat)
    (acc0 : List Nat) (contribs : List (List Nat)) : List Nat :=
  contribs.foldl step acc0

/-- Folding two chunks in turn equals folding their concatenation. This is
`List.foldl_append`, so the order of contributions is unchanged. -/
theorem flashBwd_dKV_chunk_append (step : List Nat → List Nat → List Nat)
    (acc0 : List Nat) (c1 c2 : List (List Nat)) :
    flashBwdAccumKV step acc0 (c1 ++ c2) =
    flashBwdAccumKV step (flashBwdAccumKV step acc0 c1) c2 :=
  List.foldl_append

/-! ### Integer slice products -/

/-- Integer dot product of two slices. -/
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

/-- The product splits at any position, without rounding. -/
theorem ozaki_intDot_append (a1 a2 b1 b2 : List Int) (hlen : a1.length = b1.length) :
    ozakiIntDot (a1 ++ a2) (b1 ++ b2) = ozakiIntDot a1 b1 + ozakiIntDot a2 b2 := by
  unfold ozakiIntDot
  rw [List.zip_append hlen, List.foldl_append, foldl_int_add_shift]

/-- The product is symmetric. -/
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

/-- Reversing both slices keeps the product. -/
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

/-- Apply `combine` to all pairs of slices. `combine` is arbitrary. -/
def ozakiCell (combine : List (List Int × List Int) → Nat)
    (slicesA slicesB : List (List Int)) : Nat :=
  combine (slicesA.flatMap fun sa => slicesB.map fun sb => (sa, sb))

/-- Entry `(i, j)` of the mapped matrix is the cell for row `i` and column `j`.
This is indexing into `List.map`. -/
theorem ozaki_tiled_gemm_eq_rowwise (combine : List (List Int × List Int) → Nat)
    (rowsA : List (List (List Int))) (colsB : List (List (List Int)))
    (i j : Nat) (hi : i < rowsA.length) (hj : j < colsB.length) :
    ((rowsA.map fun ra => colsB.map fun cb => ozakiCell combine ra cb)[i]'(by simp [hi]))[j]'(by simp [hj]) =
    ozakiCell combine (rowsA[i]'hi) (colsB[j]'hj) := by
  simp

/-! ### Compensated summation -/

private def add := IEEE754.fadd .binary32 .rn qnan32
private def sub := IEEE754.fsub .binary32 .rn qnan32

/-- Knuth's TwoSum in binary32. -/
def twoSum32 (a b : Nat) : Nat × Nat :=
  let s := add a b
  let t := sub s a
  (s, add (sub a (sub s t)) (sub b t))

/-- Add the terms in order, collect the TwoSum errors and add them last. -/
def compensatedSum32 (xs : List Nat) : Nat :=
  let r := xs.foldl (init := (0, 0)) fun acc x =>
    let p := twoSum32 acc.1 x
    (p.1, add acc.2 p.2)
  add r.1 r.2

/-- `1 + 2^-24 + 2^-24` in binary32. Each plain addition is a tie that returns
to 1. The compensated sum returns `1 + 2^-23`, which is the exact sum. -/
theorem naive_sum_absorption_counterexample :
    let xs := [0x3f800000, 0x33800000, 0x33800000]
    xs.foldl (IEEE754.fadd .binary32 .rn qnan32) 0 = 0x3f800000 ∧
      compensatedSum32 xs = 0x3f800001 ∧
      (xs.map (Grid.value Format.binary32.n)).sum = Grid.value Format.binary32.n 0x3f800001 := by
  decide +kernel

/-! ### Bit reversal -/

/-- Reverse the low `k` bits of `x`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x % 2) * 2 ^ k + bitRev k (x / 2)

/-- The result fits in `k` bits. -/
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

/-- Reversing twice returns `x`, so swapping each `i` with `bitRev k i` is a
permutation. -/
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

/-- Equal twiddle factors give equal results. This is substitution of equals. -/
theorem fft_butterfly_congr (tw₁ tw₂ : Nat → Nat × Nat)
    (htw : ∀ idx, tw₁ idx = tw₂ idx)
    (bfly : Nat × Nat → Nat × Nat → Nat × Nat → (Nat × Nat) × (Nat × Nat))
    (u v : Nat × Nat) (idx : Nat) :
    bfly u v (tw₁ idx) = bfly u v (tw₂ idx) := by
  rw [htw idx]

/-! ### Triangular solve and Cholesky -/

/-- `solveCol` applied to each right-hand side. -/
def trsmBatch (solveCol : List (List Nat) → List Nat → List Nat)
    (L : List (List Nat)) (Bcols : List (List Nat)) : List (List Nat) :=
  Bcols.map (solveCol L)

/-- Column `j` of the result is the solve of column `j`. This is indexing into
`List.map`. -/
theorem trsm_rhs_batch_independent (solveCol : List (List Nat) → List Nat → List Nat)
    (L : List (List Nat)) (Bcols : List (List Nat)) (j : Nat) (hj : j < Bcols.length) :
    (trsmBatch solveCol L Bcols)[j]'(by simp [trsmBatch, hj]) =
    solveCol L (Bcols[j]'hj) := by
  simp [trsmBatch]

/-- Equal reciprocal square roots give equal scaled entries. This is
substitution of equals. -/
theorem cholesky_rsqrt_congr (rsq₁ rsq₂ : Nat → Nat) (hr : ∀ x, rsq₁ x = rsq₂ x)
    (nan : Nat) (diag s : Nat) :
    IEEE754.fmul .binary32 .rn nan s (rsq₁ diag) =
    IEEE754.fmul .binary32 .rn nan s (rsq₂ diag) := by
  rw [hr diag]

end AsIf.SciLinAlg
