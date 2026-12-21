import AsIf.Float.IEEE754
import AsIf.Optimizations.HypotCompare

/-!
An assumed model of a systolic matrix multiply from bfloat16 to binary32 and of
a 128-lane vector unit. Each product and each sum rounds to nearest in
binary32, subnormals are kept and the reduction runs in index order. No device
or vendor specification backs these assumptions.

In this model a matrix product splits along the batch, the output columns and
the reduction. The first two follow from `List.map`, the third from `foldl`. The
last theorem applies the guarded norm comparison to each lane.
-/

namespace AsIf.TPU.MXU

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare
open AsIf.IEEE754

abbrev BF16 := BitVec 16
abbrev F32 := BitVec 32
abbrev Lane128 := Fin 128

/-- Quiet NaN of the model. -/
def qnan32 : Nat := 0x7fc00000

/-- Append 16 zero bits. -/
def bf16ToF32 (x : BF16) : F32 := BitVec.ofNat 32 (x.toNat * 65536)

/-- Appending 16 zero bits keeps the value of a magnitude. -/
theorem bf16_widen_exact (m : Nat) :
    value Format.binary32.n (m * 65536) = value Format.bfloat16.n m * 65536 := by
  have hdiv : m * 65536 / Format.binary32.n = m / Format.bfloat16.n := by
    change m * 65536 / (128 * 65536) = m / 128
    rw [Nat.mul_div_mul_right _ _ (by decide)]
  have hmod : m * 65536 % Format.binary32.n = (m % Format.bfloat16.n) * 65536 := by
    change m * 65536 % (128 * 65536) = (m % 128) * 65536
    rw [Nat.mul_mod_mul_right]
  unfold value spacing
  rw [hdiv, hmod]
  change ((if m / 128 = 0 then 0 else 128 * 65536) + (m % 128) * 65536) * 2 ^ (m / 128 - 1) =
    ((if m / 128 = 0 then 0 else 128) + m % 128) * 2 ^ (m / 128 - 1) * 65536
  by_cases hz : m / 128 = 0
  · simp [hz]
  · simp only [hz, ↓reduceIte]
    rw [show (128 * 65536 : Nat) = 128 * 65536 from rfl, ← Nat.add_mul, Nat.mul_right_comm]

/-- Widen both factors, multiply and add, each rounded. -/
def mxuMac (acc : F32) (a w : BF16) : F32 :=
  let prod := IEEE754.fmul .binary32 .rn qnan32 (bf16ToF32 a).toNat (bf16ToF32 w).toNat
  BitVec.ofNat 32 (IEEE754.fadd .binary32 .rn qnan32 acc.toNat prod)

/-- Accumulate one row against one column in index order. -/
def mxuDot (acc0 : F32) (row : List BF16) (col : List BF16) : F32 :=
  (row.zip col).foldl (fun acc (a, w) => mxuMac acc a w) acc0

/-- All rows against all columns, each from `+0`. -/
def mxuMatmul (A : List (List BF16)) (W : List (List BF16)) : List (List F32) :=
  A.map fun row => W.map fun col => mxuDot 0 row col

/-- The product of two stacked batches is the two products stacked. -/
theorem mxu_batch_split_invariant (A₁ A₂ W : List (List BF16)) :
    mxuMatmul (A₁ ++ A₂) W = mxuMatmul A₁ W ++ mxuMatmul A₂ W := by
  simp [mxuMatmul, List.map_append]

/-- The product with two groups of columns is the two products side by side. -/
theorem mxu_column_tile_invariant (A W₁ W₂ : List (List BF16)) :
    mxuMatmul A (W₁ ++ W₂) =
      (mxuMatmul A W₁).zipWith (· ++ ·) (mxuMatmul A W₂) := by
  induction A with
  | nil => rfl
  | cons row rest ih =>
    simp only [mxuMatmul, List.map_cons, List.zipWith_cons_cons]
    exact congr (congrArg List.cons (List.map_append ..)) ih

/-- A reduction can stop after `K₁` steps and continue from the accumulator. -/
theorem mxu_k_tile_invariant (acc0 : F32) (r₁ r₂ c₁ c₂ : List BF16)
    (hlen : r₁.length = c₁.length) :
    mxuDot acc0 (r₁ ++ r₂) (c₁ ++ c₂) = mxuDot (mxuDot acc0 r₁ c₁) r₂ c₂ := by
  unfold mxuDot
  rw [List.zip_append hlen, List.foldl_append]

/-! ### Vector unit -/

def vpuAbs32 (x : F32) : F32 := x &&& BitVec.ofNat 32 0x7fffffff

def vpuFma32 (a b c : F32) : F32 :=
  BitVec.ofNat 32 (Fused.fma .binary32 .nearest qnan32
    (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat))

structure VpuOut where
  lt : Lane128 → Bool
  amb : Lane128 → Bool

/-- The guarded norm comparison in each lane, without a square root. -/
def vpuHypotLt (r negCut eps : F32) (x y : Lane128 → F32) : VpuOut :=
  { lt := fun l =>
      let inbox := Ordered.ordLt .binary32 (vpuAbs32 (x l)).toNat r.toNat &&
                   Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r.toNat
      let d := vpuFma32 (y l) (y l) (vpuFma32 (x l) (x l) negCut)
      Ordered.ordLt .binary32 d.toNat 0 && inbox,
    amb := fun l =>
      let inbox := Ordered.ordLt .binary32 (vpuAbs32 (x l)).toNat r.toNat &&
                   Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r.toNat
      let d := vpuFma32 (y l) (y l) (vpuFma32 (x l) (x l) negCut)
      Ordered.ordLe .binary32 (vpuAbs32 d).toNat eps.toNat && inbox }

private theorem vpuAbs32_toNat (x : F32) :
    (vpuAbs32 x).toNat = x.toNat % Format.binary32.sign := by
  have h : (vpuAbs32 x).toNat = x.toNat &&& 0x7fffffff := by simp [vpuAbs32, BitVec.toNat_and]
  rw [h, show (0x7fffffff : Nat) = 2 ^ 31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl

private theorem vpuFma32_toNat (a b c : F32) :
    (vpuFma32 a b c).toNat =
      Fused.fma .binary32 .nearest qnan32
        (read .binary32 a.toNat) (read .binary32 b.toNat) (read .binary32 c.toNat) := by
  unfold vpuFma32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Fused.write_bound (by decide) .nearest _

/-- For every pair of words and valid guard parameters, a lane that is not flagged
has the right answer. -/
theorem vpu_hypot_lt_exact
    {r cut cap dcap eps : Nat}
    (hr0 : 0 < r) (hr : r < Format.binary32.inf)
    (heps0 : 0 < eps) (heps_inf : eps < Format.binary32.inf)
    (hcut_err : Int.natAbs (↑(4 * 2 ^ Format.binary32.q * value Format.binary32.n cut) -
        ↑(midpoint4 Format.binary32.n (r - 1))) ≤ 2 * 2 ^ Format.binary32.q * spacing Format.binary32.n cut)
    (hcut_le : cut ≤ cap) (hcap : cap < Format.binary32.inf) (hdcap : dcap < Format.binary32.inf)
    (hx_bound : value Format.binary32.n (r - 1) ^ 2 ≤ 2 ^ Format.binary32.q * value Format.binary32.n cap)
    (hd_bound : value Format.binary32.n (r - 1) ^ 2 + 2 ^ Format.binary32.q * value Format.binary32.n cap ≤
        2 ^ Format.binary32.q * value Format.binary32.n dcap)
    (heps_bound : 2 * spacing Format.binary32.n cap + spacing Format.binary32.n dcap ≤
        2 * value Format.binary32.n eps)
    (x y : Lane128 → F32) (l : Lane128) :
    let out := vpuHypotLt (BitVec.ofNat 32 r)
      (BitVec.ofNat 32 (Format.binary32.pack true cut)) (BitVec.ofNat 32 eps) x y
    out.amb l = false →
    out.lt l = Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 (x l).toNat (y l).toNat) r := by
  dsimp only [vpuHypotLt]
  have hinf32 : Format.binary32.inf = 0x7f800000 := by decide
  have hsign32 : Format.binary32.sign = 0x80000000 := by decide
  have hr_nat : (BitVec.ofNat 32 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have heps_nat : (BitVec.ofNat 32 eps).toNat = eps := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hcut_nat : (BitVec.ofNat 32 (Format.binary32.pack true cut)).toNat =
      Format.binary32.pack true cut := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hfc : cut < Format.binary32.inf := Nat.lt_of_le_of_lt hcut_le hcap
    simp only [Format.pack, ↓reduceIte]; omega
  rw [hr_nat, heps_nat]
  intro hamb
  by_cases hin : (x l).toNat % Format.binary32.sign < r ∧ (y l).toNat % Format.binary32.sign < r
  · have hbx : Ordered.ordLt .binary32 (vpuAbs32 (x l)).toNat r = true := by
      rw [vpuAbs32_toNat]; exact (Ordered.ordLt_abs_iff .binary32 (x l).toNat hr).mpr hin.1
    have hby : Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r = true := by
      rw [vpuAbs32_toNat]; exact (Ordered.ordLt_abs_iff .binary32 (y l).toNat hr).mpr hin.2
    simp only [hbx, hby, Bool.and_true] at hamb ⊢
    have ⟨_, hd_le, hguard⟩ := HypotCompare.fma2_uniform_guard_of_bound
      (f := .binary32) (nan := qnan32) (r := r) (cut := cut)
      (cap := cap) (dcap := dcap) (eps := eps)
      (by decide) (by decide) hr0 hr hcut_err hcut_le hcap hdcap
      hx_bound hd_bound heps_bound (x l).isLt (y l).isLt hin.1 hin.2
    let t := vpuFma32 (x l) (x l) (BitVec.ofNat 32 (Format.binary32.pack true cut))
    let d := vpuFma32 (y l) (y l) t
    have ht_eq : t.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 (x l).toNat) (read .binary32 (x l).toNat)
        (read .binary32 (Format.binary32.pack true cut)) := by
      simpa [t, hcut_nat] using vpuFma32_toNat (x l) (x l) (BitVec.ofNat 32 (Format.binary32.pack true cut))
    have hd_eq : d.toNat = Fused.fma .binary32 .nearest qnan32
        (read .binary32 (y l).toNat) (read .binary32 (y l).toNat)
        (read .binary32 (Fused.fma .binary32 .nearest qnan32
          (read .binary32 (x l).toNat) (read .binary32 (x l).toNat)
          (read .binary32 (Format.binary32.pack true cut)))) := by
      simpa [d, ht_eq] using vpuFma32_toNat (y l) (y l) t
    have hd_fin : d.toNat % Format.binary32.sign < Format.binary32.inf := by
      rw [hd_eq]; exact Nat.lt_of_le_of_lt hd_le hdcap
    have hgt_eps : eps < d.toNat % Format.binary32.sign := by
      apply Nat.lt_of_not_ge
      intro hle
      have htrue : Ordered.ordLe .binary32 (vpuAbs32 d).toNat eps = true := by
        rw [vpuAbs32_toNat]; exact (Ordered.ordLe_abs_iff .binary32 hd_fin heps_inf).mpr hle
      rw [hamb] at htrue; exact Bool.false_ne_true htrue
    have hpos_d : 0 < d.toNat % Format.binary32.sign := by omega
    apply Bool.eq_iff_iff.mpr
    rw [Ordered.ordLt_zero_iff .binary32 d.isLt hd_fin hpos_d, hd_eq]
    exact (hguard (hd_eq ▸ hgt_eps)).symm
  · have hinbox : (Ordered.ordLt .binary32 (vpuAbs32 (x l)).toNat r &&
        Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r) = false := by
      by_cases hbx : Ordered.ordLt .binary32 (vpuAbs32 (x l)).toNat r = true
      · rw [vpuAbs32_toNat] at hbx
        have hx := (Ordered.ordLt_abs_iff .binary32 (x l).toNat hr).mp hbx
        have hby : Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r = false := by
          cases h : Ordered.ordLt .binary32 (vpuAbs32 (y l)).toNat r
          · rfl
          · rw [vpuAbs32_toNat] at h
            exact False.elim (hin ⟨hx, (Ordered.ordLt_abs_iff .binary32 (y l).toNat hr).mp h⟩)
        rw [vpuAbs32_toNat] at hby
        simp [vpuAbs32_toNat, hbx, hby]
      · simp [Bool.eq_false_iff.mpr hbx]
    rw [hinbox, Bool.and_false]
    have hfalse : Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 (x l).toNat (y l).toNat) r = false := by
      rw [Bool.eq_false_iff]
      intro hlt
      have ⟨hx, hy, _⟩ := (HypotCompare.hypot_lt_iff (f := .binary32) (nan := qnan32) (r := r)
        (by decide) hr0 hr (x l).toNat (y l).toNat).mp hlt
      exact hin ⟨hx, hy⟩
    rw [hfalse]

end AsIf.TPU.MXU
