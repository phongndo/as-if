import AsIf.Optimizations.OnlineSoftmax

/-!
Exact power-of-four changes of scale in a rounded square root
followed by a rounded division. A concrete instance replaces
sqrt on positive binary32 subnormals by a shift, conversion to
binary32, and sqrt on a positive even integer.
-/

namespace AsIf.LiftRoot
open Grid Format IEEE754 OnlineSoftmax

private theorem shift_product {n i : Nat} (hn : 0 < n) (hi : n ≤ i) (s : Nat) :
    product n (i+s*n) = product n i * 2^(2*s) := by
  rw [product, product, value_add_mul_n hn hi, Nat.add_right_comm,
    value_add_mul_n hn (show n ≤ i+1 by omega), Nat.two_mul, Nat.pow_add]
  grind

/-- The original root is normal and above the first normal value.
The lifted input is finite by hypothesis. No hypothesis on the
position of its nearest root is required. -/
theorem transport {f : Format} {x y s : Nat} (xfin : x ≤ f.last) (yfin : y ≤ f.last)
    (large : product f.n f.n < radicand f.n f.q x)
    (scaled : value f.n y = value f.n x * 2^(2*s)) :
    root f.n f.q y f.last = root f.n f.q x f.last + s*f.n := by
  have one : 2^f.q ≤ value f.n (f.last+1) := by rw [f.endpoint]; exact f.one
  have a := (root_iff f.precision).mp (root_correct f.precision xfin one).2
  have b := (root_iff f.precision).mp (root_correct f.precision yfin one).2
  have cut (i : Nat) (hi : f.n ≤ i) :
      i+s*f.n < root f.n f.q y f.last ↔ i < root f.n f.q x f.last := by
    rw [b, a, shift_product f.nt hi, radicand, scaled, Nat.mul_right_comm, radicand,
        Nat.mul_lt_mul_right (Nat.pow_pos (by decide))]
  have h := (a f.n).mpr large
  have lo := cut (root f.n f.q x f.last-1) (by omega)
  have hi := cut (root f.n f.q x f.last) (by omega)
  omega

local notation "N" => (0x800000 : Nat)
local notation "one32" => (0x3f800000 : Nat)

private theorem normal_input {x : Nat} (hx : 0 < x) :
    product binary32.n binary32.n < radicand binary32.n binary32.q x := by
  have h : product binary32.n binary32.n < radicand binary32.n binary32.q 1 := by decide
  rcases Nat.eq_or_lt_of_le (show 1 ≤ x by omega) with eq|lt
  · rwa [← eq]
  exact Nat.lt_trans h (Nat.mul_lt_mul_of_pos_right (increasing binary32.nt lt)
    (Nat.pow_pos (by decide)))

private theorem float_root {x : Nat} (hx : 0 < x) (fin : x < binary32.inf) (nan : Nat) :
    fsqrt binary32 .rn nan x = root binary32.n binary32.q x binary32.last := by
  have sign := Nat.lt_trans fin binary32.room
  simp [fsqrt, Nat.mod_eq_of_lt sign, Nat.not_le.mpr sign, Nat.ne_of_gt hx,
    Nat.not_lt.mpr (Nat.le_of_lt fin), Nat.ne_of_lt fin]

theorem staged {x y s : Nat} (hx : 0 < x) (xfin : x < binary32.inf) (yfin : y < binary32.inf)
    (scaled : value binary32.n y = value binary32.n x * 2^(2*s)) (hs : s ≤ 127) (nan : Nat) :
    fdiv binary32 .rn nan (one32 + s*binary32.n) (fsqrt binary32 .rn nan y) =
    fdiv binary32 .rn nan one32 (fsqrt binary32 .rn nan x) := by
  have hy : 0 < y := by
    have pos : 0 < value binary32.n x := by
      have := increasing binary32.nt hx
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) this
    have : 0 < value binary32.n y := by rw [scaled]; exact Nat.mul_pos pos (Nat.pow_pos (by decide))
    by_cases z : y = 0
    · rw [z] at this; contradiction
    omega
  rw [float_root hy yfin, float_root hx xfin]
  have pr := normal_input hx
  have xl : x ≤ binary32.last := by unfold Format.last; omega
  have yl : y ≤ binary32.last := by unfold Format.last; omega
  have one : 2^binary32.q ≤ value binary32.n (binary32.last+1) := by rw [binary32.endpoint]; exact binary32.one
  have a := root_correct binary32.precision xl one
  have b := root_correct binary32.precision yl one
  have h := (root_iff binary32.precision).mp a.2 binary32.n
  have tr := transport xl yl pr scaled
  have fin : binary32.last < binary32.inf := by decide
  have ht := binary32.nt
  have num : one32+s*binary32.n < binary32.inf := by change one32+s*N < 0x7f800000; omega
  rw [fdiv_nonneg_rn binary32 nan num (Nat.lt_of_le_of_lt b.1 fin) (by omega) (by omega),
    fdiv_nonneg_rn binary32 nan (by decide) (Nat.lt_of_le_of_lt a.1 fin) (by decide) (by omega),
    tr, value_add_mul_n binary32.nt (show binary32.n ≤ one32 by decide), value_add_mul_n binary32.nt (by omega)]
  rw [Nat.mul_right_comm _ (2^s)]
  exact roundMag_mul_cancel binary32 .rn false

private theorem little {x : Nat} (tiny : x < N) : value binary32.n x = x := by
  change value N x = x
  simp [value, spacing, Nat.div_eq_of_lt tiny, Nat.mod_eq_of_lt tiny]

/-- Any nonzero fraction field shifted by k places in minimum-subnormal
units has an exact normal encoding at the two scales used below. -/
private theorem encode {x k : Nat} (hx : 0 < x) (tiny : x < N) (lo : 23 ≤ k) (hi : k ≤ 150) :
    ∃ i, i < binary32.inf ∧ value binary32.n i = x * 2^k := by
  have nz : x ≠ 0 := by omega
  have lg : x.log2 < 23 := (Nat.log2_lt nz).mpr tiny
  let off := 23-x.log2
  let m := x * 2^off
  let e := k-off+1
  have left : N ≤ m := by
    have y := Nat.mul_le_mul_right (2^off) (Nat.log2_self_le nz)
    rw [← Nat.pow_add, show x.log2+off = 23 by unfold off; omega] at y
    exact y
  have right : m < 2*N := by
    have lt := (Nat.log2_lt (k := x.log2+1) nz).mp (by omega)
    have y := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (n := off) (by decide : 0 < 2))
    rw [← Nat.pow_add, show x.log2+1+off = 24 by unfold off; omega] at y
    exact y
  have ep : 0 < e := by unfold e; omega
  have rem : m-N < N := by omega
  have le : e ≤ 151 := by unfold e; omega
  refine ⟨N*e+(m-N), ?_, ?_⟩
  · change _ < 0x7f800000
    omega
  change value N _ = _
  rw [value, spacing, Nat.mul_add_div (by decide : 0 < N), Nat.div_eq_of_lt rem, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt rem, ite_eq_right (by omega), Nat.add_sub_of_le left]
  unfold m
  rw [Nat.mul_assoc, ← Nat.pow_add, show off+(e-1) = k by unfold e off; omega]

/-- An exact left shift by one then CVTDQ2PS changes a positive
subnormal input by 2^150. Use 2^75 as the division numerator. -/
theorem via_conversion {x : Nat} (hx : 0 < x) (tiny : x < N) (nan : Nat) :
    fdiv binary32 .rn nan 0x65000000
      (fsqrt binary32 .rn nan (sInt32ToF binary32 .rn (2*x))) =
    fdiv binary32 .rn nan one32 (fsqrt binary32 .rn nan x) := by
  obtain ⟨i, fin, val⟩ := encode hx tiny (k := 150) (by decide) (by decide)
  have cast : sInt32ToF binary32 .rn (2*x) = i := by
    rw [sInt32ToF, Nat.mod_eq_of_lt (by omega : 2*x < 2^32)]
    simp only [ite_eq_right (by omega : 2*x ≠ 0), ite_eq_left (by omega : 2*x < 2^31), Format.pack,
      roundMag, Bool.false_eq_true, ↓reduceIte]
    rw [show 2*x*2^binary32.q = 1 * value binary32.n i by
      rw [val]; change 2*x*2^149 = 1*(x*2^150); omega]
    exact round_exact _ (by decide) (Nat.le_of_lt fin)
  rw [cast]
  apply staged (s := 75) hx (by change _ < 0x7f800000; omega) fin _ (by decide)
  rw [little tiny, val]

open Fused

private theorem lift_sub {x : Nat} (hx : 0 < x) (tiny : x < N) (nan : Nat) :
    ∃ i, i < binary32.inf ∧ value binary32.n i = x * 2^126 ∧
      fsub binary32 .rn nan (one32+x) one32 = i := by
  obtain ⟨i, fin, val⟩ := encode hx tiny (k := 126) (by decide) (by decide)
  refine ⟨i, fin, val, ?_⟩
  have bits : value binary32.n (one32+x) = (N+x)*2^126 := by
    change value N (N*127+x) = _
    rw [value, spacing, Nat.mul_add_div (by decide : 0 < N), Nat.div_eq_of_lt tiny,
      Nat.mul_add_mod, Nat.mod_eq_of_lt tiny]
    rfl
  have first : Fused.read binary32 (one32+x) = .finite ↑((N+x)*2^126 : Nat) false := by
    have h : one32+x < binary32.inf := by change _ < 0x7f800000; omega
    have hs := Nat.lt_trans h binary32.room
    simp [Fused.read, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs, Nat.ne_of_lt h,
      Nat.not_lt.mpr (Nat.le_of_lt h), bits]
  have second : Fused.read binary32 (one32 ^^^ binary32.sign) = .finite (-↑(N*2^126 : Nat)) true := by
    rfl
  have eq : (↑((N+x)*2^126 : Nat):Int) + -↑(N*2^126 : Nat) = ↑(value binary32.n i) := by
    rw [Nat.add_mul, Int.natCast_add, val]
    omega
  rw [fsub, first, second, addExact, eq, Exact.scale, ← Int.natCast_mul]
  have nneg (v : Nat) : negative (↑v) false = false := by simp [negative]
  simp only [reduceCtorEq, ↓reduceIte, nneg, Bool.false_and, writeMode,
    Format.pack, roundMag, Bool.false_eq_true, Int.natAbs_natCast]
  rw [Nat.mul_comm]
  exact round_exact _ (Nat.pow_pos (by decide)) (Nat.le_of_lt fin)

/-- Insert the exponent of one, subtract one and use numerator 2^63. -/
theorem via_subtraction {x : Nat} (hx : 0 < x) (tiny : x < N) (nan : Nat) :
    fdiv binary32 .rn nan 0x5f000000
      (fsqrt binary32 .rn nan (fsub binary32 .rn nan (one32+x) one32)) =
    fdiv binary32 .rn nan one32 (fsqrt binary32 .rn nan x) := by
  obtain ⟨i, fin, val, eq⟩ := lift_sub hx tiny nan
  rw [eq]
  apply staged (s := 63) hx (by change _ < 0x7f800000; omega) fin _ (by decide)
  rw [little tiny, val]

end AsIf.LiftRoot
