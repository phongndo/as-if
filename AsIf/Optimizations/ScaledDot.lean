import AsIf.Optimizations.QuantScale

/-!
Move a power-of-two activation scale past the rounding of an integer dot.
All magnitudes here count least binary32 subnormal units, 2⁻¹⁴⁹, except
raw products, which count squared units.
-/

namespace AsIf.ScaledDot
open Grid Format Fused IEEE754 QuantScale

set_option exponentiation.threshold 512

private abbrev F := binary32

/-- Nearest-even rounding of a nonnegative integer in least-subnormal units,
decoded back to those units. We use this only below the overflow boundary. -/
def rn (v : Nat) := value binary32.n (round binary32 1 v)

private theorem index_le {i j : Nat} (h : value F.n i ≤ value F.n j) : i ≤ j :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_le h (increasing F.nt lt)

private theorem round_val {k : Nat} (hk : k ≤ F.inf) :
    round F 1 (value F.n k) = k := by
  simpa only [Nat.one_mul] using round_exact F (by decide : 0 < 1) hk

private theorem round_le {a b : Nat} (h : a ≤ b) : round F 1 a ≤ round F 1 b :=
  round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ h)

private theorem round_fin {v : Nat} (hv : v ≤ value F.n F.last) :
    round F 1 v < F.inf := by
  have le := round_le hv
  rw [round_val (by decide : F.last ≤ F.inf)] at le
  exact Nat.lt_of_le_of_lt le (by decide)

/-- A left shift on the least-subnormal grid commutes with rounding.
The smaller input may be subnormal or zero. Above the first normal,
both cuts scale together, preserving ownership of ties. -/
theorem round_shift {v s : Nat} (h : v * 2^s ≤ value binary32.n binary32.last) :
    rn (v * 2^s) = rn v * 2^s := by
  by_cases small : v < F.n
  · obtain ⟨k, hk, hv⟩ := EFT.exists_code_of_mant F (by omega) h
    have flat : value F.n v = v := by
      simp [value, spacing, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
    have exact_v : round F 1 v = v := by
      simpa only [flat] using round_val (Nat.le_trans (Nat.le_of_lt small) (by decide))
    unfold rn
    rw [← hv, round_val (Nat.le_of_lt hk), hv, exact_v, flat]
  · have hv : value F.n (F.n + s * F.n) = F.n * 2^s := by
      rw [OnlineSoftmax.value_add_mul_n F.nt (Nat.le_refl F.n)]
      rfl
    have lo : value F.n (F.n + s * F.n) ≤ v * 2^s := by
      rw [hv]
      exact Nat.mul_le_mul_right _ (Nat.le_of_not_gt small)
    have bound := index_le (Nat.le_trans lo h)
    have norm := round_le lo
    rw [round_val (Nat.le_trans bound (by decide))] at norm
    have shifted := OnlineSoftmax.round_scale_down F (by decide) (by decide) norm (round_fin h)
    have cancel : round F (1 * 2^s) (v * 2^s) = round F 1 v :=
      OnlineSoftmax.roundMag_mul_cancel F .rn false
    rw [cancel] at shifted
    unfold rn
    rw [shifted, OnlineSoftmax.value_sub_mul_n F.nt norm]

/-- Power-of-two rescaling commutes with rounding if both exact inputs
lie on the integer grid and neither exceeds the largest finite value. -/
theorem round_dyadic {v x p : Nat} (hx : x = 0 ∨ ∃ s, x = 2^s)
    (heq : v * x = p * 2^binary32.q)
    (hv : v ≤ value binary32.n binary32.last)
    (hp : p ≤ value binary32.n binary32.last) :
    rn v * x = rn p * 2^binary32.q := by
  rcases hx with rfl | ⟨s, rfl⟩
  · have h : p = 0 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos F.q)
      (by rw [← heq, Nat.mul_zero, Nat.zero_mul])
    have zero : rn 0 = 0 := congrArg (value F.n) (round_val (Nat.zero_le _))
    rw [h, Nat.mul_zero, zero, Nat.zero_mul]
  rcases Nat.le_total F.q s with hi | lo
  · have factor : 2^s = 2^(s-F.q) * 2^F.q := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hi]
    rw [factor, ← Nat.mul_assoc] at heq ⊢
    have eq := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos F.q) heq
    subst p
    rw [round_shift hp]
  · have factor : 2^F.q = 2^(F.q-s) * 2^s := by
      rw [← Nat.pow_add, Nat.sub_add_cancel lo]
    rw [factor, ← Nat.mul_assoc] at heq ⊢
    have eq := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos s) heq
    subst v
    rw [round_shift hv]

/-- For a representable input just below 2¹¹³ the largest possible
group-32 dot scales it to at most the largest finite binary32 value. -/
private theorem dot_bound {v d : Nat} (hv : v < 2^262) (hr : rn v = v)
    (hd : d ≤ 32768) : v*d ≤ value F.n F.last := by
  have le : v ≤ value F.n 0x77ffffff := by
    have lt : value F.n (round F 1 v) < value F.n 0x78000000 := by
      change rn v < 2^262
      rwa [hr]
    have idx : round F 1 v < 0x78000000 :=
      Nat.lt_of_not_ge fun h => Nat.not_lt_of_le (monotone F.nt h) lt
    rw [← hr]
    exact monotone F.nt (show round F 1 v ≤ 0x77ffffff by omega)
  exact Nat.le_trans (Nat.mul_le_mul le hd) (by decide)

/-- Input word magnitude, valid as a finite value below the infinity code. -/
def mag (w : Nat) := value binary32.n (w % binary32.sign)

private def signBit (w : Nat) := decide (F.sign ≤ w)

private def signed (s : Bool) (m : Nat) : Int := if s then -↑m else ↑m

private def num (s : Bool) (m : Nat) : Exact := .finite (signed s m) s

private theorem negative_signed (s : Bool) (m : Nat) : negative (signed s m) s = s := by
  cases s <;> simp [negative, signed] <;> omega

private theorem num_mul (s t : Bool) (m n : Nat) :
    (num s m).mul (num t n) = num (s ^^ t) (m*n) := by
  simp only [num, Exact.mul, negative_signed]
  cases s <;> cases t <;> simp [signed, Int.neg_mul, Int.mul_neg]

private theorem num_scale (s : Bool) (m q : Nat) :
    (num s m).scale q = num s (m * 2^q) := by
  cases s <;> simp [num, signed, Exact.scale, Int.neg_mul]

private theorem read_num {w : Nat} (hw : w % F.sign < F.inf) :
    read F w = num (signBit w) (mag w) := by
  simp only [Fused.read, Nat.not_lt.mpr (Nat.le_of_lt hw), Nat.ne_of_lt hw, ↓reduceIte]
  rfl

private theorem read_dot {d : Int} (hd : d.natAbs ≤ 32768) :
    read F (dotWord d) = num (decide (d < 0)) (d.natAbs * 2^F.q) := by
  rw [read_dotWord hd, ← num_scale]
  have eq : signed (decide (d < 0)) d.natAbs = d := by
    simp only [signed, decide_eq_true_eq]
    split <;> omega
  rw [num, eq, Exact.scale]

private theorem read_mul (nan : Nat) {a b m n v : Nat} {s t : Bool}
    (ha : read F a = num s m) (hb : read F b = num t n)
    (heq : m * n = v * 2^F.q) (hv : v ≤ value F.n F.last) :
    read F (fmul F .rn nan a b) = num (s ^^ t) (rn v) := by
  have abs (s : Bool) (m : Nat) : (signed s m).natAbs = m := by
    cases s <;> simp [signed]
  have cancel : round F (2^F.q) (v * 2^F.q) = round F 1 v := by
    simpa only [Nat.one_mul, roundMag_rn] using
      OnlineSoftmax.roundMag_mul_cancel F .rn false (d := 1) (z := v) (s := F.q)
  have fin := round_fin hv
  rw [fmul, ha, hb, num_mul, heq]
  simp only [num, writeMode, negative_signed, abs, roundMag_rn, cancel]
  rw [read_pack _ (Nat.lt_trans fin F.room),
    ite_eq_right (Nat.not_lt.mpr (Nat.le_of_lt fin)), ite_eq_right (Nat.ne_of_lt fin)]
  rfl

private theorem add_scaled (a : Exact) (s : Bool) (v : Nat) :
    addExact .rn ((num s v).scale F.q) (a.scale F.q) =
      (addExact .rn a (num s v)).scale F.q := by
  have sign_scaled (u : Int) (z : Bool) :
      negative (u * ↑(2^F.q : Nat)) z = negative u z := by
    have pos : (0 : Int) < ↑(2^F.q : Nat) := Int.natCast_pos.mpr (Nat.two_pow_pos _)
    have neg := Int.mul_lt_mul_right (b := u) (c := 0) pos
    rw [Int.zero_mul] at neg
    simp only [negative, neg, Int.mul_eq_zero, Int.ne_of_gt pos, or_false]
  cases a with
  | nan | infinity => rfl
  | finite b zb =>
    simp only [num, addExact, Exact.scale, sign_scaled, Int.add_mul,
      ite_eq_right (by decide : RMode.rn ≠ RMode.rd)]
    rw [Int.add_comm, Bool.and_comm]

/-- Compute the rounded weight-dot product before applying the activation
scale. Both signs of a finite power of two or zero are allowed. The limits
on the weight and exact scale product are strict 2¹¹³ bounds in real units.
The product must lie on the 2⁻¹⁴⁹ grid. The weight may use all 24 bits.

Equality is of output words for any accumulator, including infinities,
signed zeros and NaNs with the same chosen NaN result. Both sides use
nearest-even with gradual underflow. Status flags are outside the model. -/
theorem guarded_fma (nan acc : Nat) {w x : Nat} {d : Int}
    (hw : mag w < 2^262) (hx : x % binary32.sign < binary32.inf)
    (power : mag x = 0 ∨ ∃ s, mag x = 2^s)
    (grid : ∃ p < 2^262, mag w * mag x = p * 2^binary32.q)
    (hd : d.natAbs ≤ 32768) :
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord d)) x acc =
      fadd binary32 .rn nan acc
        (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord d)) := by
  obtain ⟨p, hp, heq⟩ := grid
  have fw : w % F.sign < F.inf :=
    Nat.lt_of_not_ge fun h =>
      Nat.not_lt_of_le (Nat.le_trans (by decide : 2^262 ≤ value F.n F.inf)
        (monotone F.nt h)) hw
  have wr : rn (mag w) = mag w := by
    unfold rn mag
    rw [round_val (Nat.le_of_lt fw)]
  have fits : 2^262 ≤ value F.n F.last := by decide
  have small := Nat.le_trans (Nat.le_of_lt hp) fits
  have pr : rn p = p := by
    have shifted := round_dyadic power heq (Nat.le_trans (Nat.le_of_lt hw) fits) small
    rw [wr, heq] at shifted
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos F.q) shifted.symm
  have wd := dot_bound hw wr hd
  have pd := dot_bound hp pr hd
  have shifted : rn (mag w * d.natAbs) * mag x = rn (p * d.natAbs) * 2^F.q := by
    apply round_dyadic power _ wd pd
    rw [Nat.mul_right_comm, heq, Nat.mul_right_comm]
  have lhs := read_mul nan (read_num fw) (read_dot hd) (Nat.mul_assoc _ _ _).symm wd
  have scale := read_mul nan (read_num fw) (read_num hx) heq small
  rw [pr] at scale
  have rhs := read_mul nan scale (read_dot hd) (Nat.mul_assoc _ _ _).symm pd
  have sign (a b c : Bool) : (a ^^ b ^^ c) = (a ^^ c ^^ b) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, fadd, lhs, read_num hx, rhs,
    num_mul, shifted]
  rw [sign (signBit w) (decide (d < 0)), ← num_scale, add_scaled]

/-- Packing check for signed zero or a magnitude from the lower code
through 1/2 (excluded), with the low 13 fraction bits clear. -/
def HalfWeight (lo w : Nat) : Prop :=
  let u := w &&& 0x7fffffff
  u = 0 ∨ (lo ≤ u ∧ u < 0x3f000000 ∧ w &&& 0x1fff = 0)

/-- +0 or a positive normal power of two through 2¹¹⁴. -/
def PowerActivation (x : Nat) : Prop :=
  x ≤ 0x78800000 ∧ x &&& 0x007fffff = 0

private theorem weight_shape {lo w : Nat} (hw : HalfWeight lo w) (hlo : 0x38800000 ≤ lo) :
    ∃ m < 2048, ∃ e ≤ 137, 125 ≤ e ∧ (0x39000000 ≤ lo → 126 ≤ e) ∧ mag w = m * 2^e := by
  unfold HalfWeight at hw
  rw [show 0x7fffffff = 2^31 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hw
  change w % F.sign = 0 ∨ (lo ≤ w % F.sign ∧ w % F.sign < 0x3f000000 ∧ _) at hw
  rcases hw with z | ⟨lower, upper, low⟩
  · refine ⟨0, by decide, 126, by decide, by decide, fun _ => by decide, ?_⟩
    unfold mag
    rw [z, Nat.zero_mul]
    rfl
  rw [show 0x1fff = 2^13 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
  have zero : w % F.sign % 8192 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 8192 ∣ F.sign)]
    exact low
  let i := w % F.sign / 8192
  refine ⟨Dyadic.mant 1024 i, ?_, Dyadic.shift 1024 i + 13, ?_, ?_, ?_, ?_⟩
  · unfold Dyadic.mant
    split <;> omega
  · unfold Dyadic.shift i
    omega
  · unfold Dyadic.shift i
    omega
  · unfold Dyadic.shift i
    omega
  · change value (8192 * 1024) (w % F.sign) = _
    rw [refine_value, zero, Nat.zero_mul, Nat.add_zero, Dyadic.fields,
      Nat.mul_comm 8192, Nat.pow_add, ← Nat.mul_assoc]

private theorem activation_shape {x : Nat} (hx : PowerActivation x) :
    x % F.sign < F.inf ∧
    (mag x = 0 ∨ ∃ j ≤ 263, 23 ≤ j ∧ (x ≠ 0x00800000 → 24 ≤ j) ∧ mag x = 2^j) := by
  obtain ⟨hi, low⟩ := hx
  rw [show 0x007fffff = 2^23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at low
  change x % F.n = 0 at low
  unfold mag
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hi (by decide : 0x78800000 < F.sign))]
  refine ⟨Nat.lt_of_le_of_lt hi (by decide), ?_⟩
  rw [value, low, Nat.add_zero]
  split
  · exact Or.inl (Nat.zero_mul _)
  · refine Or.inr ⟨23 + (x / F.n - 1), ?_, by omega, ?_, ?_⟩
    · change 23 + (x / 8388608 - 1) ≤ 263
      omega
    · rename_i nz
      change x % 8388608 = 0 at low
      change x / 8388608 ≠ 0 at nz
      change x ≠ 0x00800000 → 24 ≤ 23 + (x / 8388608 - 1)
      omega
    · rw [Nat.pow_add]
      rfl

/-- The lower limit is 2⁻¹³ for the smallest normal activation. At any
larger nonzero activation, 2⁻¹⁴ suffices. The two shifts then supply at
least 149 bits, so removing the extra grid factor loses no information. -/
theorem half_grid {lo w x : Nat} (hw : HalfWeight lo w) (hx : PowerActivation x)
    (lower : 0x38800000 ≤ lo) (seam : 0x39000000 ≤ lo ∨ x ≠ 0x00800000) :
    mag w < 2^262 ∧ x % binary32.sign < binary32.inf ∧
    (mag x = 0 ∨ ∃ s, mag x = 2^s) ∧
    (∃ p < 2^262, mag w * mag x = p * 2^binary32.q) := by
  obtain ⟨m, hm, e, he, emin, enext, wval⟩ := weight_shape hw lower
  obtain ⟨fin, act⟩ := activation_shape hx
  have fits (s : Nat) (hs : s ≤ 251) : m * 2^s < 2^262 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (show m ≤ 2047 by omega)
      (Nat.pow_le_pow_right (by decide) hs)) (by decide)
  refine ⟨by rw [wval]; exact fits e (by omega), fin, ?_⟩
  rcases act with z | ⟨j, hj, jmin, jnext, xval⟩
  · exact ⟨Or.inl z, 0, by decide, by rw [z, Nat.mul_zero, Nat.zero_mul]⟩
  have exact_shift : binary32.q ≤ e+j := by
    change 149 ≤ e+j
    rcases seam with high | large
    · have := enext high
      omega
    · have := jnext large
      omega
  refine ⟨Or.inr ⟨j, xval⟩, m * 2^(e+j-binary32.q), fits _ ?_, ?_⟩
  · change e+j-149 ≤ 251
    omega
  · rw [wval, xval, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      Nat.sub_add_cancel exact_shift]

/-- Independent packing and activation checks for the reordered FMA. -/
theorem half_fma (nan acc : Nat) {w x : Nat} {d : Int}
    (hw : HalfWeight 0x39000000 w) (hx : PowerActivation x) (hd : d.natAbs ≤ 32768) :
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord d)) x acc =
      fadd binary32 .rn nan acc
        (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord d)) := by
  obtain ⟨bound, fin, power, grid⟩ := half_grid hw hx (by decide) (Or.inl (by decide))
  exact guarded_fma nan acc bound fin power grid hd

/-- All widened binary16 normals of magnitude below 1/2 are allowed when
the activation scan excludes the smallest positive normal binary32 scale. -/
theorem half_fma_wide (nan acc : Nat) {w x : Nat} {d : Int}
    (hw : HalfWeight 0x38800000 w) (hx : PowerActivation x) (hne : x ≠ 0x00800000)
    (hd : d.natAbs ≤ 32768) :
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord d)) x acc =
      fadd binary32 .rn nan acc
        (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord d)) := by
  obtain ⟨bound, fin, power, grid⟩ := half_grid hw hx (by decide) (Or.inr hne)
  exact guarded_fma nan acc bound fin power grid hd

/-- Lowering the weight limit without checking the activation fails. The
scale product rounds from 512.5 subnormal units to 512 before doubling. -/
theorem seam_witness :
    let w := 0x38802000
    let x := 0x00800000
    let nan := 0x7fc00000
    HalfWeight 0x38800000 w ∧ ¬HalfWeight 0x39000000 w ∧ PowerActivation x ∧
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord 2)) x 0 = 1025 ∧
    fadd binary32 .rn nan 0
      (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord 2)) = 1024 := by
  unfold HalfWeight PowerActivation
  decide +kernel

/-- At the excluded upper weight limit, rounding the unfused product
overflows before the accumulator can cancel half of it. -/
theorem overflow_witness :
    let w := 0x3f000000
    let x := 0x78800000
    let nan := 0x7fc00000
    let acc := 0xff000000
    ¬HalfWeight 0x39000000 w ∧ PowerActivation x ∧
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord 32768)) x acc = 0x7f000000 ∧
    fadd binary32 .rn nan acc
      (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord 32768)) = 0x7f800000 := by
  unfold HalfWeight PowerActivation
  decide +kernel

/-- Allowing one fraction bit in the activation can change the answer
even at dot 1. Its scale product has a 2⁻³⁵ term lost to rounding. -/
theorem power_witness :
    let w := 0x3e802000
    let x := 0x3f800001
    let nan := 0x7fc00000
    let acc := 0xbe802001
    HalfWeight 0x39000000 w ∧ ¬PowerActivation x ∧
    IEEE754.fma binary32 .rn nan (fmul binary32 .rn nan w (dotWord 1)) x acc = 0x2e000000 ∧
    fadd binary32 .rn nan acc
      (fmul binary32 .rn nan (fmul binary32 .rn nan w x) (dotWord 1)) = 0 := by
  unfold HalfWeight PowerActivation
  decide +kernel

end AsIf.ScaledDot
