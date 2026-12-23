import AsIf.Math64.Fmaf
import AsIfReal.Math64.Nearest

/-!
`fmaf` of `kernels/math64/fmaf.h` for all 2⁹⁶ triples of words: `x*y + z` is rounded once, to
nearest even.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.EFT.Lane
open AsIf.Fused (negative Exact)

set_option exponentiation.threshold 2200

/-! Facts for any format, so that no proof evaluates the constants of one. -/

/-- The nearest code of a signed exact number is its rounding in the sense of the real numbers. -/
theorem rounds_pack (f : Format) {v : ℤ} {d : ℕ} (hd : 0 < d) (nz : v ≠ 0) (z : Bool) :
    Rounds f ((v:ℝ)/(d*2^f.q)) (f.pack (negative v z) (round f d v.natAbs)) := by
  have near := nearest_round f hd v.natAbs
  have pos : (0:ℝ) < d*2^f.q := by
    have : (0:ℝ) < d := by exact_mod_cast hd
    positivity
  rcases lt_or_gt_of_ne nz with neg | posi
  · have s : negative v z = true := by simp [negative, neg]
    have c : -(v:ℝ) = (v.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, abs_of_neg neg]; push_cast; rfl
    rw [s]
    refine .inr ⟨div_neg_of_neg_of_pos (by exact_mod_cast neg) pos, by simp [Format.pack], ?_⟩
    rw [← neg_div, c]
    simpa [Format.pack] using near
  · have s : negative v z = false := by simp [negative]; omega
    have c : (v:ℝ) = (v.natAbs : ℝ) := by rw [Nat.cast_natAbs, abs_of_pos posi]
    rw [s]
    refine .inl ⟨div_pos (by exact_mod_cast posi) pos, ?_⟩
    rw [c]
    simpa [Format.pack] using near

theorem round_nothing (f : Format) {d : ℕ} (hd : 0 < d) : round f d 0 = 0 := by
  simpa [value] using round_exact f hd (Nat.zero_le f.inf)

/-- A NaN, an infinity or a number. -/
theorem kinds (f : Format) {b : ℕ} (hb : b < 2*f.sign) :
    (f.inf < b % f.sign ∧ Fused.read f b = .nan) ∨
    (b % f.sign = f.inf ∧ Fused.read f b = .infinity (decide (f.sign ≤ b)) ∧
      f.pack (decide (f.sign ≤ b)) f.inf = b) ∨
    (b % f.sign < f.inf ∧ Fused.read f b = .finite (EFT.signedVal f b) (decide (f.sign ≤ b)) ∧
      (b % f.sign = 0 ↔ EFT.signedVal f b = 0)) := by
  obtain ⟨s, m, hm, rfl⟩ := Format.words hb
  rw [Fused.read_pack s hm, EFT.signedVal_pack f s hm, (Format.packed s hm).1,
    (Format.packed s hm).2]
  rcases Nat.lt_trichotomy m f.inf with h | h | h
  · refine .inr (.inr ⟨h, by rw [ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩)
    have zero : value f.n 0 = 0 := by simp [value]
    have pos : m ≠ 0 → 0 < value f.n m := fun n => by
      have := increasing f.nt (Nat.pos_of_ne_zero n)
      omega
    constructor
    · rintro rfl
      simp [zero]
    · intro e
      by_contra n
      have := pos n
      split at e <;> omega
  · exact .inr (.inl ⟨h, by rw [ite_eq_right (by omega), ite_eq_left h], by rw [h]⟩)
  · exact .inl ⟨h, by rw [ite_eq_left h]⟩

/-! Binary32 words -/

/-- An infinity with a sign. -/
def infinite (s : Bool) : W := bif s then 0xff800000#32 else 0x7f800000#32

/-- A zero with a sign. -/
def zero32 (s : Bool) : W := bif s then 0x80000000#32 else 0#32

theorem msb32 (w : W) : w.msb = decide (Format.binary32.sign ≤ w.toNat) := BitVec.msb_eq_decide w

theorem rounds32_word {v : ℝ} {m : ℕ} (h : m < 2^32) (r : Rounds .binary32 v m) :
    Rounds32 v (BitVec.ofNat 32 m) := by
  unfold Rounds32
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem pack_lt (f : Format) {d : ℕ} (hd : 0 < d) (s : Bool) (n : ℕ) :
    f.pack s (round f d n) < 2*f.sign := by
  have := (round_correct f hd n).1
  have := f.room
  unfold Format.pack
  split <;> omega

/-! The theorems -/

/-- **Every triple of words** gives the exact fused operation of the project, which the vector and
scalar proofs for x86, AArch64 and RISC-V use. -/
theorem fmaf_eq_fused (x y z : W) : as_if_fmaf_cr x y z = fmaf x y z := Fmaf.eq_fused x y z

theorem numerator_zero {a : ℤ} {t : ℝ} (ht : 0 < t) (h : (a:ℝ)/t = 0) : a = 0 :=
  Int.cast_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right ht.ne')

theorem over_scale {t : ℝ} (ht : 0 < t) (a b c : ℝ) : a/t*(b/t) + c/t = (a*b + c*t)/(t*t) := by
  field_simp

/-- The exact sum as a real number. -/
theorem total_real (x y z : W) {q d : ℕ} (hq : q = 149) (hd : d = 2^q) :
    real x * real y + real z = (Fmaf.total x y z : ℝ)/(d*2^q) := by
  have e : Fmaf.total x y z = val x * val y + val z * (d : ℤ) := by rw [hd, hq]; rfl
  have r (w : W) : real w = (val w : ℝ)/2^q := by rw [hq]; rfl
  have c : (d : ℝ) = 2^q := by rw [hd]; push_cast; rfl
  rw [r, r, r, e, c, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, c]
  exact over_scale (two_pow_pos q) _ _ _

/-- The result for finite operands: the code of the rounded sum, with its sign. -/
theorem finite_code {x y z : W} (hx : finite x) (hy : finite y) (hz : finite z) {d : ℕ}
    (hd : d = 2^149) :
    as_if_fmaf_cr x y z = BitVec.ofNat 32 (Format.binary32.pack (negative (Fmaf.total x y z)
      (negative (val x * val y) (x.msb ^^ y.msb) && z.msb))
      (round .binary32 d (Fmaf.total x y z).natAbs)) := by
  rw [fmaf_eq_fused, show fmaf x y z = fused x y z from rfl, Fmaf.fused_finite hx hy hz, hd,
    msb32, msb32, msb32]

/-- **`fmaf` is correctly rounded** for all finite `x`, `y`, `z` with `x*y + z ≠ 0`, also when the
result underflows or overflows. -/
theorem fmaf_correct {x y z : W} (hx : finite x) (hy : finite y) (hz : finite z)
    (nz : real x * real y + real z ≠ 0) :
    Rounds32 (real x * real y + real z) (as_if_fmaf_cr x y z) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 149 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2^q := ⟨_, rfl⟩
  have pos : 0 < d := by rw [hd]; positivity
  rw [finite_code hx hy hz (hd.trans (by rw [hq]))]
  rw [total_real x y z hq hd] at nz ⊢
  have n : Fmaf.total x y z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_div] at nz
    exact nz rfl
  have := rounds_pack .binary32 pos n
    (negative (val x * val y) (x.msb ^^ y.msb) && z.msb)
  rw [show Format.binary32.q = q from hq.symm] at this
  exact rounds32_word (pack_lt _ pos _ _) this

/-- The signs of an exact zero sum. A nonzero product then has the sign opposite to `z`. -/
theorem zero_signs {a b c t : ℤ} {p q r : Bool} (ha : negative a p = p)
    (hb : negative b q = q) (hc : negative c r = r) (h : a*b + c*t = 0) :
    (negative (a*b) (p ^^ q) && r) = ((p ^^ q) && r) := by
  by_cases ab : a*b = 0
  · simp [negative, ab]
  have a0 : a ≠ 0 := left_ne_zero_of_mul ab
  have b0 : b ≠ 0 := right_ne_zero_of_mul ab
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at h
    exact ab h
  simp only [negative, a0, b0, c0, decide_false, Bool.false_and, Bool.or_false] at ha hb hc
  simp only [negative, ab, decide_false, Bool.false_and, Bool.or_false]
  rw [← ha, ← hb]
  congr 1
  rcases lt_or_gt_of_ne a0 with a1 | a1 <;> rcases lt_or_gt_of_ne b0 with b1 | b1
  · rw [decide_eq_true a1, decide_eq_true b1, decide_eq_false (mul_pos_of_neg_of_neg a1 b1).not_gt]
    rfl
  · rw [decide_eq_true a1, decide_eq_false b1.not_gt, decide_eq_true (mul_neg_of_neg_of_pos a1 b1)]
    rfl
  · rw [decide_eq_false a1.not_gt, decide_eq_true b1, decide_eq_true (mul_neg_of_pos_of_neg a1 b1)]
    rfl
  · rw [decide_eq_false a1.not_gt, decide_eq_false b1.not_gt, decide_eq_false (mul_pos a1 b1).not_gt]
    rfl

/-- **An exact zero is `+0`**, except that it is `-0` when the product and `z` both have a minus
sign. Then the product and `z` are zeros themselves. -/
theorem fmaf_zero {x y z : W} (hx : finite x) (hy : finite y) (hz : finite z)
    (h : real x * real y + real z = 0) :
    as_if_fmaf_cr x y z = zero32 ((x.msb ^^ y.msb) && z.msb) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 149 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2^q := ⟨_, rfl⟩
  have pos : 0 < d := by rw [hd]; positivity
  have t : Fmaf.total x y z = 0 := by
    rw [total_real x y z hq hd] at h
    exact numerator_zero (mul_pos (Nat.cast_pos.mpr pos) (two_pow_pos q)) h
  have e : Fmaf.total x y z = val x * val y + val z * (d : ℤ) := by rw [hd, hq]; rfl
  have s := zero_signs (p := x.msb) (q := y.msb) (r := z.msb)
    (by rw [msb32]; exact Widen.negative_val x) (by rw [msb32]; exact Widen.negative_val y)
    (by rw [msb32]; exact Widen.negative_val z) (e.symm.trans t)
  rw [finite_code hx hy hz (hd.trans (by rw [hq])), t, s, Int.natAbs_zero, round_nothing _ pos]
  cases (x.msb ^^ y.msb) && z.msb <;> rfl

/-! Infinities and NaNs -/

/-- The kinds of binary32 words. The last fact lets the proof below close the case by `simp`. -/
theorem kinds32 (w : W) :
    (0x7f800000 < w.toNat % 2^31 ∧ Fused.read .binary32 w.toNat = .nan ∧ True ∧ True) ∨
    (w.toNat % 2^31 = 0x7f800000 ∧ Fused.read .binary32 w.toNat = .infinity w.msb ∧
      w = infinite w.msb ∧ True) ∨
    (¬ 0x7f800000 < w.toNat % 2^31 ∧ Fused.read .binary32 w.toNat = .finite (val w) w.msb ∧
      ¬ w.toNat % 2^31 = 0x7f800000 ∧ (w.toNat % 2^31 = 0 ↔ val w = 0)) := by
  rw [msb32]
  rcases kinds .binary32 (b := w.toNat) w.isLt with ⟨h, e⟩ | ⟨h, e, c⟩ | ⟨h, e, c⟩
  · exact .inl ⟨h, e, trivial, trivial⟩
  · refine .inr (.inl ⟨h, e, ?_, trivial⟩)
    apply BitVec.eq_of_toNat_eq
    rw [← c]
    generalize decide (Format.binary32.sign ≤ w.toNat) = s
    cases s <;> rfl
  · exact .inr (.inr ⟨Nat.not_lt.mpr (Nat.le_of_lt h), e, Nat.ne_of_lt h, c⟩)

theorem finite_word {w : W} (a : ¬ 0x7f800000 < w.toNat % 2^31)
    (b : ¬ w.toNat % 2^31 = 0x7f800000) : finite w :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_lt a) b

/-- The exact fused operation and its encoding, for signs `p`, `q`, `r`. -/
theorem fused_words (x y z : W) : fused x y z = BitVec.ofNat 32 (Fused.write .binary32 .nearest
    0x7fc00000 (((Fused.read .binary32 x.toNat).mul (Fused.read .binary32 y.toNat)).add .nearest
      ((Fused.read .binary32 z.toNat).scale 149))) := rfl

theorem write_nan : BitVec.ofNat 32 (Fused.write .binary32 .nearest 0x7fc00000 .nan) =
    0x7fc00000#32 := rfl

theorem write_infinity (s : Bool) :
    BitVec.ofNat 32 (Fused.write .binary32 .nearest 0x7fc00000 (.infinity s)) = infinite s := by
  cases s <;> rfl

/-- **Infinities and NaNs.** A NaN operand gives a NaN. Then `∞*0` is a NaN, and so is an infinite
product minus an infinity. Every other infinite product keeps its sign, and a finite product leaves
the infinite `z`. The NaN is `0x7fc00000`. -/
theorem fmaf_special {x y z : W} (h : ¬ (finite x ∧ finite y ∧ finite z)) :
    as_if_fmaf_cr x y z =
      if 0x7f800000 < x.toNat % 2^31 ∨ 0x7f800000 < y.toNat % 2^31 ∨
          0x7f800000 < z.toNat % 2^31 then 0x7fc00000#32
      else if x.toNat % 2^31 = 0x7f800000 ∨ y.toNat % 2^31 = 0x7f800000 then
        if x.toNat % 2^31 = 0 ∨ y.toNat % 2^31 = 0 ∨
            (z.toNat % 2^31 = 0x7f800000 ∧ z.msb ≠ (x.msb ^^ y.msb)) then 0x7fc00000#32
        else infinite (x.msb ^^ y.msb)
      else infinite z.msb := by
  rw [fmaf_eq_fused, show fmaf x y z = fused x y z from rfl, fused_words]
  have sx := Widen.negative_val x
  have sy := Widen.negative_val y
  rw [← msb32] at sx sy
  have fin (kx : ¬ 0x7f800000 < x.toNat % 2^31) (ax : ¬ x.toNat % 2^31 = 0x7f800000)
      (ky : ¬ 0x7f800000 < y.toNat % 2^31) (ay : ¬ y.toNat % 2^31 = 0x7f800000)
      (kz : ¬ 0x7f800000 < z.toNat % 2^31) (az : ¬ z.toNat % 2^31 = 0x7f800000) : False :=
    h ⟨finite_word kx ax, finite_word ky ay, finite_word kz az⟩
  have kx := kinds32 x
  have ky := kinds32 y
  have kz := kinds32 z
  generalize x.toNat % 2^31 = a at *
  generalize y.toNat % 2^31 = b at *
  generalize z.toNat % 2^31 = c at *
  generalize Fused.read .binary32 x.toNat = ex at *
  generalize Fused.read .binary32 y.toNat = ey at *
  generalize Fused.read .binary32 z.toNat = ez at *
  generalize x.msb = p at *
  generalize y.msb = q at *
  generalize z.msb = r at *
  generalize val x = u at *
  generalize val y = v at *
  generalize val z = w at *
  clear h
  have mul_nan (e : Exact) : e.mul .nan = .nan := by cases e <;> rfl
  have nan_mul (e : Exact) : Exact.nan.mul e = .nan := by cases e <;> rfl
  have add_nan (e : Exact) : e.add .nearest .nan = .nan := by cases e <;> rfl
  have nan_add (e : Exact) : Exact.nan.add .nearest e = .nan := by cases e <;> rfl
  rcases kx with ⟨kx, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kx, rfl, ax, bx⟩
  · rw [ite_eq_left (.inl kx), nan_mul, nan_add, write_nan]
  · rcases ky with ⟨ky, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨ky, rfl, ay, cy⟩
    · rw [ite_eq_left (.inr (.inl ky)), mul_nan, nan_add, write_nan]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale, write_nan,
          write_infinity]
      · simp [Exact.mul, Exact.add, Exact.scale, write_infinity, kz, az]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · by_cases v0 : v = 0
        · simp [Exact.mul, Exact.add, Exact.scale, write_nan, ky, cy, v0]
        · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale, write_nan,
            write_infinity, ky, cy, v0, sy]
      · by_cases v0 : v = 0 <;>
          simp [Exact.mul, Exact.add, Exact.scale, write_nan, write_infinity, ky, cy, v0, sy, kz, az]
  · rcases ky with ⟨ky, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨ky, rfl, ay, cy⟩
    · rw [ite_eq_left (.inr (.inl ky)), mul_nan, nan_add, write_nan]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · by_cases u0 : u = 0
        · simp [Exact.mul, Exact.add, Exact.scale, write_nan, kx, bx, u0]
        · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale, write_nan,
            write_infinity, kx, bx, u0, sx]
      · by_cases u0 : u = 0 <;>
          simp [Exact.mul, Exact.add, Exact.scale, write_nan, write_infinity, kx, bx, u0, sx, kz, az,
            Bool.xor_comm q p]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · simp [Exact.mul, Exact.add, Exact.scale, write_infinity, kx, ky, ax, ay]
      · exact (fin kx ax ky ay kz az).elim

end AsIfReal.Math64
