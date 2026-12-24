import AsIf.Math64.Fma
import AsIfReal.Math64.Fmaf
import AsIfReal.Math64.Fmod

/-!
`fma` of `kernels/math64/fma.h` for all 2¹⁹² triples of words: `x*y + z` is rounded once, to nearest
even.
-/

namespace AsIfReal.Math64.Fma
open AsIf AsIf.Grid AsIf.Math64 Fmod
open AsIf.Fused (negative Exact)

set_option exponentiation.threshold 2200

/-- An infinity with a sign. -/
def infinite64 (s : Bool) : W64 := bif s then 0xfff0000000000000#64 else 0x7ff0000000000000#64

/-- A zero with a sign. -/
def zero64 (s : Bool) : W64 := bif s then 0x8000000000000000#64 else 0#64

theorem negative_val (w : W64) : negative (Float64.val w) w.msb = w.msb := by
  rw [msb_sign]
  exact Parts.negative_word w

/-- The exact sum as a real number. -/
theorem sum_real (x y z : W64) {q d : ℕ} (hq : q = 1074) (hd : d = 2^q) :
    real64 x * real64 y + real64 z = (AsIf.Math64.Fma.total x y z : ℝ)/(d*2^q) := by
  have e : AsIf.Math64.Fma.total x y z =
      Float64.val x * Float64.val y + Float64.val z * (d : ℤ) := by rw [hd, hq]; rfl
  have r (w : W64) : real64 w = (Float64.val w : ℝ)/2^q := by rw [hq]; rfl
  have c : (d : ℝ) = 2^q := by rw [hd]; push_cast; rfl
  rw [r, r, r, e, c, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, c]
  exact over_scale (two_pow_pos q) _ _ _

/-- The result for finite operands: the code of the rounded sum, with its sign. -/
theorem rounded_code {x y z : W64} (hx : Float64.finite x) (hy : Float64.finite y)
    (hz : Float64.finite z) {d : ℕ} (hd : d = 2^1074) :
    as_if_fma_cr x y z = BitVec.ofNat 64 (Format.binary64.pack
      (negative (AsIf.Math64.Fma.total x y z)
        (negative (Float64.val x * Float64.val y) (x.msb ^^ y.msb) && z.msb))
      (round .binary64 d (AsIf.Math64.Fma.total x y z).natAbs)) := by
  rw [AsIf.Math64.Fma.eq_fused, AsIf.Math64.Fma.fused_finite hx hy hz, hd, msb_sign, msb_sign,
    msb_sign]

/-! Infinities and NaNs -/

/-- The kinds of binary64 words. The last fact lets the proof below close the case by `simp`. -/
theorem kinds64 (w : W64) :
    (0x7ff0000000000000 < w.toNat % 2^63 ∧ Fused.read .binary64 w.toNat = .nan ∧ True ∧ True) ∨
    (w.toNat % 2^63 = 0x7ff0000000000000 ∧ Fused.read .binary64 w.toNat = .infinity w.msb ∧
      w = infinite64 w.msb ∧ True) ∨
    (¬ 0x7ff0000000000000 < w.toNat % 2^63 ∧
      Fused.read .binary64 w.toNat = .finite (Float64.val w) w.msb ∧
      ¬ w.toNat % 2^63 = 0x7ff0000000000000 ∧ (w.toNat % 2^63 = 0 ↔ Float64.val w = 0)) := by
  rw [msb_sign]
  rcases kinds .binary64 (b := w.toNat) w.isLt with ⟨h, e⟩ | ⟨h, e, c⟩ | ⟨h, e, c⟩
  · exact .inl ⟨h, e, trivial, trivial⟩
  · refine .inr (.inl ⟨h, e, ?_, trivial⟩)
    apply BitVec.eq_of_toNat_eq
    rw [← c]
    generalize decide (Format.binary64.sign ≤ w.toNat) = s
    cases s <;> rfl
  · exact .inr (.inr ⟨Nat.not_lt.mpr (Nat.le_of_lt h), e, Nat.ne_of_lt h, c⟩)

theorem finite64 {w : W64} (a : ¬ 0x7ff0000000000000 < w.toNat % 2^63)
    (b : ¬ w.toNat % 2^63 = 0x7ff0000000000000) : Float64.finite w :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_lt a) b

/-- The exact fused operation and its encoding. -/
theorem fused_words64 (x y z : W64) : Float64.fused x y z =
    BitVec.ofNat 64 (Fused.write .binary64 .nearest 0x7ff8000000000000
      (((Fused.read .binary64 x.toNat).mul (Fused.read .binary64 y.toNat)).add .nearest
        ((Fused.read .binary64 z.toNat).scale 1074))) := rfl

theorem write_nan64 : BitVec.ofNat 64 (Fused.write .binary64 .nearest 0x7ff8000000000000 .nan) =
    0x7ff8000000000000#64 := rfl

theorem write_infinity64 (s : Bool) :
    BitVec.ofNat 64 (Fused.write .binary64 .nearest 0x7ff8000000000000 (.infinity s)) =
      infinite64 s := by
  cases s <;> rfl

end AsIfReal.Math64.Fma

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 Fmod Fma
open AsIf.Fused (negative Exact)

set_option exponentiation.threshold 2200

/-- **Every triple of words** gives the exact fused operation of the project, which the proofs about
the instructions of x86, AArch64 and RISC-V use. -/
theorem fma_eq_fused (x y z : W64) : as_if_fma_cr x y z = Float64.fused x y z :=
  AsIf.Math64.Fma.eq_fused x y z

/-- **`fma` is correctly rounded** for all finite `x`, `y`, `z` with `x*y + z ≠ 0`, also when the
result underflows or overflows. -/
theorem fma_correct {x y z : W64} (hx : Float64.finite x) (hy : Float64.finite y)
    (hz : Float64.finite z) (nz : real64 x * real64 y + real64 z ≠ 0) :
    Rounds64 (real64 x * real64 y + real64 z) (as_if_fma_cr x y z) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 1074 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2^q := ⟨_, rfl⟩
  have pos : 0 < d := by rw [hd]; positivity
  rw [rounded_code hx hy hz (hd.trans (by rw [hq]))]
  rw [sum_real x y z hq hd] at nz ⊢
  have n : AsIf.Math64.Fma.total x y z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_div] at nz
    exact nz rfl
  have near := rounds_pack .binary64 pos n
    (negative (Float64.val x * Float64.val y) (x.msb ^^ y.msb) && z.msb)
  rw [show Format.binary64.q = q from hq.symm] at near
  unfold Rounds64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2^64 from pack_lt .binary64 pos _ _)]
  exact near

/-- **An exact zero is `+0`**, except that it is `-0` when the product and `z` both have a minus
sign. Then the product and `z` are zeros themselves. -/
theorem fma_zero {x y z : W64} (hx : Float64.finite x) (hy : Float64.finite y)
    (hz : Float64.finite z) (h : real64 x * real64 y + real64 z = 0) :
    as_if_fma_cr x y z = zero64 ((x.msb ^^ y.msb) && z.msb) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 1074 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 2^q := ⟨_, rfl⟩
  have pos : 0 < d := by rw [hd]; positivity
  have t : AsIf.Math64.Fma.total x y z = 0 := by
    rw [sum_real x y z hq hd] at h
    exact numerator_zero (mul_pos (Nat.cast_pos.mpr pos) (two_pow_pos q)) h
  have e : AsIf.Math64.Fma.total x y z =
      Float64.val x * Float64.val y + Float64.val z * (d : ℤ) := by rw [hd, hq]; rfl
  have s := zero_signs (p := x.msb) (q := y.msb) (r := z.msb) (negative_val x) (negative_val y)
    (negative_val z) (e.symm.trans t)
  rw [rounded_code hx hy hz (hd.trans (by rw [hq])), t, s, Int.natAbs_zero, round_nothing _ pos]
  cases (x.msb ^^ y.msb) && z.msb <;> rfl

/-- **Infinities and NaNs.** A NaN operand gives a NaN. Then `∞*0` is a NaN, and so is an infinite
product minus an infinity. Every other infinite product keeps its sign, and a finite product leaves
the infinite `z`. The NaN is `0x7ff8000000000000`. -/
theorem fma_special {x y z : W64} (h : ¬ (Float64.finite x ∧ Float64.finite y ∧ Float64.finite z)) :
    as_if_fma_cr x y z =
      if 0x7ff0000000000000 < x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63 ∨
          0x7ff0000000000000 < z.toNat % 2^63 then 0x7ff8000000000000#64
      else if x.toNat % 2^63 = 0x7ff0000000000000 ∨ y.toNat % 2^63 = 0x7ff0000000000000 then
        if x.toNat % 2^63 = 0 ∨ y.toNat % 2^63 = 0 ∨
            (z.toNat % 2^63 = 0x7ff0000000000000 ∧ z.msb ≠ (x.msb ^^ y.msb)) then
          0x7ff8000000000000#64
        else infinite64 (x.msb ^^ y.msb)
      else infinite64 z.msb := by
  rw [fma_eq_fused, fused_words64]
  have sx := negative_val x
  have sy := negative_val y
  have fin (kx : ¬ 0x7ff0000000000000 < x.toNat % 2^63) (ax : ¬ x.toNat % 2^63 = 0x7ff0000000000000)
      (ky : ¬ 0x7ff0000000000000 < y.toNat % 2^63) (ay : ¬ y.toNat % 2^63 = 0x7ff0000000000000)
      (kz : ¬ 0x7ff0000000000000 < z.toNat % 2^63) (az : ¬ z.toNat % 2^63 = 0x7ff0000000000000) :
      False := h ⟨finite64 kx ax, finite64 ky ay, finite64 kz az⟩
  have kx := kinds64 x
  have ky := kinds64 y
  have kz := kinds64 z
  generalize x.toNat % 2^63 = a at *
  generalize y.toNat % 2^63 = b at *
  generalize z.toNat % 2^63 = c at *
  generalize Fused.read .binary64 x.toNat = ex at *
  generalize Fused.read .binary64 y.toNat = ey at *
  generalize Fused.read .binary64 z.toNat = ez at *
  generalize x.msb = p at *
  generalize y.msb = q at *
  generalize z.msb = r at *
  generalize Float64.val x = u at *
  generalize Float64.val y = v at *
  generalize Float64.val z = w at *
  clear h
  have mul_nan (e : Exact) : e.mul .nan = .nan := by cases e <;> rfl
  have nan_mul (e : Exact) : Exact.nan.mul e = .nan := by cases e <;> rfl
  have add_nan (e : Exact) : e.add .nearest .nan = .nan := by cases e <;> rfl
  have nan_add (e : Exact) : Exact.nan.add .nearest e = .nan := by cases e <;> rfl
  rcases kx with ⟨kx, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kx, rfl, ax, bx⟩
  · rw [ite_eq_left (.inl kx), nan_mul, nan_add, write_nan64]
  · rcases ky with ⟨ky, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨ky, rfl, ay, cy⟩
    · rw [ite_eq_left (.inr (.inl ky)), mul_nan, nan_add, write_nan64]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale, write_nan64,
          write_infinity64]
      · simp [Exact.mul, Exact.add, Exact.scale, write_infinity64, kz, az]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · by_cases v0 : v = 0
        · simp [Exact.mul, Exact.add, Exact.scale, write_nan64, ky, cy, v0]
        · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale,
            write_nan64, write_infinity64, ky, cy, v0, sy]
      · by_cases v0 : v = 0 <;>
          simp [Exact.mul, Exact.add, Exact.scale, write_nan64, write_infinity64, ky, cy, v0, sy,
            kz, az]
  · rcases ky with ⟨ky, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨ky, rfl, ay, cy⟩
    · rw [ite_eq_left (.inr (.inl ky)), mul_nan, nan_add, write_nan64]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · by_cases u0 : u = 0
        · simp [Exact.mul, Exact.add, Exact.scale, write_nan64, kx, bx, u0]
        · cases p <;> cases q <;> cases r <;> simp [Exact.mul, Exact.add, Exact.scale,
            write_nan64, write_infinity64, kx, bx, u0, sx]
      · by_cases u0 : u = 0 <;>
          simp [Exact.mul, Exact.add, Exact.scale, write_nan64, write_infinity64, kx, bx, u0, sx,
            kz, az, Bool.xor_comm q p]
    · rcases kz with ⟨kz, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨kz, rfl, az, -⟩
      · rw [ite_eq_left (.inr (.inr kz))]; exact congrArg _ (congrArg _ (add_nan _))
      · simp [Exact.mul, Exact.add, Exact.scale, write_infinity64, kx, ky, ax, ay]
      · exact (fin kx ax ky ay kz az).elim

end AsIfReal.Math64
