import AsIf.Machine.Math32.PairRange
import AsIf.MathCore.AlgTools
import AsIf.MathCore.RsqrtTools

/-!
# The distance to the nearest integer

The reflection formulas of the gamma functions compute `|x - floor(x + 1/2)|` for a negative `x`.
From `-1/2` down to `-2^23` both sums are exact. So the distance is a multiple of `2^-24` and at
most `1/2`, and it is zero only for an integer.
-/

namespace AsIf.Machine.Math32.Reflect

open AsIf.MathCore EFT EFT.Lane Grid Alg

def part (x : W) : W := fsub x (floorf (fadd x 0x3f000000#32))

theorem code_le {i j : Nat} (h : i ≤ j) : value F.n i ≤ value F.n j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (increasing F.nt h)

theorem half_val : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 :=
  ⟨by unfold finite; decide +kernel, by decide +kernel⟩

theorem half_code : value F.n 0x3f000000 = 2^148 := by decide +kernel
theorem one_code : value F.n 0x3f800000 = 2^149 := by decide +kernel
theorem low_code : value F.n 0x33800000 = 2^125 := by decide +kernel
theorem big_code : value F.n 0x4b000000 = 2^172 := by decide +kernel
theorem big_space : spacing F.n 0x4b000000 = 2^149 := by decide +kernel
theorem last_code : 2^174 ≤ value F.n (F.inf - 1) := by decide +kernel

/-- `x` with `|x| = X`, a multiple of `2^e` that is far from an overflow. -/
structure Is (x : W) (X e : Nat) : Prop where
  fin : finite x
  eq : val x = -(X : Int)
  code : X = value F.n (x.toNat % 2^31)
  low : 2^148 ≤ X
  high : X < 2^172
  e0 : 125 ≤ e
  e1 : e ≤ 148
  div : (2^e : Nat) ∣ X
  fit : ∀ z : Int, ((2^e : Nat) : Int) ∣ z → z.natAbs ≤ X → Fits F z

theorem is_of {x : W} (h0 : 0xbf000000 ≤ x.toNat) (h1 : x.toNat < 0xcb000000) :
    ∃ X e, Is x X e := by
  have n : F.n = 2^23 := rfl
  have c0 : 0x3f000000 ≤ x.toNat % 2^31 := by omega
  have c1 : x.toNat % 2^31 < 0x4b000000 := by omega
  have low := code_le c0
  have high := increasing F.nt c1
  have top := last_code
  rw [half_code] at low
  rw [big_code] at high
  refine ⟨value F.n (x.toNat % 2^31), x.toNat % 2^31 / 2^23 - 1, ?_, ?_, rfl, low, high, by omega,
    by omega, Nat.dvd_mul_left _ _, fun z d s => ?_⟩
  · show x.toNat % 2^31 < 0x7f800000
    omega
  · rw [val_signed, ite_eq_left (by omega)]
  · exact fits_of_multiple (i := x.toNat % 2^31) d
      (Nat.lt_of_le_of_lt s (magnitude_lt F _)) (by omega)

variable {x : W} {X e : Nat}

theorem cast_pow (k : Nat) : (2:Int)^k = ((2^k : Nat) : Int) := (Int.natCast_pow 2 k).symm

theorem pow_dvd {k : Nat} (h : e ≤ k) : ((2^e : Nat) : Int) ∣ 2^k := by
  rw [cast_pow]
  exact Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 h)

/-- A whole number up to `2^23` as a float. -/
theorem whole {q : Int} (h : q.natAbs ≤ 2^23) (z : Bool) :
    finite (ofInteger q z) ∧ val (ofInteger q z) = q * 2^149 := by
  have top := last_code
  refine (store_result (q * 2^149) z).exact (fits_of_multiple (i := 0x4b000000) ?_ ?_ ?_)
  · rw [big_space, ← cast_pow]
    exact Int.dvd_mul_left _ _
  · rw [big_space]
    show (q * 2^149).natAbs < 2 * 2^23 * 2^149
    omega
  · omega

theorem floor_val {v : W} (f : finite v) (h : (val v / 2^149).natAbs ≤ 2^23) :
    finite (floorf v) ∧ val (floorf v) = val v / 2^149 * 2^149 := by
  unfold floorf integral
  have f : v.toNat % F.sign < F.inf := f
  rw [ite_eq_left f]
  exact whole h _

theorem part_val (h : Is x X e) : finite (part x) ∧
    val (part x) = -(X : Int) - (-(X : Int) + 2^148) / 2^149 * 2^149 := by
  obtain ⟨fx, ex, -, low, high, e0, e1, dv, fit⟩ := h
  have dx : ((2^e : Nat) : Int) ∣ -(X : Int) := Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr dv)
  have dh : ((2^e : Nat) : Int) ∣ 2^148 := pow_dvd e1
  have d1 : ((2^e : Nat) : Int) ∣ 2^149 := pow_dvd (Nat.le_succ_of_le e1)
  obtain ⟨fv, ev⟩ := fadd_exact (a := x) (b := 0x3f000000#32) fx half_val.1
    (by rw [ex, half_val.2]; exact fit _ (Int.dvd_add dx dh) (by omega))
  rw [ex, half_val.2] at ev
  obtain ⟨fw, ew⟩ := floor_val fv (by rw [ev]; omega)
  rw [ev] at ew
  have r := fsub_exact (a := x) fx fw (by
    rw [ex, ew]
    exact fit _ (Int.dvd_sub dx (Int.dvd_mul_of_dvd_right d1)) (by omega))
  rw [ex, ew] at r
  exact r

/-- The distance is in `[2^-24, 1/2]`, if `x` is no integer. -/
theorem distance (h : Span.Is x [(0xbf000000, 0xcaffffff)])
    (n : x.toNat < 0xbf800000 ∨ feq (floorf x) x = false) :
    Span.Is (fabsf (part x)) [(0x33800000, 0x3f000000)] := by
  have b := Range32.is_one.mp h
  obtain ⟨X, e, i⟩ := is_of (x := x) (by omega) (by omega)
  obtain ⟨-, ed⟩ := part_val i
  obtain ⟨fx, ex, code, low, high, e0, e1, dv, -⟩ := i
  have dD : ((2^e : Nat) : Int) ∣ val (part x) := by
    rw [ed]
    exact Int.dvd_sub (Int.dvd_neg.mpr (Int.natCast_dvd_natCast.mpr dv))
      (Int.dvd_mul_of_dvd_right (pow_dvd (Nat.le_succ_of_le e1)))
  have ne : val (part x) ≠ 0 := fun z => by
    rw [ed] at z
    rcases n with n | n
    · have := increasing F.nt (show x.toNat % 2^31 < 0x3f800000 by omega)
      rw [one_code, ← code] at this
      omega
    · obtain ⟨fw, ew⟩ := floor_val fx (by rw [ex]; omega)
      have t := (feq_iff fw fx).mpr (by rw [ew, ex]; omega)
      exact Bool.false_ne_true (n.symm.trans t)
  have big : 2^125 ≤ (val (part x)).natAbs := by
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr dD))
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) e0) this
  have small : (val (part x)).natAbs ≤ 2^148 := by rw [ed]; omega
  have ev : (val (part x)).natAbs = value F.n ((part x).toNat % 2^31) := by
    rw [val_signed]
    split <;> omega
  rw [ev] at big small
  refine Range32.is_one.mpr ?_
  show _ ≤ (part x &&& 0x7fffffff#32).toNat ∧ (part x &&& 0x7fffffff#32).toNat ≤ _
  rw [Range32.abs_toNat]
  constructor
  · refine Nat.le_of_not_lt fun l => ?_
    have := increasing F.nt l
    rw [low_code] at this
    omega
  · refine Nat.le_of_not_lt fun l => ?_
    have := increasing F.nt l
    rw [half_code] at this
    omega

end AsIf.Machine.Math32.Reflect
