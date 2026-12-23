import AsIf.Math64.Wide
import AsIf.Math64.Source.Rsqrt

/-!
The integers in `as_if_rsqrt_cr`. For `x = m * 2^(2h) / 2^1126` the word of the result holds an
integer `y` with `(2y-1)^2 * m < 2^160 < (2y+1)^2 * m`. Nothing is assumed about the guess, so
nothing is said about binary64 arithmetic here.
-/

namespace AsIf.Math64
open Grid

namespace Rsqrt

/-- `y - 1/2` is below `2^79 / sqrt m`. -/
def Above (m y : Nat) : Prop := (2*y-1)^2 * m < 2^160

theorem above_iff {m y : W64} (y0 : 0 < y.toNat) (y1 : y.toNat ≤ 2^54) :
    (asif_m64_rsqrt_above m y != 0) = true ↔ Above m.toNat y.toNat := by
  unfold asif_m64_rsqrt_above
  dsimp only
  have t : (2#64 * y - 1#64).toNat = 2 * y.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul]
    change (2^64 - 1 + 2 * y.toNat % 2^64) % 2^64 = _
    omega
  have high : ∀ v : W128, v >>> 96 = 0#128 ↔ v.toNat < 2^96 := by
    intro v
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (0#128).toNat = 0 from rfl]
    omega
  rw [bit_ne, beq_iff_eq, high, mul_high_lt, mul_wide, t, ← Nat.pow_two]
  exact Iff.rfl

/-- What a correct `y` satisfies. -/
def Right (m y : Nat) : Prop := 0 < y ∧ y < 2^54 ∧ Above m y ∧ ¬ Above m (y+1)

theorem first {m : Nat} (hm : m < 2^54) : Above m 1 := by
  unfold Above
  rw [show (2*1-1)^2 = 1 from rfl]
  omega

theorem last {m : Nat} (hm : 2^52 ≤ m) : ¬ Above m (2^54) := by
  unfold Above
  rw [show (2*2^54-1)^2 = 1298074214633706835075030044377089 from rfl]
  omega

theorem search_right {m : W64} (m1 : 2^52 ≤ m.toNat) (m2 : m.toNat < 2^54) :
    Right m.toNat (asif_m64_rsqrt_search m).toNat := by
  generalize h : asif_m64_rsqrt_search m = y
  unfold asif_m64_rsqrt_search at h
  dsimp only at h
  generalize e : loop _ 54 _ = r at h
  subst h
  exact search_eq (p := fun y => asif_m64_rsqrt_above m y != 0) (P := Above m.toNat)
    (fun _ _ _ => rfl) (fun y y0 y1 => above_iff y0 y1) e rfl rfl (first m2) (last m1)

/-- A guess that passes the test. -/
theorem guess_right {m y : W64} (m2 : m.toNat < 2^54)
    (a : BitVec.ult y 0x40000000000000#64 = true) (b : (asif_m64_rsqrt_above m y != 0) = true)
    (c : (asif_m64_rsqrt_above m (y + 1#64) != 0) = false) : Right m.toNat y.toNat := by
  rw [BitVec.ult, decide_eq_true_iff, show (0x40000000000000#64).toNat = 2^54 from rfl] at a
  have next : (y + 1#64).toNat = y.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  have n := mt (above_iff (m := m) (y := y + 1#64) (by omega) (by omega)).mpr (by rw [c]; decide)
  rw [next] at n
  have y0 : 0 < y.toNat := by
    refine Nat.pos_of_ne_zero fun z => n ?_
    rw [z]
    exact first m2
  exact ⟨y0, a, (above_iff y0 (by omega)).mp b, n⟩

/-- A power of two has no odd divisor above 1. -/
theorem odd_dvd {a : Nat} (odd : a % 2 = 1) : ∀ {k : Nat}, a ∣ 2^k → a = 1
  | 0, h => Nat.dvd_one.mp h
  | k+1, h => by
    obtain ⟨c, hc⟩ := h
    have even : c % 2 = 0 := by
      have e : a * c % 2 = 0 := by rw [← hc, Nat.pow_succ]; omega
      rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod] at e
      exact e
    refine odd_dvd odd (k := k) ⟨c/2, ?_⟩
    have two : c = 2 * (c/2) := by omega
    rw [two, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm] at hc
    exact Nat.eq_of_mul_eq_mul_left (by decide) hc

/-- The exact number is never at a midpoint. -/
theorem no_tie {m y : Nat} (y0 : 0 < y) : (2*y+1)^2 * m ≠ 2^160 := by
  intro e
  have d : 2*y+1 ∣ 2^160 := by
    rw [← e, Nat.pow_two, Nat.mul_assoc]
    exact Nat.dvd_mul_right _ _
  have := odd_dvd (by omega) d
  omega

/-- **The word of the result**, for a finite `x > 0`. -/
theorem finite {x : W64} (h0 : 0 < x.toNat) (h : x.toNat < 0x7ff0000000000000) :
    ∃ m k y : Nat, value (2^52) x.toNat * 2^52 = m * 2^(2*k) ∧
      2^52 ≤ m ∧ m < 2^54 ∧ k ≤ 1048 ∧ (2*y-1)^2 * m < 2^160 ∧ 2^160 < (2*y+1)^2 * m ∧
      2^52 ≤ y ∧ y ≤ 2^53 ∧ (as_if_rsqrt_cr x).toNat = (1558 - k) * 2^52 + y := by
  unfold as_if_rsqrt_cr
  dsimp only
  obtain ⟨m1, m2, e1, hv⟩ := normalize_eq h0 h
  generalize asif_m64_normalize x = n at m1 m2 e1 hv
  have hc : BitVec.ule 0x7fefffffffffffff#64 (x - 1#64) = false := by
    rw [← Bool.not_eq_true, special_iff]
    omega
  rw [hc, show ∀ a b : W64, cond false a b = b from fun _ _ => rfl]
  have hq : (udiv n.e 2#64).toNat = n.e.toNat / 2 := BitVec.toNat_udiv
  have hr : (urem n.e 2#64).toNat = n.e.toNat % 2 := BitVec.toNat_umod
  have r2 := Nat.mod_lt n.e.toNat (show 0 < 2 by decide)
  have p2 : 2^(n.e.toNat % 2) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 := Nat.two_pow_pos (n.e.toNat % 2)
  have M1 : 2^52 ≤ n.m.toNat * 2^(n.e.toNat % 2) := Nat.le_trans m1 (Nat.le_mul_of_pos_right _ p1)
  have M2 : n.m.toNat * 2^(n.e.toNat % 2) < 2^54 := by
    have := Nat.mul_le_mul_left n.m.toNat p2
    omega
  have hm : (n.m <<< (urem n.e 2#64).toNat).toNat = n.m.toNat * 2^(n.e.toNat % 2) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr, Nat.mod_eq_of_lt (by omega)]
  have split : n.m.toNat * 2^n.e.toNat = n.m.toNat * 2^(n.e.toNat % 2) * 2^(2*(n.e.toNat/2)) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mod_add_div]
  rw [split] at hv
  generalize asif_m64_rsqrt_guess n.m (urem n.e 2#64) = guess
  generalize n.m <<< (urem n.e 2#64).toNat = m at hm
  rw [← hm] at M1 M2 hv
  have ch := choice_eq (BitVec.ult guess 0x40000000000000#64) (asif_m64_rsqrt_above m guess != 0)
    (asif_m64_rsqrt_above m (guess + 1#64) != 0) (asif_m64_rsqrt_search m) guess
  generalize cond _ (asif_m64_rsqrt_search m) guess = y at ch ⊢
  have right : Right m.toNat y.toNat := by
    rcases ch with e | ⟨e, a, b, c⟩
    · rw [e]; exact search_right M1 M2
    · rw [e]; exact guess_right M2 a b c
  obtain ⟨y0, y1, below, above⟩ := right
  unfold Above at below above
  rw [show 2*(y.toNat+1)-1 = 2*y.toNat+1 by omega] at above
  have above : 2^160 < (2*y.toNat+1)^2 * m.toNat := by
    have := no_tie (m := m.toNat) y0
    omega
  have lo : 2^52 ≤ y.toNat := by
    apply Nat.le_of_not_lt
    intro c
    have a := Nat.pow_le_pow_left (show 2*y.toNat+1 ≤ 2^53 by omega) 2
    have b := Nat.mul_le_mul a (Nat.le_of_lt M2)
    rw [show (2^53)^2 * 2^54 = 2^160 from rfl] at b
    omega
  have hi : y.toNat ≤ 2^53 := by
    apply Nat.le_of_not_lt
    intro c
    have a := Nat.pow_le_pow_left (show 2^54 ≤ 2*y.toNat-1 by omega) 2
    have b := Nat.mul_le_mul a M1
    rw [show (2^54)^2 * 2^52 = 2^160 from rfl] at b
    omega
  refine ⟨m.toNat, n.e.toNat/2, y.toNat, hv, M1, M2, by omega, below, above, lo, hi, ?_⟩
  have f : (0x616#64 - udiv n.e 2#64).toNat = 1558 - n.e.toNat/2 := by
    rw [BitVec.toNat_sub, hq, show (0x616#64).toNat = 1558 from rfl]
    omega
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, f]
  omega

/-- Zeros, infinities, NaNs and negative numbers. -/
theorem special {x : W64} (h : x.toNat = 0 ∨ 0x7ff0000000000000 ≤ x.toNat) :
    as_if_rsqrt_cr x = ddiv 0x3ff0000000000000#64 (dsqrt x) := by
  unfold as_if_rsqrt_cr
  dsimp only
  rw [(special_iff _).mpr h]
  rfl

/-- The square root of a NaN or of a negative number is the NaN of the model. -/
theorem sqrt_nan {x : W64} (h : 0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat) :
    dsqrt x = 0x7ff8000000000000#64 := by
  have lt := x.isLt
  have s : Float64.F.sign = 2^63 := rfl
  have i : Float64.F.inf = 0x7ff0000000000000 := rfl
  unfold dsqrt Float64.sqrt IEEE754.fsqrt
  dsimp only
  rw [s, i]
  by_cases a : 0x7ff0000000000000 < x.toNat % 2^63
  · rw [ite_eq_left a]
  · rw [ite_eq_right a, ite_eq_right (by omega), decide_eq_true (by omega : 2^63 ≤ x.toNat),
      ite_eq_left rfl]

end Rsqrt

/-- **The inputs without a finite nonzero result.** `+0` gives `+inf`, `-0` gives `-inf` and `+inf`
gives `+0`. Negative numbers, `-inf` and NaNs give a NaN. -/
theorem as_if_rsqrt_cr_special :
    as_if_rsqrt_cr 0#64 = 0x7ff0000000000000#64 ∧
    as_if_rsqrt_cr 0x8000000000000000#64 = 0xfff0000000000000#64 ∧
    as_if_rsqrt_cr 0x7ff0000000000000#64 = 0#64 ∧
    ∀ x : W64, 0x7ff0000000000000 < x.toNat % 2^63 ∨ 2^63 < x.toNat →
      as_if_rsqrt_cr x = 0x7ff8000000000000#64 := by
  refine ⟨?_, ?_, ?_, fun x h => ?_⟩
  · rw [Rsqrt.special (.inl rfl)]; decide +kernel
  · rw [Rsqrt.special (.inr (by decide))]; decide +kernel
  · rw [Rsqrt.special (.inr (by decide))]; decide +kernel
  · rw [Rsqrt.special (.inr (by omega)), Rsqrt.sqrt_nan h]; decide +kernel

end AsIf.Math64
