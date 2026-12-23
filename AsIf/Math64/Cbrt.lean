import AsIf.Math64.Wide
import AsIf.Math64.Source.Cbrt

/-!
The integers in `as_if_cbrt_cr`. For `|x| = m * 2^(3q) / 2^1126` the word of the result holds an
integer `y` with `(2y-1)^3 < 8 * (m * 2^104) < (2y+1)^3`. Nothing is assumed about the guess, so
nothing is said about binary64 arithmetic here.
-/

namespace AsIf.Math64
open Grid

namespace Cbrt

/-- `y - 1/2` is below the cube root of `m * 2^104`. -/
def Above (m y : Nat) : Prop := (2*y-1)^3 < m * 2^107

theorem cube_word (t : W64) (c : Nat) :
    (asif_m64_mul_high (BitVec.setWidth 128 t * BitVec.setWidth 128 t) t).toNat < c ↔
      t.toNat^3 < c * 2^64 := by
  rw [mul_high_lt, mul_wide, show t.toNat^3 = t.toNat*t.toNat*t.toNat by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]]

theorem above_iff {m y : W64} (hm : m.toNat < 2^55) (y0 : 0 < y.toNat) (y1 : y.toNat ≤ 2^54) :
    (asif_m64_cbrt_above m y != 0) = true ↔ Above m.toNat y.toNat := by
  unfold asif_m64_cbrt_above
  dsimp only
  have t : (2#64 * y - 1#64).toNat = 2 * y.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul]
    change (2^64 - 1 + 2 * y.toNat % 2^64) % 2^64 = _
    omega
  have r : (BitVec.setWidth 128 m <<< 43).toNat = m.toNat * 2^43 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_widen]
    omega
  rw [bit_ne, BitVec.ult, decide_eq_true_iff, cube_word, t, r, Nat.mul_assoc]
  rfl

/-- What a correct `y` satisfies. -/
def Right (m y : Nat) : Prop := 0 < y ∧ y < 2^54 ∧ Above m y ∧ ¬ Above m (y+1)

theorem first {m : Nat} (m0 : 0 < m) : Above m 1 := by
  unfold Above
  rw [show (2*1-1)^3 = 1 from rfl]
  omega

theorem search_right {m : W64} (m0 : 0 < m.toNat) (hm : m.toNat < 2^55) :
    Right m.toNat (asif_m64_cbrt_search m).toNat := by
  generalize h : asif_m64_cbrt_search m = y
  unfold asif_m64_cbrt_search at h
  dsimp only at h
  generalize e : loop _ 54 _ = r at h
  subst h
  refine search_eq (p := fun y => asif_m64_cbrt_above m y != 0) (P := Above m.toNat)
    (fun _ _ _ => rfl) (fun y y0 y1 => above_iff hm y0 y1) e rfl rfl (first m0) ?_
  unfold Above
  omega

/-- A guess that passes the test. -/
theorem guess_right {m y : W64} (m0 : 0 < m.toNat) (hm : m.toNat < 2^55)
    (a : BitVec.ult y 0x40000000000000#64 = true) (b : (asif_m64_cbrt_above m y != 0) = true)
    (c : (asif_m64_cbrt_above m (y + 1#64) != 0) = false) : Right m.toNat y.toNat := by
  rw [BitVec.ult, decide_eq_true_iff, show (0x40000000000000#64).toNat = 2^54 from rfl] at a
  have next : (y + 1#64).toNat = y.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  have n := mt (above_iff (y := y + 1#64) hm (by omega) (by omega)).mpr (by rw [c]; decide)
  rw [next] at n
  have y0 : 0 < y.toNat := by
    refine Nat.pos_of_ne_zero fun z => n ?_
    rw [z]
    exact first m0
  exact ⟨y0, a, (above_iff hm y0 (by omega)).mp b, n⟩

theorem odd_cube (k : Nat) : (2*k+1)^3 % 2 = 1 := by
  rw [Nat.pow_mod, show (2*k+1) % 2 = 1 by omega]

/-- **The word of the result**, for a finite `x` that is not zero. -/
theorem finite {x : W64} (h0 : 0 < x.toNat % 2^63) (h : x.toNat % 2^63 < 0x7ff0000000000000) :
    ∃ m q y : Nat, value (2^52) (x.toNat % 2^63) * 2^52 = m * 2^(3*q) ∧
      2^52 ≤ m ∧ m < 2^55 ∧ q ≤ 699 ∧ (2*y-1)^3 < m * 2^107 ∧ m * 2^107 < (2*y+1)^3 ∧
      2^52 ≤ y ∧ y ≤ 2^53 ∧
      (as_if_cbrt_cr x).toNat = x.toNat / 2^63 * 2^63 + ((q + 664) * 2^52 + y) := by
  have hu := mag_eq x
  unfold as_if_cbrt_cr
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u at hu
  rw [← hu] at h0 h
  obtain ⟨m1, m2, e1, hv⟩ := normalize_eq h0 h
  rw [hu] at hv
  generalize asif_m64_normalize u = n at m1 m2 e1 hv
  have hc : BitVec.ule 0x7fefffffffffffff#64 (u - 1#64) = false := by
    rw [← Bool.not_eq_true, special_iff]
    omega
  rw [hc, show ∀ a b : W64, cond false a b = b from fun _ _ => rfl]
  have hq : (udiv n.e 3#64).toNat = n.e.toNat / 3 := BitVec.toNat_udiv
  have hr : (urem n.e 3#64).toNat = n.e.toNat % 3 := BitVec.toNat_umod
  have r3 := Nat.mod_lt n.e.toNat (show 0 < 3 by decide)
  have p4 : 2^(n.e.toNat % 3) ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 := Nat.two_pow_pos (n.e.toNat % 3)
  have hm : (n.m <<< (urem n.e 3#64).toNat).toNat = n.m.toNat * 2^(n.e.toNat % 3) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hr, Nat.mod_eq_of_lt]
    calc _ ≤ n.m.toNat * 2^2 := Nat.mul_le_mul_left _ p4
      _ < 2^64 := by omega
  have M1 : 2^52 ≤ n.m.toNat * 2^(n.e.toNat % 3) := Nat.le_trans m1 (Nat.le_mul_of_pos_right _ p1)
  have M2 : n.m.toNat * 2^(n.e.toNat % 3) < 2^55 := by
    have := Nat.mul_le_mul_left n.m.toNat p4
    omega
  have split : n.m.toNat * 2^n.e.toNat = n.m.toNat * 2^(n.e.toNat % 3) * 2^(3*(n.e.toNat/3)) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mod_add_div]
  rw [split] at hv
  generalize asif_m64_cbrt_guess n.m (urem n.e 3#64) = guess
  generalize n.m <<< (urem n.e 3#64).toNat = m at hm
  rw [← hm] at M1 M2 hv
  have ch := choice_eq (BitVec.ult guess 0x40000000000000#64) (asif_m64_cbrt_above m guess != 0)
    (asif_m64_cbrt_above m (guess + 1#64) != 0) (asif_m64_cbrt_search m) guess
  generalize cond _ (asif_m64_cbrt_search m) guess = y at ch ⊢
  have right : Right m.toNat y.toNat := by
    rcases ch with e | ⟨e, a, b, c⟩
    · rw [e]; exact search_right (by omega) M2
    · rw [e]; exact guess_right (by omega) M2 a b c
  obtain ⟨y0, y1, below, above⟩ := right
  unfold Above at below above
  rw [show 2*(y.toNat+1)-1 = 2*y.toNat+1 by omega] at above
  have odd := odd_cube y.toNat
  have above : m.toNat * 2^107 < (2*y.toNat+1)^3 := by omega
  have lo : 2^52 ≤ y.toNat := by
    apply Nat.le_of_not_lt
    intro c
    have := Nat.pow_le_pow_left (show 2*y.toNat+1 ≤ 2^53 by omega) 3
    rw [show (2^53)^3 = 2^159 from rfl] at this
    omega
  have hi : y.toNat ≤ 2^53 := by
    apply Nat.le_of_not_lt
    intro c
    have := Nat.pow_le_pow_left (show 2^54 ≤ 2*y.toNat-1 by omega) 3
    rw [show (2^54)^3 = 2^162 from rfl] at this
    omega
  refine ⟨m.toNat, n.e.toNat/3, y.toNat, hv, M1, M2, by omega, below, above, lo, hi, ?_⟩
  have xl := x.isLt
  have f : ((udiv n.e 3#64 + 664#64) <<< 52).toNat = (n.e.toNat/3 + 664) * 2^52 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, hq]
    change (n.e.toNat/3 + 664) % 2^64 * 2^52 % 2^64 = _
    omega
  rw [BitVec.toNat_add, BitVec.toNat_add, sign_eq, f]
  omega

/-- Zeros, infinities and NaNs. -/
theorem special {x : W64} (h : x.toNat % 2^63 = 0 ∨ 0x7ff0000000000000 ≤ x.toNat % 2^63) :
    as_if_cbrt_cr x = dadd x x := by
  unfold as_if_cbrt_cr
  dsimp only
  rw [(special_iff _).mpr (by rw [mag_eq]; exact h)]
  rfl

end Cbrt

/-- Every NaN gives the NaN of the model. -/
theorem dadd_nan {x : W64} (h : 0x7ff0000000000000 < x.toNat % 2^63) :
    dadd x x = 0x7ff8000000000000#64 := by
  unfold dadd Float64.add
  rw [show Fused.read Float64.F x.toNat = .nan from ite_eq_left h]
  rfl

/-- **Zeros and infinities are returned unchanged, and a NaN gives a NaN.** -/
theorem as_if_cbrt_cr_special :
    as_if_cbrt_cr 0#64 = 0#64 ∧
    as_if_cbrt_cr 0x8000000000000000#64 = 0x8000000000000000#64 ∧
    as_if_cbrt_cr 0x7ff0000000000000#64 = 0x7ff0000000000000#64 ∧
    as_if_cbrt_cr 0xfff0000000000000#64 = 0xfff0000000000000#64 ∧
    ∀ x : W64, 0x7ff0000000000000 < x.toNat % 2^63 → as_if_cbrt_cr x = 0x7ff8000000000000#64 := by
  refine ⟨?_, ?_, ?_, ?_, fun x h => ?_⟩
  · rw [Cbrt.special (.inl rfl)]; decide +kernel
  · rw [Cbrt.special (.inl rfl)]; decide +kernel
  · rw [Cbrt.special (.inr (by decide))]; decide +kernel
  · rw [Cbrt.special (.inr (by decide))]; decide +kernel
  · rw [Cbrt.special (.inr (Nat.le_of_lt h)), dadd_nan h]

end AsIf.Math64
