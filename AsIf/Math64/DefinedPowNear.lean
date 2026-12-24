import AsIf.Math64.PowNear
import AsIf.Math64.DefinedPowfNear
import AsIf.Math64.Defined.PowNear

/-!
C defines every operation of `kernels/math64/pow_near.h` for a positive `x` and `0 < |y| < 2^64`.
The number `c` whose neighborhood the header decides may be any word.
-/

namespace AsIf.Math64.Defined
open PowfNear (ctzll_spec lead_spec)
open PowNear (split64_spec mant_range split64_nonzero)

/-- The parts of a number, for every word. -/
theorem split64_facts (u : W64) : asif_m64_split64_defined u = true ∧
    (asif_m64_split64 u).m.toNat < 2^53 ∧
    (asif_m64_split64 u).e.toInt = (u.toNat / 2^52 - 1 : Nat) - (1074:Int) := by
  obtain ⟨m, e⟩ := split64_spec u
  refine ⟨?_, by rw [m]; exact (mant_range _).1, e⟩
  have lt := u.isLt
  have s : (BitVec.setWidth 32 (u >>> 52)).toNat = u.toNat / 2^52 := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have i := toInt_small (a := BitVec.setWidth 32 (u >>> 52)) (by omega)
  have c1075 : (1075#32).toInt = 1075 := rfl
  unfold asif_m64_split64_defined
  dsimp only
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => sub_iff.mpr (by omega)⟩

theorem pow_tie_defined {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (y0 : y.m ≠ 0#64)
    (y1 : y.m.toNat < 2^53) (x2 : -2^12 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 2^12)
    (y2 : -2^12 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 2^12) (z2 : -2^12 ≤ z.e.toInt)
    (z3 : z.e.toInt ≤ 2^12) : asif_m64_pow_tie_defined x minus y z = true := by
  obtain ⟨tx, -, -⟩ := ctzll_spec x0
  obtain ⟨ty, -, -⟩ := ctzll_spec y0
  have ix := toInt_small (a := ctzll x.m) (by omega)
  have iy := toInt_small (a := ctzll y.m) (by omega)
  have ax := toInt_add (a := x.e) (b := ctzll x.m) (by omega)
  have ay := toInt_add (a := y.e) (b := ctzll y.m) (by omega)
  have o1 := add_iff (a := x.e) (b := ctzll x.m) |>.mpr (by omega)
  have o2 := add_iff (a := y.e) (b := ctzll y.m) |>.mpr (by omega)
  have ho : (y.m >>> (ctzll y.m).toNat).toNat < 2^53 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) y1
  unfold asif_m64_pow_tie_defined
  simp only [bne_iff_ne.mpr x0, bne_iff_ne.mpr y0, blt tx, blt ty, o1, o2, Bool.true_and]
  have b1 : -2^20 ≤ (x.e + ctzll x.m).toInt := by omega
  have b2 : (x.e + ctzll x.m).toInt ≤ 2^20 := by omega
  clear ax ay ix iy o1 o2
  generalize x.e + ctzll x.m = b at *
  generalize y.e + ctzll y.m = k at *
  generalize x.m >>> (ctzll x.m).toNat = a at *
  generalize y.m >>> (ctzll y.m).toNat = o at *
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun range => ?_⟩
  have c10 : (10#32).toInt = 10 := rfl
  have c11 : (-10#32).toInt = -10 := by decide
  rw [Bool.or_eq_false_iff] at range
  have k2 : ¬ (10#32).toInt < k.toInt := by rw [← BitVec.slt_iff_toInt_lt, range.1]; decide
  have k1 : ¬ k.toInt < (-10#32).toInt := by rw [← BitVec.slt_iff_toInt_lt, range.2]; decide
  obtain ⟨s1, s2, hn, hr⟩ := shifts (k := k) (o := o) (t := 10) (by omega) (by omega)
    (by decide) ho
  simp only [s1, s2, Bool.true_and]
  generalize cond (BitVec.slt 0#32 k) (o <<< k.toNat) o = n at *
  generalize cond (BitVec.slt 0#32 k) 0#32 (-k) = r at *
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun few => ?_⟩
  have n2 : n.toNat ≤ 1075 := by
    have : ¬ (1075#64).toNat < n.toNat := by rw [← BitVec.ult_iff_toNat_lt, few]; decide
    exact Nat.not_lt.mp this
  have p10 : 2^r.toNat ≤ 2^10 := Nat.pow_le_pow_right (by decide) hr
  have hp : (1#64 <<< r.toNat).toNat ≤ 2^10 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl]
    omega
  have one : Nat.blt (1 <<< r.toNat) (2^63) = true := blt (by rw [Nat.shiftLeft_eq]; omega)
  obtain ⟨m1, m2⟩ := mul_defined_64 (n := n) b1 b2 (by omega)
  obtain ⟨m3, -⟩ := mul_defined_64 (b := z.e) (n := 1#64 <<< r.toNat) (by omega) (by omega)
    (by omega)
  simp only [m1, m2, m3, one, blt (show r.toNat < 64 by omega), Bool.true_and, Bool.cond_self]
  simp only [cond_iff, implies_true, true_and]
  intro _ _ _
  have start : (set (limbs 32) 0#32 1#64).length = 32 := by simp
  have power (c : W64) (n : Nat) : loopD (fun _ u => (asif_m64_mul_limb u 32 c).2)
      (fun _ u => asif_m64_mul_limb_defined u 32 c) n (set (limbs 32) 0#32 1#64) = true := by
    refine loopD_true (fun u : List W64 => u.length = 32) start
      fun k hk u h => ⟨mul_limb_defined c (by omega), by simpa using h⟩
  simp only [power, limbs_length, Bool.and_eq_true, Nat.blt_eq, true_and]
  refine ⟨by decide, by decide, ?_⟩
  refine loopD_true (fun _ => True) trivial fun k hk _ _ => ⟨?_, trivial⟩
  simp
  omega

/-- **`asif_m64_pow_near` executes no undefined operation**, for all `c`. A larger `y` would
shift by more than 63 bits. -/
theorem pow_near_defined (fuel : Nat) (c : W64) {ux uy : W64} (x0 : 0 < ux.toNat)
    (y0 : uy.toNat % 2^63 ≠ 0) (y1 : uy.toNat % 2^63 < 0x43f0000000000000) :
    asif_m64_pow_near_defined fuel c ux uy = true := by
  unfold asif_m64_pow_near_defined
  dsimp only
  have ay : (uy &&& 0x7fffffffffffffff#64).toNat = uy.toNat % 2^63 := and_low uy (k := 63) rfl
  have lx := ux.isLt
  have lc := c.isLt
  obtain ⟨dx, mx, ex⟩ := split64_facts ux
  obtain ⟨dy, my, ey⟩ := split64_facts (uy &&& 0x7fffffffffffffff#64)
  obtain ⟨dc, mc, ec⟩ := split64_facts c
  have x0 := split64_nonzero (u := ux) (by rintro rfl; exact absurd x0 (by decide))
  have y0 := split64_nonzero (u := uy &&& 0x7fffffffffffffff#64)
    (fun h => y0 (by rw [← ay, h]; rfl))
  rw [ay] at ey
  generalize asif_m64_split64 ux = x at *
  generalize asif_m64_split64 (uy &&& 0x7fffffffffffffff#64) = y at *
  generalize asif_m64_split64 c = p at *
  have one : (1#32).toInt = 1 := rfl
  have o := sub_iff (a := p.e) (b := 1#32) |>.mpr (by omega)
  have e := toInt_sub (a := p.e) (b := 1#32) (by omega)
  have m : (2#64 * p.m + 1#64).toNat = 2 * p.m.toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, show (2#64).toNat = 2 from rfl,
      show (1#64).toNat = 1 from rfl]
    omega
  have z0 : 2#64 * p.m + 1#64 ≠ 0#64 := by
    intro h
    rw [h] at m
    have : (0#64).toNat = 0 := rfl
    omega
  simp only [dx, dy, dc, o, Bool.true_and]
  generalize hz : Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32) = z
  have zm : z.m = 2#64 * p.m + 1#64 := by rw [← hz]
  have ze : z.e = p.e - 1#32 := by rw [← hz]
  rw [← zm] at m z0
  rw [← ze] at e
  have tie := pow_tie_defined (x := x) (y := y) (z := z)
    (minus := BitVec.setWidth 32 (uy >>> 63)) x0 y0 my (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have lx := lead_defined (v := x) x0 (by omega) (by omega) (by omega)
  have lz := lead_defined (v := z) z0 (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, bx, tx, -⟩ := lead_spec (v := x) x0 (by omega) (by omega) (by omega)
  obtain ⟨-, -, -, bz, tz, -⟩ := lead_spec (v := z) z0 (by omega) (by omega) (by omega)
  have shift : cond (BitVec.slt 0#32 y.e) (Nat.blt y.e.toNat 64) true = true := by
    rw [cond_iff]
    refine ⟨fun h => ?_, fun _ => rfl⟩
    have h := BitVec.slt_iff_toInt_lt.mp h
    have c0 : (0#32).toInt = 0 := rfl
    have := toNat_of_toInt (a := y.e) (by omega)
    exact blt (by omega)
  have minus : cond (BitVec.slt 0#32 y.e) true (!(BitVec.negOverflow y.e)) = true := by
    rw [cond_iff]
    exact ⟨fun _ => rfl, fun _ => neg_iff.mpr (by omega)⟩
  simp only [tie, lx, lz, shift, minus, Bool.true_and]
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => ln_side_defined fuel _ _ _ _ _ (.inr ⟨bx, tx⟩) ⟨bz, tz⟩⟩

end AsIf.Math64.Defined
