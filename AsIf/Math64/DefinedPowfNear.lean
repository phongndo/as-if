import AsIf.Math64.PowfNear
import AsIf.Math64.DefinedRound
import AsIf.Math64.DefinedLnSide
import AsIf.Math64.Defined.PowfNear

/-!
C defines every operation of `kernels/math64/powf_near.h`, if `x` and `y` are not zeros. The number
`c` whose neighborhood the header decides may be any word.
-/

namespace AsIf.Math64.Defined
open PowfNear (ctzll_spec lead_spec)

/-! ## Signed numbers -/

theorem neg_iff {a : W} : (!(BitVec.negOverflow a)) = true ↔ a.toInt ≠ -2^31 := by
  simp [BitVec.negOverflow]

theorem neg_iff_64 {a : W64} : (!(BitVec.negOverflow a)) = true ↔ a.toInt ≠ -2^63 := by
  simp [BitVec.negOverflow]

theorem mul_iff_64 {a b : W64} : (!(BitVec.smulOverflow a b)) = true ↔
    -2^63 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt < 2^63 := by
  simp [BitVec.smulOverflow]
  omega

theorem product {p q : Int} (h1 : -2^20 ≤ p) (h2 : p ≤ 2^20) (h3 : 0 ≤ q) (h4 : q ≤ 2^40) :
    -2^60 ≤ p * q ∧ p * q ≤ 2^60 := by
  have a := Int.mul_le_mul_of_nonneg_right h2 h3
  have b := Int.mul_le_mul_of_nonneg_right h1 h3
  omega

/-- The product of a small exponent and a small count. -/
theorem mul_defined_64 {b : W} {n : W64} (b1 : -2^20 ≤ b.toInt) (b2 : b.toInt ≤ 2^20)
    (hn : n.toNat ≤ 2^40) : (!(BitVec.smulOverflow (BitVec.signExtend 64 b) n)) = true ∧
    (!(BitVec.negOverflow (BitVec.signExtend 64 b * n))) = true := by
  have e : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have i : n.toInt = n.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have p := product b1 b2 (q := n.toInt) (by omega) (by omega)
  refine ⟨mul_iff_64.mpr (by rw [e]; omega), neg_iff_64.mpr ?_⟩
  rw [PowfNear.mul_int (by omega) (by omega) (by omega) (by omega), e]
  omega

/-! ## The parts of a number -/

/-- For every word. -/
theorem split32_facts (u : W) : asif_m64_split32_defined u = true ∧
    (asif_m64_split32 u).m.toNat < 2^24 ∧ -149 ≤ (asif_m64_split32 u).e.toInt ∧
    (asif_m64_split32 u).e.toInt ≤ 361 ∧ (u ≠ 0#32 → (asif_m64_split32 u).m ≠ 0#64) := by
  have lt := u.isLt
  have hb : (u >>> 23).toNat = u.toNat / 2^23 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hf : (u &&& 0x7fffff#32).toNat = u.toNat % 2^23 := and_low u (k := 23) rfl
  have c150 : (150#32).toInt = 150 := rfl
  have bi := toInt_small (a := u >>> 23) (by omega)
  have nz {m : W64} (h : m.toNat ≠ 0) : m ≠ 0#64 := fun e => h (by rw [e]; rfl)
  unfold asif_m64_split32_defined asif_m64_split32
  dsimp only
  cases c : u >>> 23 == 0#32
  · have z : u.toNat / 2^23 ≠ 0 := fun e => beq_eq_false_iff_ne.mp c
      (BitVec.eq_of_toNat_eq (by rw [hb, e]; rfl))
    have o : (BitVec.setWidth 64 ((u &&& 0x7fffff#32) ||| 0x800000#32)).toNat =
        2^23 + u.toNat % 2^23 := by
      have := Nat.two_pow_add_eq_or_of_lt (i := 23) (b := u.toNat % 2^23) (by omega) 1
      rw [Nat.mul_one] at this
      rw [BitVec.toNat_setWidth, BitVec.toNat_or, hf, Nat.or_comm,
        show (0x800000#32).toNat = 2^23 by rfl, ← this]
      omega
    have e := toInt_sub (a := u >>> 23) (b := 150#32) (by omega)
    simp only [Bool.cond_false]
    exact ⟨sub_iff.mpr (by omega), by omega, by omega, by omega, fun _ => nz (by omega)⟩
  · have z : u >>> 23 = 0#32 := beq_iff_eq.mp c
    have z : u.toNat / 2^23 = 0 := by rw [← hb, z]; rfl
    have m : (BitVec.setWidth 64 (u &&& 0x7fffff#32)).toNat = u.toNat := by
      rw [BitVec.toNat_setWidth, hf]
      omega
    simp only [Bool.cond_true]
    refine ⟨trivial, by omega, by decide, by decide, fun h => nz ?_⟩
    rw [m]
    exact fun e => h (BitVec.eq_of_toNat_eq e)

theorem lead_defined {v : Sbinary} (h0 : v.m ≠ 0#64) (h : v.m.toNat < 2^58)
    (lo : -2^20 ≤ v.e.toInt) (hi : v.e.toInt ≤ 2^20) : asif_m64_lead_defined v = true := by
  have pos : v.m.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq e)
  have c := clzll_eq v.m
  have l : v.m.toNat.log2 < 58 := (Nat.log2_lt pos).mpr h
  have c6 : (6#32).toInt = 6 := rfl
  have c63 : (63#32).toInt = 63 := rfl
  have i := toInt_small (a := clzll v.m) (by omega)
  have s : (clzll v.m - 6#32).toNat = 57 - v.m.toNat.log2 := by
    rw [BitVec.toNat_sub, c, show (6#32).toNat = 6 by rfl]
    omega
  have a := toInt_add (a := v.e) (b := 63#32) (by omega)
  unfold asif_m64_lead_defined
  simp only [bne_iff_ne.mpr h0, Bool.and_eq_true, sub_iff, add_iff, Nat.blt_eq, true_and,
    and_assoc]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## The test for equality -/

/-- What the shifts by the exponent `k` need, and the sizes of their results. -/
theorem shifts {k : W} {o : W64} {s t : Nat} (h1 : -t ≤ k.toInt) (h2 : k.toInt ≤ t) (ht : t < 64)
    (ho : o.toNat < 2^s) :
    cond (BitVec.slt 0#32 k) (Nat.blt k.toNat 64) true = true ∧
    cond (BitVec.slt 0#32 k) true (!(BitVec.negOverflow k)) = true ∧
    (cond (BitVec.slt 0#32 k) (o <<< k.toNat) o).toNat < 2^(s+t) ∧
    (cond (BitVec.slt 0#32 k) 0#32 (-k)).toNat ≤ t := by
  have c0 : (0#32).toInt = 0 := rfl
  have grow {i : Nat} (h : i ≤ t) : o.toNat * 2^i < 2^(s+t) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le ho (Nat.pow_le_pow_right (by decide) h) (Nat.two_pow_pos t)
  cases c : BitVec.slt 0#32 k
  · have : ¬ (0#32).toInt < k.toInt := by rw [← BitVec.slt_iff_toInt_lt, c]; decide
    refine ⟨rfl, neg_iff.mpr (by omega), by simpa using grow (Nat.zero_le t), ?_⟩
    rw [Bool.cond_false, BitVec.toNat_neg]
    have := k.isLt
    have := BitVec.toInt_eq_toNat_cond k
    split at this <;> omega
  · have : (0#32).toInt < k.toInt := BitVec.slt_iff_toInt_lt.mp c
    have n := toNat_of_toInt (a := k) (by omega)
    refine ⟨blt (by omega), rfl, ?_, by rw [Bool.cond_true]; exact Nat.zero_le t⟩
    rw [Bool.cond_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (grow (by omega))

theorem powf_tie_defined {x y z : Sbinary} {minus : W} (x0 : x.m ≠ 0#64) (y0 : y.m ≠ 0#64)
    (y1 : y.m.toNat < 2^24) (x2 : -2^10 ≤ x.e.toInt) (x3 : x.e.toInt ≤ 2^10)
    (y2 : -2^10 ≤ y.e.toInt) (y3 : y.e.toInt ≤ 2^10) (z2 : -2^10 ≤ z.e.toInt)
    (z3 : z.e.toInt ≤ 2^10) : asif_m64_powf_tie_defined x minus y z = true := by
  obtain ⟨tx, -, -⟩ := ctzll_spec x0
  obtain ⟨ty, -, -⟩ := ctzll_spec y0
  have ix := toInt_small (a := ctzll x.m) (by omega)
  have iy := toInt_small (a := ctzll y.m) (by omega)
  have ax := toInt_add (a := x.e) (b := ctzll x.m) (by omega)
  have ay := toInt_add (a := y.e) (b := ctzll y.m) (by omega)
  have o1 := add_iff (a := x.e) (b := ctzll x.m) |>.mpr (by omega)
  have o2 := add_iff (a := y.e) (b := ctzll y.m) |>.mpr (by omega)
  have ho : (y.m >>> (ctzll y.m).toNat).toNat < 2^24 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) y1
  unfold asif_m64_powf_tie_defined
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
  have c8 : (8#32).toInt = 8 := rfl
  have c7 : (-7#32).toInt = -7 := by decide
  rw [Bool.or_eq_false_iff] at range
  have k2 : ¬ (8#32).toInt < k.toInt := by rw [← BitVec.slt_iff_toInt_lt, range.1]; decide
  have k1 : ¬ k.toInt < (-7#32).toInt := by rw [← BitVec.slt_iff_toInt_lt, range.2]; decide
  obtain ⟨s1, s2, hn, hr⟩ := shifts (k := k) (o := o) (t := 8) (by omega) (by omega)
    (by decide) ho
  simp only [s1, s2, Bool.true_and]
  generalize cond (BitVec.slt 0#32 k) (o <<< k.toNat) o = n at *
  generalize cond (BitVec.slt 0#32 k) 0#32 (-k) = r at *
  have p8 : 2^r.toNat ≤ 2^8 := Nat.pow_le_pow_right (by decide) hr
  have hp : (1#64 <<< r.toNat).toNat ≤ 2^8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 by rfl]
    omega
  have one : Nat.blt (1 <<< r.toNat) (2^63) = true := blt (by rw [Nat.shiftLeft_eq]; omega)
  obtain ⟨m1, m2⟩ := mul_defined_64 (n := n) b1 b2 (by omega)
  obtain ⟨m3, -⟩ := mul_defined_64 (b := z.e) (n := 1#64 <<< r.toNat) (by omega) (by omega)
    (by omega)
  simp only [m1, m2, m3, one, blt (show r.toNat < 64 by omega), Bool.true_and, Bool.cond_self]
  simp only [cond_iff, implies_true, true_and]
  intro _ _ _
  have start : (set (limbs 8) 0#32 1#64).length = 8 := by simp
  have power (c : W64) (n : Nat) : loopD (fun _ u => (asif_m64_mul_limb u 8 c).2)
      (fun _ u => asif_m64_mul_limb_defined u 8 c) n (set (limbs 8) 0#32 1#64) = true := by
    refine loopD_true (fun u : List W64 => u.length = 8) start
      fun k hk u h => ⟨mul_limb_defined c (by omega), by simpa using h⟩
  simp only [power, limbs_length, Bool.and_eq_true, Nat.blt_eq, true_and]
  refine ⟨by decide, by decide, ?_⟩
  refine loopD_true (fun _ => True) trivial fun k hk _ _ => ⟨?_, trivial⟩
  simp
  omega

/-! ## The whole step -/

/-- **`asif_m64_powf_near` executes no undefined operation**, for all `c` and for `x` and `y` other
than 0. -/
theorem powf_near_defined (fuel : Nat) (c : W) {ux uy : W} (hx : ux ≠ 0#32)
    (hy : uy &&& 0x7fffffff#32 ≠ 0#32) : asif_m64_powf_near_defined fuel c ux uy = true := by
  unfold asif_m64_powf_near_defined
  dsimp only
  obtain ⟨dx, mx, x1, x2, x0⟩ := split32_facts ux
  obtain ⟨dy, my, y1, y2, y0⟩ := split32_facts (uy &&& 0x7fffffff#32)
  obtain ⟨dc, mc, c1, c2, -⟩ := split32_facts c
  replace x0 := x0 hx
  replace y0 := y0 hy
  generalize asif_m64_split32 ux = x at *
  generalize asif_m64_split32 (uy &&& 0x7fffffff#32) = y at *
  generalize asif_m64_split32 c = p at *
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
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun far => ?_⟩
  have c40 : (40#32).toInt = 40 := rfl
  have far : ¬ (40#32).toInt < y.e.toInt := by rw [← BitVec.slt_iff_toInt_lt, far]; decide
  generalize hz : Sbinary.mk (2#64 * p.m + 1#64) (p.e - 1#32) = z
  have zm : z.m = 2#64 * p.m + 1#64 := by rw [← hz]
  have ze : z.e = p.e - 1#32 := by rw [← hz]
  rw [← zm] at m z0
  rw [← ze] at e
  have tie := powf_tie_defined (x := x) (y := y) (z := z) (minus := uy >>> 31) x0 y0 my (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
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
