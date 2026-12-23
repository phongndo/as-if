import AsIf.MathCore.DawsnMain

/-! The integer test of `dawsnf` from `2^14` on, on natural numbers. -/

namespace AsIf.Dawsn
open MathCore EFT EFT.Lane

theorem sig_nat (u : W) : (asif_mc_sig u).toNat = 2^23 + u.toNat % 2^23 := by
  unfold asif_mc_sig
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#32 : W).toNat = 2^23 from rfl, Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt (i := 23) (Nat.mod_lt u.toNat (by decide)) 1
  rw [Nat.mul_one] at this
  exact this.symm

/-- The significand of the reciprocal, on the scale of the cut above it. -/
def recipSig (m q : Nat) : Nat := if m = 2^23 then 2^24 else 2^23 + q % 2^23

theorem gap_nat {m q : W} (hm : m.toNat < 2^24) :
    (asif_mc_recip_gap m q 1#32).toNat = m.toNat*(2*recipSig m.toNat q.toNat + 1) % 2^32 := by
  have r : (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)).toNat = recipSig m.toNat q.toNat := by
    unfold recipSig
    by_cases h : m = 0x800000#32
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.mpr h, cond_f, sig_nat, ite_eq_right]
      intro e; exact h (BitVec.eq_of_toNat_eq e)
  have s : recipSig m.toNat q.toNat ≤ 2^24 := by unfold recipSig; split <;> omega
  unfold asif_mc_recip_gap
  dsimp only
  rw [show ((1#32 : W) != 0) = true from rfl, cond_t]
  generalize (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)) = u at *
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, r, show (2#32 : W).toNat = 2 from rfl,
    show (1#32 : W).toNat = 1 from rfl, Nat.mod_eq_of_lt (a := 2*recipSig m.toNat q.toNat) (by omega),
    Nat.mod_eq_of_lt (a := 2*recipSig m.toNat q.toNat + 1) (by omega)]

theorem split_product (g s : Nat) : g*(s/16) + g*(s%16)/16 = g*s/16 := by
  have e : g*s = 16*(g*(s/16)) + g*(s%16) := by
    rw [show 16*(g*(s/16)) = g*(16*(s/16)) from Nat.mul_left_comm _ _ _, ← Nat.mul_add, Nat.div_add_mod]
  rw [e, Nat.mul_add_div (by decide)]

/-- The branch adds one unit when the test holds. -/
theorem tail_nat {x q : W} {M G : Nat} (lo : 0x46800000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (hq : q.toNat < 0x7f800000)
    (hM : M = 2^23 + x.toNat%2^23) (hG : G = M*(2*recipSig M q.toNat + 1) % 2^32) :
    (asif_mc_dawson_tail x q).toNat = q.toNat + (if x.toNat/2^23 < 151 ∧ G < 2^19 ∧
      G*(M*M)/16 < 2^(343 - 2*(x.toNat/2^23)) then 1 else 0) := by
  have ee : ((x >>> 23) - 127#32).toNat = x.toNat/2^23 - 127 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (127#32 : W).toNat = 127 from rfl]
    omega
  have sm := sig_nat x
  rw [← hM] at sm
  have M1 : M < 2^24 := by omega
  have g := gap_nat (m := asif_mc_sig x) (q := q) (by omega)
  rw [sm, ← hG] at g
  unfold asif_mc_dawson_tail
  dsimp only
  generalize (x >>> 23) - 127#32 = e at *
  have s : BitVec.sle 24#32 e = decide (24 ≤ e.toNat) := by
    unfold BitVec.sle
    rw [BitVec.toInt_eq_toNat_of_lt (x := e) (by omega), show (24#32 : W).toInt = 24 from rfl]
    congr 1; apply propext; omega
  rw [s]
  by_cases c : 24 ≤ e.toNat
  · rw [decide_eq_true c, cond_t, ite_eq_right (by omega), Nat.add_zero]
  rw [decide_eq_false c, cond_f]
  generalize asif_mc_recip_gap (asif_mc_sig x) q 1#32 = Gw at *
  generalize asif_mc_sig x = m at *
  by_cases d : 2^19 ≤ G
  · rw [Atan.ule_t (by rw [g]; exact d), cond_t, ite_eq_right (by omega), Nat.add_zero]
  rw [Atan.ule_f (by rw [g]; change G < 2^19; omega), cond_f]
  have S1 : M*M < 2^48 := by
    calc M*M < 2^24*2^24 := Nat.mul_lt_mul'' M1 M1
      _ = 2^48 := by decide
  have sq : (BitVec.setWidth 64 m * BitVec.setWidth 64 m).toNat = M*M := by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, sm, Nat.mod_eq_of_lt (a := M) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.setWidth 64 m * BitVec.setWidth 64 m = Q at *
  have gw : (BitVec.setWidth 64 Gw).toNat = G := by
    rw [BitVec.toNat_setWidth, g]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.setWidth 64 Gw = H at *
  have b0 : G*(M*M/16) ≤ 2^19*2^44 := Nat.mul_le_mul (by omega) (by omega)
  have b1 : G*(M*M%16) ≤ 2^19*16 := Nat.mul_le_mul (by omega) (by omega)
  have p0 : (H * (Q >>> 4)).toNat = G*(M*M/16) := by
    rw [BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, gw, sq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b0 (by decide))
  have p1 : ((H * (Q &&& BitVec.setWidth 64 15#32)) >>> 4).toNat = G*(M*M%16)/16 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul, BitVec.toNat_and,
      show (BitVec.setWidth 64 15#32).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod, gw, sq,
      Nat.mod_eq_of_lt (a := G*(M*M%2^4)) (Nat.lt_of_le_of_lt b1 (by decide))]
  have p : (H * (Q >>> 4) + (H * (Q &&& BitVec.setWidth 64 15#32)) >>> 4).toNat = G*(M*M)/16 := by
    rw [BitVec.toNat_add, p0, p1, split_product]
    exact Nat.mod_eq_of_lt (by rw [← split_product]; omega)
  have k : (89#32 - 2#32*e).toNat = 343 - 2*(x.toNat/2^23) := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, show (89#32 : W).toNat = 89 from rfl, show (2#32 : W).toNat = 2 from rfl]; omega
  have t : (BitVec.signExtend 64 1#32 <<< (89#32 - 2#32*e).toNat).toNat = 2^(343 - 2*(x.toNat/2^23)) := by
    rw [k, BitVec.toNat_shiftLeft, show (BitVec.signExtend 64 1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have u : BitVec.ult (H * (Q >>> 4) + (H * (Q &&& BitVec.setWidth 64 15#32)) >>> 4)
      (BitVec.signExtend 64 1#32 <<< (89#32 - 2#32*e).toNat) = decide (G*(M*M)/16 < 2^(343 - 2*(x.toNat/2^23))) := by
    unfold BitVec.ult; rw [p, t]
  rw [u]
  by_cases r : G*(M*M)/16 < 2^(343 - 2*(x.toNat/2^23))
  · rw [decide_eq_true r, ite_eq_left ⟨by omega, by omega, r⟩, BitVec.toNat_add, show (bit true).toNat = 1 from rfl]; omega
  · rw [decide_eq_false r, ite_eq_right fun h => r h.2.2, BitVec.toNat_add, show (bit false).toNat = 0 from rfl]; omega

end AsIf.Dawsn
