import AsIf.MathCore.E1Main

/-! The branches of the C function `as_if_e1ef_cr`. -/

namespace AsIf.E1e
open MathCore EFT EFT.Lane Grid

/-- The result up to 5/4, before the table. -/
def low (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_mul (asif_e1_le_df x) (asif_exp_df_scaled ⟨x, 0x00000000#32⟩).1)
    (asif_exp_df_scaled ⟨x, 0x00000000#32⟩).2

/-- The result above 5/4, before the table. -/
def high (x : W) : W := fadd (asif_e1e_gt_df x).hi (asif_e1e_gt_df x).lo

def outcome (x : W) : W := cond (fle x 0x3fa00000#32) (low x) (high x)

/-- The significand of `x` as a number in `[1, 2)`. -/
def unit (x : W) : W := (127#32 <<< 23) ||| (x &&& 0x7fffff#32)

/-- The result from `2^126` on. -/
def last (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ ⟨unit x, 0x00000000#32⟩) (-((x >>> 23) - 127#32))

/-- The result from `2^25` on. -/
def far (x : W) : W := cond (BitVec.ult x 0x7e800000#32) (asif_mc_e1e_tail x (fdiv 0x3f800000#32 x)) (last x)

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_E1E.map fun l => at1 l 0#32

/-- The function with `o` for an ordinary result. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 <|
  cond ((x &&& 0x80000000#32) != 0) 0x7fc00000#32 <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) 0x00000000#32 <|
  cond (BitVec.ule 0x4c000000#32 x) (far x) <|
  cond (((((at1 ASIF_BLOOM1_E1E (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_E1E (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == (at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 k)) 1#32)) none) 35 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_e1ef_cr x = body x (outcome x) := by
  unfold as_if_e1ef_cr body outcome low high far last unit
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_e1ef_cr x = fadd x x := by
  rw [unfolded, body, (Lam.tests x).1, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_e1ef_cr x = 0x7f800000#32 := by
  obtain ⟨c1, c2, -⟩ := Lam.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- Below zero the integral diverges. -/
theorem of_negative {x : W} (h1 : 2^31 < x.toNat) (h2 : x.toNat ≤ 0xff800000) : as_if_e1ef_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, -⟩ := Lam.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_true (by omega), cond_t]

theorem of_inf {x : W} (h : x.toNat = 0x7f800000) : as_if_e1ef_cr x = 0x00000000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := Lam.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_false (by omega), cond_f, c3, decide_eq_true (by omega), cond_t]

theorem of_far {x : W} (h1 : 0x4c000000 ≤ x.toNat) (h2 : x.toNat < 0x7f800000) : as_if_e1ef_cr x = far x := by
  obtain ⟨c1, c2, c3, -⟩ := Lam.tests x
  have c : BitVec.ule 0x4c000000#32 x = true := decide_eq_true h1
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_false (by omega), cond_f, c3, decide_eq_false (by omega), cond_f, c, cond_t]

theorem far_tail {x : W} (h : x.toNat < 0x7e800000) : far x = asif_mc_e1e_tail x (fdiv 0x3f800000#32 x) := by
  have c : BitVec.ult x 0x7e800000#32 = true := decide_eq_true h
  rw [far, c, cond_t]

theorem far_last {x : W} (h : 0x7e800000 ≤ x.toNat) : far x = last x := by
  have c : BitVec.ult x 0x7e800000#32 = false := decide_eq_false (Nat.not_lt.mpr h)
  rw [far, c, cond_f]

/-- The branch for ordinary inputs. -/
theorem ordinary {x : W} (h1 : 0 < x.toNat) (h2 : x.toNat < 0x4c000000) (soft : x ∉ hardWords) :
    as_if_e1ef_cr x = cond (Nat.ble x.toNat 0x3fa00000) (low x) (high x) := by
  obtain ⟨c1, c2, c3, -⟩ := Lam.tests x
  have none : search (fun k => cond (x == (at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 k)) 1#32)) none) 35 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 35).all fun i => hardWords.contains (at1 (at2 ASIF_HARD_E1E (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  have c : BitVec.ule 0x4c000000#32 x = false := decide_eq_false (Nat.not_le.mpr h2)
  have o : outcome x = cond (Nat.ble x.toNat 0x3fa00000) (low x) (high x) := by
    unfold outcome
    rw [E1.fle_code (by omega) (by decide), show decide (x.toNat ≤ (0x3fa00000#32).toNat) = Nat.ble x.toNat 0x3fa00000 from by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Iff.rfl]
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_false (by omega), cond_f, c3, decide_eq_false (by omega), cond_f, c, cond_f, none, o]
  exact Bool.cond_self _ _

/-! ### The integer test of the branch from `2^25` on -/

theorem sig_nat (u : W) : (asif_mc_sig u).toNat = 2^23 + u.toNat % 2^23 := by
  unfold asif_mc_sig
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#32 : W).toNat = 2^23 from rfl, Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt (i := 23) (Nat.mod_lt u.toNat (by decide)) 1
  rw [Nat.mul_one] at this
  exact this.symm

/-- The significand of the reciprocal, on the scale of the cut below it. -/
def recipSig (m q : Nat) : Nat := if m = 2^23 then 2^24 else 2^23 + q % 2^23

theorem gap_nat {m q : W} (h0 : 0 < m.toNat) (hm : m.toNat < 2^24) :
    ((asif_mc_recip_gap m q 0#32).toNat + m.toNat*(2*recipSig m.toNat q.toNat - 1)) % 2^32 = 0 := by
  have r : (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)).toNat = recipSig m.toNat q.toNat := by
    unfold recipSig
    by_cases h : m = 0x800000#32
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.mpr h, cond_f, sig_nat, ite_eq_right]
      intro e; exact h (BitVec.eq_of_toNat_eq e)
  have s : 2^23 ≤ recipSig m.toNat q.toNat ∧ recipSig m.toNat q.toNat ≤ 2^24 := by unfold recipSig; split <;> omega
  unfold asif_mc_recip_gap
  dsimp only
  rw [show ((0#32 : W) != 0) = false from rfl, cond_f]
  generalize (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)) = u at *
  have t : ((2#32 : W)*u - 1#32).toNat = 2*recipSig m.toNat q.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_mul, r, show (2#32 : W).toNat = 2 from rfl, show (1#32 : W).toNat = 1 from rfl]
    omega
  rw [BitVec.toNat_sub, BitVec.toNat_mul, t, show (0#32 : W).toNat = 0 from rfl, Nat.add_zero]
  generalize m.toNat*(2*recipSig m.toNat q.toNat - 1) = p
  omega

/-- The branch subtracts one unit when the test holds, for the exponent field `f`, the significand `m`, and the distance
`g` of the cut. -/
theorem tail_nat {x q : W} (lo : 0x4c000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (q0 : 0 < q.toNat) {g : Nat}
    (hg : g < 2^32) (eg : (g + (2^23 + x.toNat%2^23)*(2*recipSig (2^23 + x.toNat%2^23) q.toNat - 1)) % 2^32 = 0) :
    (asif_mc_e1e_tail x q).toNat = q.toNat - (if x.toNat/2^23 < 175 ∧
      g*(2^23 + x.toNat%2^23) + g/2^(x.toNat/2^23 - 150) < 2^(198 - x.toNat/2^23) then 1 else 0) := by
  have ee : ((x >>> 23) - 127#32).toNat = x.toNat/2^23 - 127 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (127#32 : W).toNat = 127 from rfl]
    omega
  have sm := sig_nat x
  have gn := gap_nat (m := asif_mc_sig x) (q := q) (by omega) (by omega)
  unfold asif_mc_e1e_tail
  dsimp only
  generalize (x >>> 23) - 127#32 = e at *
  have s : BitVec.sle 48#32 e = decide (48 ≤ e.toNat) := by
    unfold BitVec.sle
    rw [BitVec.toInt_eq_toNat_of_lt (x := e) (by omega), show (48#32 : W).toInt = 48 from rfl]
    congr 1; apply propext; omega
  rw [s]
  by_cases c : 48 ≤ e.toNat
  · rw [decide_eq_true c, cond_t, ite_eq_right (by omega), Nat.sub_zero]
  · rw [decide_eq_false c, cond_f]
    rw [sm] at gn
    have G : (asif_mc_recip_gap (asif_mc_sig x) q 0#32).toNat = g := by
      have := (asif_mc_recip_gap (asif_mc_sig x) q 0#32).isLt
      generalize (2^23 + x.toNat%2^23)*(2*recipSig (2^23 + x.toNat%2^23) q.toNat - 1) = p at *
      omega
    generalize asif_mc_recip_gap (asif_mc_sig x) q 0#32 = Gw at *
    generalize asif_mc_sig x = m at *
    have k0 : (e - 23#32).toNat = x.toNat/2^23 - 150 := by
      rw [BitVec.toNat_sub, show (23#32 : W).toNat = 23 from rfl]; omega
    have p1 : g*m.toNat ≤ (2^32-1)*2^24 := Nat.mul_le_mul (by omega) (by omega)
    have p2 : g/2^(x.toNat/2^23 - 150) ≤ g := Nat.div_le_self _ _
    have p : (BitVec.setWidth 64 Gw * BitVec.setWidth 64 m + BitVec.setWidth 64 (Gw >>> (e - 23#32).toNat)).toNat =
        g*m.toNat + g/2^(x.toNat/2^23 - 150) := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, k0,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, G, Nat.mod_eq_of_lt (a := g) (by omega),
        Nat.mod_eq_of_lt (a := m.toNat) (by omega), Nat.mod_eq_of_lt (a := g*m.toNat) (by omega),
        Nat.mod_eq_of_lt (a := g/2^(x.toNat/2^23 - 150)) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    have k : (71#32 - e).toNat = 198 - x.toNat/2^23 := by
      rw [BitVec.toNat_sub, show (71#32 : W).toNat = 71 from rfl]; omega
    have t : (BitVec.signExtend 64 1#32 <<< (71#32 - e).toNat).toNat = 2^(198 - x.toNat/2^23) := by
      rw [k, BitVec.toNat_shiftLeft, show (BitVec.signExtend 64 1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have u : BitVec.ult (BitVec.setWidth 64 Gw * BitVec.setWidth 64 m + BitVec.setWidth 64 (Gw >>> (e - 23#32).toNat))
        (BitVec.signExtend 64 1#32 <<< (71#32 - e).toNat) =
        decide (g*m.toNat + g/2^(x.toNat/2^23 - 150) < 2^(198 - x.toNat/2^23)) := by unfold BitVec.ult; rw [p, t]
    rw [u, sm]
    have lt := q.isLt
    by_cases d : g*(2^23 + x.toNat%2^23) + g/2^(x.toNat/2^23 - 150) < 2^(198 - x.toNat/2^23)
    · rw [decide_eq_true d, ite_eq_left ⟨by omega, d⟩, BitVec.toNat_sub, show (bit true).toNat = 1 from rfl]; omega
    · rw [decide_eq_false d, ite_eq_right fun h => d h.2, BitVec.toNat_sub, show (bit false).toNat = 0 from rfl]; omega

end AsIf.E1e
