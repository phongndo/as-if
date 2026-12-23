import AsIf.MathCore.TgammaMain

/-!
Which branch of `tgammaf` an input takes, in terms of its word.
-/

namespace AsIf.Tgamma
open MathCore EFT EFT.Lane


theorem sign_test (x : W) : (x >>> 31 != 0) = decide (2^31 ≤ x.toNat) := by
  have b := x.isLt
  have e : (x >>> 31).toNat = x.toNat/2^31 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, bne_iff_ne]
    intro z; rw [z] at e; rw [show (0 : W).toNat = 0 from rfl] at e; omega
  · rw [decide_eq_false h, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [e, show (0 : W).toNat = 0 from rfl]; omega

theorem ule_no {a b : W} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : n < m) : BitVec.ule a b = false :=
  decide_eq_false (by rw [ha, hb]; exact Nat.not_le_of_lt h)
theorem ule_yes {a b : W} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m ≤ n) : BitVec.ule a b = true :=
  decide_eq_true (by rw [ha, hb]; exact h)
theorem ult_no {a b : W} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : n ≤ m) : BitVec.ult a b = false :=
  decide_eq_false (by rw [ha, hb]; exact Nat.not_lt_of_le h)
theorem ult_yes {a b : W} {m n : Nat} (ha : a.toNat = m) (hb : b.toNat = n) (h : m < n) : BitVec.ult a b = true :=
  decide_eq_true (by rw [ha, hb]; exact h)

theorem mag_zero {x : W} (h : x.toNat % 2^31 ≠ 0) : ((x &&& 0x7fffffff#32) == 0#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  have := mag_eq x
  rw [e] at this; exact h this.symm

theorem plus_sign {x : W} (h : x.toNat < 2^31) : (x >>> 31 != 0) = false := by
  rw [sign_test, decide_eq_false (Nat.not_le_of_lt h)]
theorem minus_sign {x : W} (h : 2^31 ≤ x.toNat) : (x >>> 31 != 0) = true := by
  rw [sign_test, decide_eq_true h]

theorem pick_plus {A B C D E : W} {a b c d e : Bool} (t1 : a = false) (t2 : b = false) (t3 : c = false) (t4 : d = false) (t5 : e = false) :
    cond a A (cond b B (cond (!c) (cond (d || e) C D) E)) = D := by
  rw [t1, t2, t3, t4, t5]; rfl

/-- The regular inputs above zero. -/
theorem at_body_plus {x : W} (h : x ∉ hardInputs) (lo : 0x200000 < x.toNat) (hi : x.toNat < 0x420c2910) : as_if_tgammaf_cr x = body x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat := by rw [mag_eq]; exact Nat.mod_eq_of_lt (by omega)
  have t1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x7f800000) rfl m (by omega)
  have t2 := mag_zero (x := x) (by omega)
  have t3 := plus_sign (x := x) (by omega)
  have t4 : BitVec.ule 0x420c2910#32 x = false := ule_no (m := 0x420c2910) rfl rfl hi
  have t5 : BitVec.ule x 0x200000#32 = false := ule_no (n := 0x200000) rfl rfl lo
  exact (code h).trans (pick_plus t1 t2 t3 t4 t5)

theorem pick_minus {A B C D E F G H : W} {a b c d e f g i : Bool} (t1 : a = false) (t2 : b = false) (t3 : c = true) (t4 : d = false) (t5 : e = false)
    (t6 : f = true → g = false ∧ i = false) : cond a A (cond b B (cond (!c) C (cond d D (cond e E (cond f (cond g F (cond i G H)) H))))) = H := by
  rw [t1, t2, t3, t4, t5]
  cases f
  · rfl
  · rw [(t6 rfl).1, (t6 rfl).2]; rfl

/-- The regular inputs below zero. -/
theorem at_body_minus {x : W} (h : x ∉ hardInputs) (lo : 2^31 + 0x200000 < x.toNat) (top : x.toNat < 2^31 + 0x4b000000)
    (frac : 2^31 + 0x3f800000 ≤ x.toNat → feq (floorf x) x = false ∧ fle x (fneg 0x42280000#32) = false) : as_if_tgammaf_cr x = body x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat - 2^31 := by rw [mag_eq]; omega
  have t1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x7f800000) rfl m (by omega)
  have t2 := mag_zero (x := x) (by omega)
  have t3 := minus_sign (x := x) (by omega)
  have t4 : BitVec.ule (x &&& 0x7fffffff#32) 0x200000#32 = false := ule_no (n := 0x200000) m rfl (by omega)
  have t5 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := ule_no (m := 0x4b000000) rfl m (by omega)
  have t6 : BitVec.ule 0x3f800000#32 (x &&& 0x7fffffff#32) = true → 2^31 + 0x3f800000 ≤ x.toNat := by
    intro q
    refine Classical.byContradiction fun n => ?_
    rw [ule_no (a := 0x3f800000#32) (m := 0x3f800000) rfl m (by omega)] at q
    exact Bool.false_ne_true q
  exact (code h).trans (pick_minus t1 t2 t3 t4 t5 fun q => frac (t6 q))

theorem pick_body {A B C D E F : W} {a b c d : Bool} {t u v : Bool} (t1 : a = t) (t2 : c = u) (t3 : d = v) :
    cond a (cond b A B) (cond c (cond (!d) C D) (cond (!d) E F)) = cond t (cond b A B) (cond u (cond v D C) (cond v F E)) := by
  rw [t1, t2, t3]; cases v <;> rfl

theorem body_at (x : W) {t u v : Bool} (t1 : BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32 = t) (t2 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f000000#32 = u)
    (t3 : (x >>> 31 != 0) = v) : body x = cond t (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x25000000#32) (branchTiny x) (branchSmall x))
      (cond u (cond v (nearMinus x) (nearPlus x)) (cond v (minus x) (plus x))) := by
  unfold body
  exact pick_body t1 t2 t3

theorem cond4 {A B C D E : W} : cond false A (cond false (cond false B C) (cond false D E)) = E := rfl
theorem cond3 {A B C D E : W} : cond false A (cond false (cond true B C) (cond true D E)) = D := rfl
theorem cond2 {A B C D E : W} : cond false A (cond true (cond false B C) (cond false D E)) = C := rfl
theorem cond1 {A B C D E : W} : cond false A (cond true (cond true B C) (cond true D E)) = B := rfl
theorem cond0 {A B : W} : cond true A B = A := rfl

theorem at_plus {x : W} (h : x ∉ hardInputs) (lo : 0x3f000000 ≤ x.toNat) (hi : x.toNat < 0x420c2910) : as_if_tgammaf_cr x = plus x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat := by rw [mag_eq]; exact Nat.mod_eq_of_lt (by omega)
  exact (at_body_plus h (by omega) hi).trans
    ((body_at x (ult_no (n := 0x32800000) m rfl (by omega)) (ult_no (n := 0x3f000000) m rfl lo) (plus_sign (by omega))).trans cond4)

theorem at_nearPlus {x : W} (h : x ∉ hardInputs) (lo : 0x32800000 ≤ x.toNat) (hi : x.toNat < 0x3f000000) : as_if_tgammaf_cr x = nearPlus x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat := by rw [mag_eq]; exact Nat.mod_eq_of_lt (by omega)
  exact (at_body_plus h (by omega) (by omega)).trans
    ((body_at x (ult_no (n := 0x32800000) m rfl lo) (ult_yes (n := 0x3f000000) m rfl hi) (plus_sign (by omega))).trans cond2)

theorem at_minus {x : W} (h : x ∉ hardInputs) (lo : 0xbf000000 ≤ x.toNat) (hi : x.toNat < 0xc2280000)
    (frac : 2^31 + 0x3f800000 ≤ x.toNat → feq (floorf x) x = false ∧ fle x (fneg 0x42280000#32) = false) : as_if_tgammaf_cr x = minus x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat - 2^31 := by rw [mag_eq]; omega
  exact (at_body_minus h (by omega) (by omega) frac).trans
    ((body_at x (ult_no (n := 0x32800000) m rfl (by omega)) (ult_no (n := 0x3f000000) m rfl (by omega)) (minus_sign (by omega))).trans cond3)

theorem at_nearMinus {x : W} (h : x ∉ hardInputs) (lo : 0xb2800000 ≤ x.toNat) (hi : x.toNat < 0xbf000000) : as_if_tgammaf_cr x = nearMinus x := by
  have m : (x &&& 0x7fffffff#32).toNat = x.toNat - 2^31 := by rw [mag_eq]; omega
  exact (at_body_minus h (by omega) (by omega) (fun q => absurd q (by omega))).trans
    ((body_at x (ult_no (n := 0x32800000) m rfl (by omega)) (ult_yes (n := 0x3f000000) m rfl (by omega)) (minus_sign (by omega))).trans cond1)

theorem pick_small {A B : W} {a t : Bool} (h : a = t) : cond a A B = cond t A B := by rw [h]

/-- `|x| < 2^-26`. -/
theorem at_small {x : W} (h : x ∉ hardInputs) (lo : 0x200000 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x32800000) :
    as_if_tgammaf_cr x = cond (decide (x.toNat % 2^31 < 0x25000000)) (branchTiny x) (branchSmall x) := by
  have b := x.isLt
  have e : as_if_tgammaf_cr x = body x := by
    by_cases s : x.toNat < 2^31
    · exact at_body_plus h (by omega) (by omega)
    · exact at_body_minus h (by omega) (by omega) (fun q => absurd q (by omega))
  refine (e.trans ((body_at x (ult_yes (n := 0x32800000) (mag_eq x) rfl hi) rfl rfl).trans cond0)).trans (pick_small ?_)
  by_cases q : x.toNat % 2^31 < 0x25000000
  · rw [decide_eq_true q]; exact ult_yes (n := 0x25000000) (mag_eq x) rfl q
  · rw [decide_eq_false q]; exact ult_no (n := 0x25000000) (mag_eq x) rfl (by omega)

end AsIf.Tgamma
