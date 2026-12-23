import AsIf.MathCore.Source

/-! `asif_tgamma_pos_df` by the number of the unit interval that holds its argument. -/

namespace AsIf.Tgamma
open MathCore EFT EFT.Lane

/-- One pass of the loop above 3. -/
def posStep (y : DF) (k : Nat) (p : DF × W) : DF × W :=
  let g := asif_df_mul p.1 (asif_df_add_f y (fneg (ofInt (1#32 + BitVec.ofNat 32 k))))
  cond (flt 0x5f800000#32 g.hi) (⟨fmul g.hi 0x1f800000#32, fmul g.lo 0x1f800000#32⟩, p.2 + 64#32) (g, p.2)

/-- The argument of the polynomial. -/
def place (y : DF) (n : Nat) : DF := asif_df_add_f (asif_df_add_f y (fneg (ofInt (BitVec.ofNat 32 n)))) (fneg 0x3f000000#32)

theorem code_table : ((List.range 44).all fun n => decide (BitVec.ofNat 32 n - 2#32 + 2#32 = BitVec.ofNat 32 n) &&
    (Nat.ble n 1 || (!BitVec.slt (BitVec.ofNat 32 n - 2#32) 0#32 &&
      (Nat.beq n 2 || (BitVec.slt 0#32 (BitVec.ofNat 32 n - 2#32) && Nat.beq (stepsTo 1#32 (BitVec.ofNat 32 n - 2#32)) (n-2)))))) = true := by
  decide +kernel

theorem loop_same {α : Type} (a b : Nat → α → α) (e : ∀ k p, a k p = b k p) (n : Nat) (p : α) : loop a n p = loop b n p := by
  rw [show a = b from funext fun k => funext fun p => e k p]

/-- The code by the number `K = (int)floorf(y.hi)`. -/
theorem pos_shape (y : DF) : asif_tgamma_pos_df y = (fun K : W =>
    let g := asif_tgamma_25_df (asif_df_add_f (asif_df_add_f y (fneg (ofInt (K - 2#32 + 2#32)))) (fneg 0x3f000000#32))
    cond (BitVec.slt (K - 2#32) 0#32)
      (asif_df_div g (loop (fun k d => asif_df_mul d (asif_df_add_f y (ofInt (BitVec.ofNat 32 k)))) (steps 0#32 (-(K - 2#32))) ⟨0x3f800000#32, 0#32⟩), 0#32)
      (cond (BitVec.slt 0#32 (K - 2#32)) (loop (posStep y) (stepsTo 1#32 (K - 2#32)) (g, 0#32)) (g, 0#32))) (toInt (floorf y.hi)) := by
  unfold asif_tgamma_pos_df
  generalize toInt (floorf y.hi) = K
  dsimp only
  cases BitVec.slt (K - 2#32) 0#32 with
  | true => rfl
  | false =>
    cases BitVec.slt 0#32 (K - 2#32) with
    | false => rfl
    | true =>
      simp only [Bool.cond_true, Bool.cond_false]
      refine loop_same _ _ (fun k p => ?_) _ _
      unfold posStep
      dsimp only

theorem pos_code {y : DF} {n : Nat} (n2 : 2 ≤ n) (n43 : n < 44) (h : toInt (floorf y.hi) = BitVec.ofNat 32 n) :
    asif_tgamma_pos_df y = loop (posStep y) (n-2) (asif_tgamma_25_df (place y n), 0#32) := by
  have t := List.all_eq_true.mp code_table n (List.mem_range.mpr n43)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true'] at t
  obtain ⟨t1, t2⟩ := t
  obtain ⟨t2, t3⟩ := t2.resolve_left (by omega)
  rw [pos_shape, h]
  dsimp only
  rw [t1, t2, Bool.cond_false]
  rcases Nat.lt_or_ge 2 n with n3 | n3
  · obtain ⟨t3, t4⟩ := t3.resolve_left (by omega)
    rw [t3, t4, Bool.cond_true]
    rfl
  · obtain rfl : n = 2 := by omega
    rfl

theorem pos_code0 {y : DF} (h : toInt (floorf y.hi) = 0#32) : asif_tgamma_pos_df y =
    (asif_df_div (asif_tgamma_25_df (place y 0)) (asif_df_mul (asif_df_mul ⟨0x3f800000#32, 0#32⟩ (asif_df_add_f y (ofInt 0#32)))
      (asif_df_add_f y (ofInt 1#32))), 0#32) := by
  rw [pos_shape, h]; rfl

theorem pos_code1 {y : DF} (h : toInt (floorf y.hi) = 1#32) : asif_tgamma_pos_df y =
    (asif_df_div (asif_tgamma_25_df (place y 1)) (asif_df_mul ⟨0x3f800000#32, 0#32⟩ (asif_df_add_f y (ofInt 0#32))), 0#32) := by
  rw [pos_shape, h]; rfl

end AsIf.Tgamma
