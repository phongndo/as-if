import AsIf.Machine.Math32.Range

/-!
The error terms of the binary32 code are small. A number and its rounded value differ by at most
half of the distance between the floats there (`Rounds.error`). So `a*b - fl(a*b)`, and the terms of
a sum of two floats that the code computes with subtractions, have intervals much smaller than those
of their operands. The three rules need no order between the operands.
-/

namespace AsIf.Machine.Range32

open AsIf.MathCore Grid Format
open Range (forceInt forceInt_eq)

/-- The distance between two floats next to the code `i`, in units of `2^-149`. -/
def gap (i : Nat) : Nat := 2^(i / 2^23 - 1)

theorem gap_eq (i : Nat) : spacing EFT.Lane.F.n i = gap i := by
  unfold spacing gap
  change 2^(i / 2^23 - 1) = _
  rfl

theorem gap_mono {i j : Nat} (h : i ≤ j) : gap i ≤ gap j :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.div_le_div_right h) 1)

/-- The error of one rounding. -/
theorem round_gap (f : Format) {d z : Nat} (hd : 0 < d) (fin : round f d z < f.inf) :
    2*(d*value f.n (round f d z)) ≤ 2*z + d*spacing f.n (round f d z) ∧
      2*z ≤ 2*(d*value f.n (round f d z)) + d*spacing f.n (round f d z) := by
  have ⟨_, cut⟩ := round_correct f hd z
  generalize round f d z = m at *
  have up : ¬Above (d*value f.n m) (d*value f.n (m+1)) m z := mt (cut m fin).mpr (Nat.lt_irrefl m)
  unfold Above at up
  rw [step f.nt, Nat.mul_add] at up
  refine ⟨?_, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · have : value f.n 0 = 0 := by simp [value]
    rw [this]; omega
  · have lo := (cut (m-1) (by omega)).mp (by omega)
    unfold Above at lo
    have st := step f.nt (m-1)
    rw [Nat.sub_add_cancel pos] at lo st
    have mono : spacing f.n (m-1) ≤ spacing f.n m :=
      Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (Nat.div_le_div_right (by omega)) 1)
    have mono := Nat.mul_le_mul_left d mono
    rw [st, Nat.mul_add] at lo ⊢
    omega

/-- The same with a sign: `M` belongs to the code `m`. -/
theorem error_sign {z : Int} {m M g : Nat} {s : Bool} (zero : m = 0 → M = 0)
    (e : 2*M ≤ 2*z.natAbs + g ∧ 2*z.natAbs ≤ 2*M + g) {k : Int}
    (hk : k = if Fused.negative z s then -(m : Int) else m) :
    2 * (if k < 0 then -(M : Int) else M) ≤ 2*z + g ∧
      2*z ≤ 2 * (if k < 0 then -(M : Int) else M) + g := by
  cases n : Fused.negative z s with
  | true =>
    rw [n, ite_eq_left rfl] at hk
    simp only [Fused.negative, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at n
    split <;> omega
  | false =>
    rw [n, ite_eq_right (by decide)] at hk
    simp only [Fused.negative, Bool.or_eq_false_iff, decide_eq_false_iff_not] at n
    split <;> omega

theorem Rounds.error {z : Int} {d : Nat} {w : W} (h : Rounds z d w) (fin : EFT.Lane.finite w) :
    2 * (EFT.Lane.val w * d) ≤ 2 * z + (gap (key w).natAbs * d : Nat) ∧
      2 * z ≤ 2 * (EFT.Lane.val w * d) + (gap (key w).natAbs * d : Nat) := by
  obtain ⟨hd, s, h⟩ := h
  have k := key_pack h (round_correct EFT.Lane.F hd z.natAbs).1
  have r : (key w).natAbs = round EFT.Lane.F d z.natAbs := by
    rw [k]
    generalize round EFT.Lane.F d z.natAbs = m
    split <;> omega
  have small : (key w).natAbs < 0x7f800000 := by
    rw [finite_iff] at fin
    change (-0x7f800000 : Int) < _ ∧ _ < (0x7f800000 : Int) at fin
    omega
  have e := round_gap EFT.Lane.F hd (z := z.natAbs) (by rw [← r]; exact small)
  rw [← r] at e k
  rw [← mag_eq, gap_eq, Nat.mul_comm d, Nat.mul_comm d] at e
  have zero : (key w).natAbs = 0 → mag (key w).natAbs * d = 0 := fun h => by
    rw [h, mag_zero, Nat.zero_mul]
  have g := error_sign zero e k
  rw [val_key, num_eq]
  split at g
  · rename_i neg
    rw [ite_eq_left neg, Int.neg_mul, ← Int.natCast_mul]; exact g
  · rename_i neg
    rw [ite_eq_right neg, ← Int.natCast_mul]; exact g

/-- The largest gap in an interval. -/
def wide (a b : Int) : Nat := gap (max a.natAbs b.natAbs)

theorem wide_le {a b k : Int} (h0 : a ≤ k) (h1 : k ≤ b) : gap k.natAbs ≤ wide a b :=
  gap_mono (by omega)

/-- The error of `w`, from the interval of `w`. -/
theorem Rounds.wide {z : Int} {d : Nat} {w : W} (h : Rounds z d w) {A : Abs} (hw : A.Has w)
    {a b : Int} (e : A.inner = some (a, b)) :
    2 * (EFT.Lane.val w * d) ≤ 2 * z + (wide a b * d : Nat) ∧
      2 * z ≤ 2 * (EFT.Lane.val w * d) + (wide a b * d : Nat) := by
  obtain ⟨fin, h0, h1⟩ := hw.inner e
  rw [val_key, num_le] at h0 h1
  have g := Nat.mul_le_mul_right d (wide_le h0 h1)
  have := h.error fin
  omega

/-- `g/2` in both directions. -/
def about (g d : Nat) : Abs := box (-(g * d / 2 : Nat)) (g * d / 2 : Nat) d d

theorem about_has {z : Int} {g d : Nat} {w : W} (h : Rounds z d w) (h0 : -(g * d : Nat) ≤ 2 * z)
    (h1 : 2 * z ≤ (g * d : Nat)) : (about g d).Has w :=
  box_has h (by omega) (by omega) (Nat.le_refl _) (Nat.le_refl _)

variable {A B S T U : Abs} {a b s : W}

/-- The error of a product, for the interval `S` of the product. -/
def prodError (A B S : Abs) : Abs := on A fun _ _ => on B fun _ _ => on S fun p q =>
  about (wide p q) (2^149)

theorem prodError_has (ha : A.Has a) (hb : B.Has b) (hs : S.Has s) (e : fmul a b = s) :
    (prodError A B S).Has (fmaf a b (fneg s)) := by
  subst e
  unfold prodError on
  split
  · rename_i ea
    split
    · rename_i eb
      split
      · rename_i es
        have fa := (ha.inner ea).1
        have fb := (hb.inner eb).1
        have fs := (hs.inner es).1
        have r := fmaf_rounds fa fb (EFT.Lane.finite_neg fs)
        have e := (fmul_rounds fa fb).wide hs es
        rw [EFT.Lane.neg_val, Int.neg_mul] at r
        exact about_has r (by omega) (by omega)
      · trivial
    · trivial
  · trivial

/-- `b - (s - a)` for the sum `s` of `a` and `b`, with the intervals of `s` and `s - a`. -/
def sumError (A B S T : Abs) : Abs :=
  on A fun _ _ => on B fun _ _ => on S fun p q => on T fun t u => about (wide p q + wide t u) 1

theorem sumError_has (ha : A.Has a) (hb : B.Has b) (hs : S.Has s) (ht : T.Has (fsub s a))
    (e : fadd a b = s) : (sumError A B S T).Has (fsub b (fsub s a)) := by
  subst e
  unfold sumError on
  split
  · rename_i ea
    split
    · rename_i eb
      split
      · rename_i es
        split
        · rename_i et
          have fa := (ha.inner ea).1
          have fb := (hb.inner eb).1
          have fs := (hs.inner es).1
          have ft := (ht.inner et).1
          have r := fsub_rounds fb ft
          have e := (fadd_rounds fa fb).wide hs es
          have g := (fsub_rounds fs fa).wide ht et
          exact about_has r (by omega) (by omega)
        · trivial
      · trivial
    · trivial
  · trivial

/-- `a - (s - (s - a))`, with the intervals of the two subtractions. -/
def backError (A S T U : Abs) : Abs :=
  on A fun _ _ => on S fun _ _ => on T fun t u => on U fun v w => about (wide t u + wide v w) 1

theorem backError_has (ha : A.Has a) (hs : S.Has s) (ht : T.Has (fsub s a))
    (hu : U.Has (fsub s (fsub s a))) : (backError A S T U).Has (fsub a (fsub s (fsub s a))) := by
  unfold backError on
  split
  · rename_i ea
    split
    · rename_i es
      split
      · rename_i et
        split
        · rename_i eu
          have fa := (ha.inner ea).1
          have fs := (hs.inner es).1
          have ft := (ht.inner et).1
          have fu := (hu.inner eu).1
          have r := fsub_rounds fa fu
          have e := (fsub_rounds fs fa).wide ht et
          have g := (fsub_rounds fs ft).wide hu eu
          exact about_has r (by omega) (by omega)
        · trivial
      · trivial
    · trivial
  · trivial

end AsIf.Machine.Range32
