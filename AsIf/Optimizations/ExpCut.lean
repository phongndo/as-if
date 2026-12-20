import AsIf.Optimizations.DyadicPower

/-!
Rational cuts for the natural exponential of p/q ≥ 0. Use Euler's
limit definition, i.e. the supremum of (1 + p/(q·2^j))^(2^j).
A strict upper certificate must separate *every* approximant by a
common positive margin, not merely one late term of the sequence.

All fractions are unnormalized. Comparisons below cross-multiply.
-/

namespace AsIf.ExpCut

structure Ratio where
  n : Nat
  d : Nat

def le (a b : Ratio) := a.n * b.d ≤ b.n * a.d
def lt (a b : Ratio) := a.n * b.d < b.n * a.d

private theorem chain {a b c : Ratio} (hb : 0 < b.d) (h : le a b) (g : le b c) :
    le a c := by
  have one := Nat.mul_le_mul_right c.d h
  have two := Nat.mul_le_mul_right a.d g
  rw [Nat.mul_right_comm b.n] at two
  have both := Nat.le_trans one two
  rw [Nat.mul_right_comm a.n, Nat.mul_right_comm c.n] at both
  exact Nat.le_of_mul_le_mul_right both hb

private theorem chain_lt {a b c : Ratio} (ha : 0 < a.d) (h : le a b) (g : lt b c) :
    lt a c := by
  have one := Nat.mul_le_mul_right c.d h
  have two := Nat.mul_lt_mul_of_pos_right g ha
  rw [Nat.mul_right_comm b.n] at two
  have both := Nat.lt_of_le_of_lt one two
  rw [Nat.mul_right_comm a.n, Nat.mul_right_comm c.n] at both
  exact Nat.lt_of_mul_lt_mul_right both

private theorem lt_chain {a b c : Ratio} (hc : 0 < c.d) (h : lt a b) (g : le b c) :
    lt a c := by
  have one := Nat.mul_lt_mul_of_pos_right h hc
  have two := Nat.mul_le_mul_right a.d g
  rw [Nat.mul_right_comm b.n] at two
  have both := Nat.lt_of_lt_of_le one two
  rw [Nat.mul_right_comm a.n, Nat.mul_right_comm c.n] at both
  exact Nat.lt_of_mul_lt_mul_right both

def scale (q k : Nat) := q * 2^k
def lower (p q k : Nat) : Ratio :=
  ⟨(scale q k + p)^(2^k), (scale q k)^(2^k)⟩
def upper (p q k : Nat) : Ratio :=
  ⟨(scale q k)^(2^k), (scale q k - p)^(2^k)⟩

private theorem scale_succ (q k : Nat) : scale q (k+1) = 2 * scale q k := by
  unfold scale
  rw [Nat.pow_succ]
  ac_rfl

private theorem scale_mono (q : Nat) {j k : Nat} (h : j ≤ k) : scale q j ≤ scale q k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

theorem lower_pos {q : Nat} (h : 0 < q) (p k : Nat) : 0 < (lower p q k).d :=
  Nat.pow_pos (Nat.mul_pos h (Nat.pow_pos (by decide)))

theorem upper_pos {p q k : Nat} (h : p < scale q k) : 0 < (upper p q k).d :=
  Nat.pow_pos (Nat.sub_pos_of_lt h)

private theorem lower_step (p q k : Nat) : le (lower p q k) (lower p q (k+1)) := by
  have poly (d p : Nat) : (d+p)*(2*d)^2 ≤ (2*d+p)^2*d := by
    rw [show (2*d+p)^2*d = (d+p)*(2*d)^2 + p^2*d by grind]
    exact Nat.le_add_right _ _
  simp only [le, lower, scale_succ, show 2^(k+1) = 2*2^k from Nat.pow_succ', Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (poly _ _) _

private theorem upper_step {p q k : Nat} (h : p < scale q k) :
    le (upper p q (k+1)) (upper p q k) := by
  have poly (d p : Nat) (hp : p ≤ d) : (2*d)^2*(d-p) ≤ d*(2*d-p)^2 := by
    have ht : 2*d-p = (d-p)*2 + p := by omega
    have hm : (d-p)+p = d := Nat.sub_add_cancel hp
    rw [show d*(2*d-p)^2 = (2*d)^2*(d-p) + p^2*d by grind]
    exact Nat.le_add_right _ _
  simp only [le, upper, scale_succ, show 2^(k+1) = 2*2^k from Nat.pow_succ', Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (poly _ _ (Nat.le_of_lt h)) _

private theorem bracket {p q k : Nat} (h : p < scale q k) :
    le (lower p q k) (upper p q k) := by
  have poly (d p : Nat) (hp : p ≤ d) : (d+p)*(d-p) ≤ d*d := by
    have hm : (d-p)+p = d := Nat.sub_add_cancel hp
    rw [show d*d = (d+p)*(d-p) + p*p by grind]
    exact Nat.le_add_right _ _
  simp only [le, lower, upper, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left (poly _ _ (Nat.le_of_lt h)) _

theorem lower_mono (p : Nat) {q i j : Nat} (hq : 0 < q) (h : i ≤ j) :
    le (lower p q i) (lower p q j) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih => exact chain (lower_pos hq _ _) ih (lower_step ..)

theorem upper_anti {p q i j : Nat} (hp : p < scale q i) (h : i ≤ j) :
    le (upper p q j) (upper p q i) := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    have hx := Nat.lt_of_lt_of_le hp (scale_mono q h)
    exact chain (upper_pos hx) (upper_step hx) ih

theorem enclosure {p q k : Nat} (hq : 0 < q) (h : p < scale q k) (j : Nat) :
    le (lower p q j) (upper p q k) := by
  rcases Nat.le_total j k with hj | hj
  · exact chain (lower_pos hq p k) (lower_mono p hq hj) (bracket h)
  · have hx := Nat.lt_of_lt_of_le h (scale_mono q hj)
    exact chain (upper_pos hx) (bracket hx) (upper_anti h hj)

/-- Strict comparisons with the supremum, expressed entirely on rationals. -/
def expGt (p q : Nat) (x : Ratio) := ∃ j, lt x (lower p q j)
def expLt (p q : Nat) (x : Ratio) :=
  ∃ u, 0 < u.d ∧ lt u x ∧ ∀ j, le (lower p q j) u

theorem disjoint {p q : Nat} {x : Ratio} (hq : 0 < q) (h : expLt p q x) :
    ¬ expGt p q x := by
  rintro ⟨j, lo⟩
  obtain ⟨_, _, hi, all⟩ := h
  exact Nat.lt_asymm lo (chain_lt (lower_pos hq p j) (all j) hi)

private theorem arg_mono {p r : Nat} (h : p ≤ r) (q j : Nat) :
    le (lower p q j) (lower r q j) :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_left h _) _)

theorem expGt_mono {p r q : Nat} {x : Ratio} (hq : 0 < q) (h : p ≤ r) (hx : expGt p q x) :
    expGt r q x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, lt_chain (lower_pos hq _ _) hk (arg_mono h q k)⟩

theorem expLt_anti {p r q : Nat} {x : Ratio} (hq : 0 < q) (h : p ≤ r) (hx : expLt r q x) :
    expLt p q x := by
  obtain ⟨u, hu, lt, all⟩ := hx
  exact ⟨u, hu, lt, fun j => chain (lower_pos hq _ _) (arg_mono h q j) (all j)⟩

/-- The shift guard bounds the cost of evaluating an attempted certificate. -/
def gtCheck (B k p q : Nat) (x : Ratio) : Bool :=
  let v := DyadicPower.estimate false B (scale q k + p) (scale q k) k
  decide (v.shift ≤ 1024) && decide (x.n * B < v.raw * x.d)

def ltCheck (B k p q : Nat) (x : Ratio) : Bool :=
  let v := DyadicPower.estimate true B (scale q k) (scale q k - p) k
  decide (p < scale q k) && decide (v.shift ≤ 1024) && decide (v.raw * x.d < x.n * B)

theorem gt_sound {B k p q : Nat} {x : Ratio} (hB : 0 < B) (hq : 0 < q)
    (h : gtCheck B k p q x) : expGt p q x := by
  simp only [gtCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : 0 < scale q k := Nat.mul_pos hq (Nat.pow_pos (by decide))
  have hb := Nat.mul_le_mul_right x.d
    (DyadicPower.lower (a := scale q k + p) hB hd k)
  have hl := Nat.mul_lt_mul_of_pos_right h.2 (Nat.pow_pos (n := 2^k) hd)
  rw [Nat.mul_right_comm _ x.d] at hl
  have both := Nat.lt_of_lt_of_le hl hb
  rw [Nat.mul_right_comm x.n B, Nat.mul_right_comm _ B] at both
  exact ⟨k, Nat.lt_of_mul_lt_mul_right both⟩

theorem lt_sound {B k p q : Nat} {x : Ratio} (hB : 0 < B) (hq : 0 < q)
    (h : ltCheck B k p q x) : expLt p q x := by
  simp only [ltCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd := Nat.sub_pos_of_lt h.1.1
  have hb := Nat.mul_le_mul_right x.d
    (DyadicPower.upper (a := scale q k) hB hd k)
  have hl := Nat.mul_lt_mul_of_pos_right h.2 (Nat.pow_pos (n := 2^k) hd)
  rw [Nat.mul_right_comm _ x.d] at hl
  have both := Nat.lt_of_le_of_lt hb hl
  rw [Nat.mul_right_comm _ B, Nat.mul_right_comm x.n B] at both
  exact ⟨upper p q k, upper_pos h.1.1, Nat.lt_of_mul_lt_mul_right both, enclosure hq h.1.1⟩

end AsIf.ExpCut
