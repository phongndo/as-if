import AsIf.Optimizations.NormalTail
import AsIf.Optimizations.PositiveSeries
import AsIf.Optimizations.RootWindow

/-!
Interval arithmetic for limits of nonnegative rational expressions.
Exponential nodes use the Euler sequence. Series nodes use finite
prefixes, and roots use dyadic floors. These definitions are
independent of the working precision in the checker. Subtraction
is truncated at zero. Inversion requires a strictly positive lower
bound. A failed check makes no claim about the result.
-/

namespace AsIf.ExpExpr
open ExpCut

def add (a b : Ratio) : Ratio := ⟨a.n*b.d + b.n*a.d, a.d*b.d⟩
def mul (a b : Ratio) : Ratio := ⟨a.n*b.n, a.d*b.d⟩
def sub (a b : Ratio) : Ratio := ⟨a.n*b.d - b.n*a.d, a.d*b.d⟩
def inv (a : Ratio) : Ratio := ⟨a.d,a.n⟩

theorem add_mono {a b c d : Ratio} (h : le a b) (g : le c d) :
    le (add a c) (add b d) := by
  unfold le add
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  have u := Nat.mul_le_mul_right (c.d*d.d) h
  have v := Nat.mul_le_mul_right (a.d*b.d) g
  rw [show a.n*c.d*(b.d*d.d) = a.n*b.d*(c.d*d.d) by ac_rfl,
    show c.n*a.d*(b.d*d.d) = c.n*d.d*(a.d*b.d) by ac_rfl,
    show b.n*d.d*(a.d*c.d) = b.n*a.d*(c.d*d.d) by ac_rfl,
    show d.n*b.d*(a.d*c.d) = d.n*c.d*(a.d*b.d) by ac_rfl]
  exact Nat.add_le_add u v

private theorem sub_mono {a b c d : Ratio} (h : le a b) (g : le d c) :
    le (sub a c) (sub b d) := by
  unfold le sub
  dsimp only
  rw [Nat.sub_mul, Nat.sub_mul]
  have u := Nat.mul_le_mul_right (c.d*d.d) h
  have v := Nat.mul_le_mul_right (a.d*b.d) g
  rw [show a.n*c.d*(b.d*d.d) = a.n*b.d*(c.d*d.d) by ac_rfl,
    show c.n*a.d*(b.d*d.d) = c.n*d.d*(a.d*b.d) by ac_rfl,
    show b.n*d.d*(a.d*c.d) = b.n*a.d*(c.d*d.d) by ac_rfl,
    show d.n*b.d*(a.d*c.d) = d.n*c.d*(a.d*b.d) by ac_rfl]
  omega

private theorem mul_mono {a b c d : Ratio} (h : le a b) (g : le c d) :
    le (mul a c) (mul b d) := by
  unfold le mul
  dsimp only
  rw [Nat.mul_mul_mul_comm a.n, Nat.mul_mul_mul_comm b.n]
  exact Nat.mul_le_mul h g

theorem inv_mono {a b : Ratio} (h : le a b) : le (inv b) (inv a) := by
  simp only [le, inv, Nat.mul_comm b.d, Nat.mul_comm a.d]
  exact h

structure Box where
  lo : Ratio
  hi : Ratio

structure Contains (b : Box) (x : Ratio) : Prop where
  l : 0 < b.lo.d
  u : 0 < b.hi.d
  p : 0 < x.d
  left : le b.lo x
  right : le x b.hi

def plus (a b : Box) : Box := ⟨add a.lo b.lo, add a.hi b.hi⟩
def times (a b : Box) : Box := ⟨mul a.lo b.lo, mul a.hi b.hi⟩
def minus (a b : Box) : Box := ⟨sub a.lo b.hi, sub a.hi b.lo⟩
def invert (a : Box) : Box := ⟨inv a.hi, inv a.lo⟩

theorem positive {a b : Ratio} (h : le a b) (ha : 0 < a.n) (hb : 0 < b.d) :
    0 < b.n := by
  have hx : 0 < b.n * a.d := Nat.lt_of_lt_of_le (Nat.mul_pos ha hb) h
  exact Nat.pos_of_mul_pos_right hx

variable {a b : Box} {x y : Ratio}
theorem Contains.plus (h : Contains a x) (g : Contains b y) : Contains (plus a b) (add x y) :=
  ⟨Nat.mul_pos h.l g.l, Nat.mul_pos h.u g.u, Nat.mul_pos h.p g.p,
    add_mono h.left g.left, add_mono h.right g.right⟩
theorem Contains.times (h : Contains a x) (g : Contains b y) : Contains (times a b) (mul x y) :=
  ⟨Nat.mul_pos h.l g.l, Nat.mul_pos h.u g.u, Nat.mul_pos h.p g.p,
    mul_mono h.left g.left, mul_mono h.right g.right⟩
theorem Contains.minus (h : Contains a x) (g : Contains b y) : Contains (minus a b) (sub x y) :=
  ⟨Nat.mul_pos h.l g.u, Nat.mul_pos h.u g.l, Nat.mul_pos h.p g.p,
    sub_mono h.left g.right, sub_mono h.right g.left⟩
theorem Contains.invert (h : Contains a x) (hp : 0 < a.lo.n) : Contains (invert a) (inv x) :=
  let hx := positive h.left hp h.p
  ⟨positive h.right hx h.u, hp, hx, inv_mono h.right, inv_mono h.left⟩

def window (B k p q : Nat) : Option Box :=
  let lo := DyadicPower.estimate false B (scale q k + p) (scale q k) k
  let hi := DyadicPower.estimate true B (scale q k) (scale q k - p) k
  if 0 < q ∧ p < scale q k ∧ lo.shift ≤ 1024 ∧ hi.shift ≤ 1024 then
    some ⟨⟨lo.raw,B⟩, ⟨hi.raw,B⟩⟩
  else none

theorem window_sound {B k p q j : Nat} (hB : 0 < B) (h : window B k p q = some a) (hj : k ≤ j) :
    Contains a (lower p q j) := by
  simp only [window] at h
  split at h
  · rename_i ok
    cases h
    have hd : 0 < scale q k := Nat.mul_pos ok.1 (Nat.pow_pos (by decide))
    refine ⟨hB, hB, lower_pos ok.1 _ _, ?_, ?_⟩
    · exact chain (lower_pos ok.1 p k) (DyadicPower.lower hB hd _) (lower_mono _ ok.1 hj)
    · exact chain (upper_pos ok.2.1) (enclosure ok.1 ok.2.1 j)
        (DyadicPower.upper hB (Nat.sub_pos_of_lt ok.2.1) _)
  · contradiction

inductive Expr where
  | rat (p q : Nat)
  | exp (p q : Nat)
  | series (s : PositiveSeries.Series)
  | fraction (p q : Nat)
  | root (a : Expr)
  | plus (a b : Expr)
  | times (a b : Expr)
  | minus (a b : Expr)
  | inverse (a : Expr)

def eval (j : Nat) : Expr → Ratio
  | .rat p q => ⟨p,q⟩
  | .exp p q => lower p q j
  | .series s => PositiveSeries.partialSum s 0 j
  | .fraction p q => NormalTail.convergent p q 0 j
  | .root x => RootWindow.floor j (eval j x)
  | .plus a b => add (eval j a) (eval j b)
  | .times a b => mul (eval j a) (eval j b)
  | .minus a b => sub (eval j a) (eval j b)
  | .inverse a => inv (eval j a)

def bounds (B k : Nat) : Expr → Option Box
  | .rat p q => if 0 < q then some ⟨⟨p,q⟩, ⟨p,q⟩⟩ else none
  | .exp p q => window B k p q
  | .fraction p q =>
    let v := NormalTail.ends p q 0 k
    if 0 < q then some ⟨v.1,v.2⟩ else none
  | .series s =>
    let v := PositiveSeries.interval s B 0 k
    if s.check k then some ⟨⟨v.1,B⟩,⟨v.2,B⟩⟩ else none
  | .root x =>
    (bounds B k x).bind fun w => some ⟨RootWindow.floor k w.lo,RootWindow.ceiling k w.hi⟩
  | .plus a b =>
    (bounds B k a).bind fun x => (bounds B k b).bind fun y => some (plus x y)
  | .times a b =>
    (bounds B k a).bind fun x => (bounds B k b).bind fun y => some (times x y)
  | .minus a b =>
    (bounds B k a).bind fun x => (bounds B k b).bind fun y => some (minus x y)
  | .inverse a =>
    (bounds B k a).bind fun x =>
    if 0 < x.lo.n then some (invert x) else none

theorem sound {B k j : Nat} (hB : 0 < B) (hj : k ≤ j) {e : Expr} (h : bounds B k e = some a) :
    Contains a (eval j e) := by
  induction e generalizing a with
  | rat p q =>
    simp only [bounds] at h
    split at h
    · rename_i hq
      cases h
      exact ⟨hq, hq, hq, Nat.le_refl _, Nat.le_refl _⟩
    · contradiction
  | exp p q => exact window_sound hB h hj
  | fraction p q =>
    simp only [bounds] at h
    split at h
    · rename_i hq
      cases h
      obtain ⟨hl,hu,lo,hi⟩ := NormalTail.enclosure hq p 0 hj
      exact ⟨hl,hu,(NormalTail.valid hq p 0 j).1,lo,hi⟩
    · contradiction
  | series s =>
    simp only [bounds] at h
    split at h
    · rename_i hk
      cases h
      obtain ⟨hd,hl,hu⟩ := PositiveSeries.enclosure hk (i := 0) (by omega) hj B
      exact ⟨hB,hB,hd,hl,hu⟩
    · contradiction
  | root x ih =>
    simp only [bounds, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨w,hw,rfl⟩ := h
    have c := ih hw
    obtain ⟨lo,hi⟩ := RootWindow.enclose c.l c.u c.p c.left c.right hj
    exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),Nat.pow_pos (by decide),lo,hi⟩
  | plus x y ih ig | times x y ih ig | minus x y ih ig =>
    simp only [bounds, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    first
    | exact (ih ha).plus (ig hb)
    | exact (ih ha).times (ig hb)
    | exact (ih ha).minus (ig hb)
  | inverse x ih =>
    simp only [bounds, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    split at h
    · rename_i hp
      cases h
      exact (ih hb).invert hp
    · contradiction

/-- An open interval (u,v) separates all sufficiently late terms of
the two sequences. In particular they cannot converge to the same limit. -/
def separated (x y : Expr) :=
  ∃ (u v : Ratio) (k : Nat), 0 < u.d ∧ 0 < v.d ∧ lt u v ∧
    ∀ j ≥ k, 0 < (eval j x).d ∧ 0 < (eval j y).d ∧ le (eval j x) u ∧ le v (eval j y)

theorem asymm {x y : Expr} (h : separated x y) : ¬ separated y x := by
  obtain ⟨u, v, k, _, _, uv, early⟩ := h
  rintro ⟨a, b, l, _, _, ab, late⟩
  obtain ⟨px, py, xu, vy⟩ := early (max k l) (Nat.le_max_left _ _)
  obtain ⟨_, _, ya, bx⟩ := late (max k l) (Nat.le_max_right _ _)
  exact Nat.lt_asymm (lt_chain py (chain_lt px xu uv) vy) (lt_chain px (chain_lt py ya ab) bx)

/-- Change the compared threshold, keeping the separating gap. -/
theorem bigger {x y z : Expr} (h : separated x y)
    (g : ∀ j, 0 < (eval j z).d ∧ le (eval j y) (eval j z)) : separated x z := by
  obtain ⟨u,v,k,hu,hv,uv,w⟩ := h
  refine ⟨u,v,k,hu,hv,uv, fun j hj => ?_⟩
  obtain ⟨px,py,xu,vy⟩ := w j hj
  exact ⟨px, (g j).1, xu, chain py vy (g j).2⟩

theorem smaller {x y z : Expr} (h : separated y z)
    (g : ∀ j, 0 < (eval j x).d ∧ le (eval j x) (eval j y)) : separated x z := by
  obtain ⟨u,v,k,hu,hv,uv,w⟩ := h
  refine ⟨u,v,k,hu,hv,uv, fun j hj => ?_⟩
  obtain ⟨py,pz,yu,vz⟩ := w j hj
  exact ⟨(g j).1, pz, chain py (g j).2 yu, vz⟩

def check (B k : Nat) (x y : Expr) : Bool :=
  match bounds B k x, bounds B k y with
  | some a, some b => decide (a.hi.n * b.lo.d < b.lo.n * a.hi.d)
  | _, _ => false

theorem checked {B k : Nat} {x y : Expr} (hB : 0 < B) (h : check B k x y) :
    separated x y := by
  unfold check at h
  split at h
  · rename_i a b ha hb
    have hv := of_decide_eq_true h
    refine ⟨a.hi,b.lo,k,(sound hB (Nat.le_refl k) ha).u,
      (sound hB (Nat.le_refl k) hb).l, hv, fun j hj => ?_⟩
    have hx := sound hB hj ha
    have hy := sound hB hj hb
    exact ⟨hx.p,hy.p,hx.right,hy.left⟩
  · contradiction

end AsIf.ExpExpr
