/-!
Correlation of all pairs of columns, with the means and sums of squares shared,
and with several pairs side by side.

The pair loop of pandas (`nancorr`) runs five serial chains over the rows that
both columns have. The operations are any functions, so the results hold for
rounded arithmetic, in every rounding mode, and for overflow. The masked lanes
need eight facts about zeros and finite values, which are hypotheses here.
`SharedCorrWords.lean` proves them for a model of binary64 words.

The model does not cover the compiled code, the grouping of columns by their
missing rows, the clipping or the final quotient.
-/

namespace AsIf.Optimizations.SharedCorr

variable {α : Type}

structure Ops (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  /-- `1. / n` as rounded -/
  inv : Nat → α
  zero : α

/-- The state of a pair: means, sums of squares, sum of products -/
structure Pair (α : Type) where
  mx : α
  my : α
  sx : α
  sy : α
  c : α

def start (o : Ops α) : Pair α := ⟨o.zero, o.zero, o.zero, o.zero, o.zero⟩

/-- One row of the pair loop. `n` counts this row too. -/
def step (o : Ops α) (n : Nat) (s : Pair α) (x y : α) : Pair α :=
  let dx := o.sub x s.mx
  let dy := o.sub y s.my
  let mx := o.add s.mx (o.mul (o.inv n) dx)
  let my := o.add s.my (o.mul (o.inv n) dy)
  { mx := mx
    my := my
    sx := o.add s.sx (o.mul (o.sub x mx) dx)
    sy := o.add s.sy (o.mul (o.sub y my) dy)
    c := o.add s.c (o.mul (o.sub x mx) dy) }

def run (o : Ops α) (x y : Nat → α) : Nat → Pair α
  | 0 => start o
  | n + 1 => step o (n + 1) (run o x y n) (x n) (y n)

/-! ### Pairs with the same rows -/

/-- The mean chain of one column -/
def mean (o : Ops α) (x : Nat → α) : Nat → α
  | 0 => o.zero
  | n + 1 => o.add (mean o x n) (o.mul (o.inv (n + 1)) (o.sub (x n) (mean o x n)))

/-- The distance of row `n` from the mean before it, and from the mean after it -/
def early (o : Ops α) (x : Nat → α) (n : Nat) : α := o.sub (x n) (mean o x n)
def late (o : Ops α) (x : Nat → α) (n : Nat) : α := o.sub (x n) (mean o x (n + 1))

/-- A sum of products in the order of the rows -/
def cross (o : Ops α) (u v : Nat → α) : Nat → α
  | 0 => o.zero
  | n + 1 => o.add (cross o u v n) (o.mul (u n) (v n))

/-- Each column needs one mean and one sum of squares, whatever the other column is. -/
theorem run_eq_columns (o : Ops α) (x y : Nat → α) (n : Nat) :
    run o x y n =
      ⟨mean o x n, mean o y n, cross o (late o x) (early o x) n,
        cross o (late o y) (early o y) n, cross o (late o x) (early o y) n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run, ih, step, cross, mean, late, early]

/-- The rows of a block may be added to all pairs before the next block starts. -/
def crossFrom (o : Ops α) (u v : Nat → α) (c : α) (first : Nat) : Nat → α
  | 0 => c
  | n + 1 => o.add (crossFrom o u v c first n) (o.mul (u (first + n)) (v (first + n)))

theorem cross_blocks (o : Ops α) (u v : Nat → α) (a b : Nat) :
    cross o u v (a + b) = crossFrom o u v (cross o u v a) a b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, cross, crossFrom, ih]

/-! ### Pairs with different rows, side by side -/

/-- The pair loop skips the rows that miss in either column. -/
def runMasked (o : Ops α) (x y : Nat → α) (both : Nat → Bool) : Nat → Nat × Pair α
  | 0 => (0, start o)
  | n + 1 =>
    let s := runMasked o x y both n
    if both n then (s.1 + 1, step o (s.1 + 1) s.2 (x n) (y n)) else s

def count (both : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if both n then count both n + 1 else count both n

/-- Skipping rows is the same as first collecting the valid ones: `row k` is the
valid row number `k`. So `run_eq_columns` covers columns that miss the same rows. -/
theorem runMasked_eq_run (o : Ops α) (x y : Nat → α) (both : Nat → Bool) (row : Nat → Nat)
    (n : Nat) (hrow : ∀ i < n, both i = true → row (count both i) = i) :
    runMasked o x y both n =
      (count both n, run o (fun k => x (row k)) (fun k => y (row k)) (count both n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih := ih fun i hi => hrow i (by omega)
    by_cases h : both n = true
    · simp [runMasked, count, h, ih, run, hrow n (by omega) h]
    · simp [runMasked, count, h, ih]

/-- A lane: every row takes the step, with both distances multiplied by `ok`,
which is one or zero. -/
def laneStep (o : Ops α) (n : Nat) (s : Pair α) (x y ok : α) : Pair α :=
  let dx := o.mul (o.sub x s.mx) ok
  let dy := o.mul (o.sub y s.my) ok
  let mx := o.add s.mx (o.mul (o.inv n) dx)
  let my := o.add s.my (o.mul (o.inv n) dy)
  { mx := mx
    my := my
    sx := o.add s.sx (o.mul (o.sub x mx) dx)
    sy := o.add s.sy (o.mul (o.sub y my) dy)
    c := o.add s.c (o.mul (o.sub x mx) dy) }

def lane (o : Ops α) (one : α) (x y : Nat → α) (both : Nat → Bool) : Nat → Nat × Pair α
  | 0 => (0, start o)
  | n + 1 =>
    let s := lane o one x y both n
    let k := if both n then s.1 + 1 else s.1
    (k, laneStep o k s.2 (x n) (y n) (if both n then one else o.zero))

/-- What a lane needs from the arithmetic. For IEEE formats that round to nearest,
`Fin` is "finite", `Small` is "+0 or -0", and `Up` is "not -0". -/
structure Zeros (o : Ops α) (one : α) (Fin Small Up : α → Prop) : Prop where
  mul_one : ∀ a, Fin a → o.mul a one = a
  mul_zero : ∀ a, Fin a → Small (o.mul a o.zero)
  mul_small : ∀ a b, Fin a → Small b → Small (o.mul a b)
  /-- Only for a finite `a`: a signaling NaN plus zero is another word. -/
  add_small : ∀ a b, Fin a → Up a → Small b → o.add a b = a
  up_zero : Up o.zero
  up_add : ∀ a b, Up a → Up (o.add a b)
  fin_add : ∀ a b, Fin (o.add a b) → Fin a ∧ Fin b
  fin_mul : ∀ a b, Fin (o.mul a b) → Fin a ∧ Fin b

def All (P : α → Prop) (s : Pair α) : Prop := P s.mx ∧ P s.my ∧ P s.sx ∧ P s.sy ∧ P s.c

/-- A lane whose last state is finite has the state of the pair loop. The code
tests this and sends the other pairs through the pair loop. -/
theorem lane_eq_runMasked {o : Ops α} {one : α} {Fin Small Up : α → Prop}
    (h : Zeros o one Fin Small Up) (x y : Nat → α) (both : Nat → Bool) (n : Nat)
    (hfin : All Fin (lane o one x y both n).2) :
    lane o one x y both n = runMasked o x y both n ∧ All Up (lane o one x y both n).2 := by
  induction n with
  | zero => exact ⟨rfl, h.up_zero, h.up_zero, h.up_zero, h.up_zero, h.up_zero⟩
  | succ n ih =>
    obtain ⟨f1, f2, f3, f4, f5⟩ := hfin
    simp only [lane, laneStep] at f1 f2 f3 f4 f5
    obtain ⟨f1, g1⟩ := h.fin_add _ _ f1
    obtain ⟨f2, g2⟩ := h.fin_add _ _ f2
    obtain ⟨f3, g3⟩ := h.fin_add _ _ f3
    obtain ⟨f4, g4⟩ := h.fin_add _ _ f4
    obtain ⟨f5, g5⟩ := h.fin_add _ _ f5
    obtain ⟨r1, g1⟩ := h.fin_mul _ _ g1
    obtain ⟨r2, g2⟩ := h.fin_mul _ _ g2
    obtain ⟨g1, -⟩ := h.fin_mul _ _ g1
    obtain ⟨g2, -⟩ := h.fin_mul _ _ g2
    obtain ⟨g3, -⟩ := h.fin_mul _ _ g3
    obtain ⟨g4, -⟩ := h.fin_mul _ _ g4
    obtain ⟨g5, -⟩ := h.fin_mul _ _ g5
    obtain ⟨ih, u1, u2, u3, u4, u5⟩ := ih ⟨f1, f2, f3, f4, f5⟩
    refine ⟨?_, by
      simp only [All, lane, laneStep]
      exact ⟨h.up_add _ _ u1, h.up_add _ _ u2, h.up_add _ _ u3, h.up_add _ _ u4,
        h.up_add _ _ u5⟩⟩
    rw [runMasked, ← ih]
    cases hb : both n
    · simp only [hb, Bool.false_eq_true, ite_false] at g3 g4 g5 r1 r2
      have dx := h.mul_zero _ g1
      have dy := h.mul_zero _ g2
      have mx := h.add_small _ _ f1 u1 (h.mul_small _ _ r1 dx)
      have my := h.add_small _ _ f2 u2 (h.mul_small _ _ r2 dy)
      rw [mx] at g3 g5
      rw [my] at g4
      simp only [lane, laneStep, hb, Bool.false_eq_true, ite_false, mx, my,
        h.add_small _ _ f3 u3 (h.mul_small _ _ g3 dx), h.add_small _ _ f4 u4 (h.mul_small _ _ g4 dy),
        h.add_small _ _ f5 u5 (h.mul_small _ _ g5 dy)]
    · simp only [lane, laneStep, step, hb, ite_true, h.mul_one _ g1, h.mul_one _ g2]

end AsIf.Optimizations.SharedCorr
