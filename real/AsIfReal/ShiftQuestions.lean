import AsIfReal.GuardDecision
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.SplitIfs

/-!
The exact adaptive cost of the merged verdicts in the shift study.

A question is the union of all failure masks for one word. The list is
checked against the archive in tests/oracle/shift_questions.py. The proof
here starts at that list. It has no hypothesis about the frequency of a
mask or the success of any compiled C call.
-/

namespace AsIfReal.ShiftQuestions

open AsIf.Observation GuardDecision

inductive Query where
  | empty | cube | zero | sub | normal | large | high | window | trig | trigHigh
  | odd | oddHigh | sinc | sincCube | sincWindow | sincTrig | sincHigh
  | positive | negative | pair | pairNormal
  deriving DecidableEq

def mask : Query → List Nat
  | .empty => []
  | .cube => [43]
  | .zero => [87]
  | .sub => [43,88]
  | .normal => [43,90]
  | .large => [85,101]
  | .high => [11,85,101]
  | .window => [85,96,101]
  | .trig => [10,85,96,101]
  | .trigHigh => [10,11,85,96,101]
  | .odd => [10,37,85,96,101]
  | .oddHigh => [10,11,37,85,96,101]
  | .sinc => [124]
  | .sincCube => [43,124]
  | .sincWindow => [85,96,101,124]
  | .sincTrig => [10,85,96,101,124]
  | .sincHigh => [10,11,85,96,101,124]
  | .positive => [43,149]
  | .negative => [43,90,153]
  | .pair => [43,160,171]
  | .pairNormal => [43,90,160,171]

/-- Order by the integer whose bits are the sites in the mask. -/
def queries : List Query :=
  [.empty, .cube, .zero, .sub, .normal, .large, .high, .window, .trig, .trigHigh,
   .odd, .oddHigh, .sinc, .sincCube, .sincWindow, .sincTrig, .sincHigh,
   .positive, .negative, .pair, .pairNormal]

theorem listed (q : Query) : q ∈ queries := by cases q <;> decide +kernel

/-- A site is waived when its original unsigned operation is retained. -/
def passes (w : Nat → Bool) (q : Query) : Bool := (mask q).all w

-- The first factor is rooted at the cube-root shift. If waived, three
-- independent bits and the three possible gamma/SELU outcomes remain.
abbrev Small := Option (Bool × Bool × Bool × Option Bool)

-- The second factor is rooted at simultaneous waivers of 85 and 101.
-- It has one independent bit and four possible prefix lengths on 96,10,37.
abbrev Large := Option (Bool × Option (Option Bool))
abbrev View := State Small Large Bool

def view (w : Nat → Bool) : View :=
  (if w 43 then
     some (w 88, w 149, w 160 && w 171, if w 90 then some (w 153) else none)
   else none,
   if w 85 && w 101 then
     some (w 11, if w 96 then some (if w 10 then some (w 37) else none) else none)
   else none,
   fun k => if k then w 124 else w 87)

/-- A canonical policy realizing each factor tuple. -/
def policy (s : View) (i : Nat) : Bool :=
  let a := s.1.getD (false, false, false, none)
  let b := s.2.1.getD (false, none)
  match i with
  | 43 => s.1.isSome
  | 88 => a.1
  | 149 => a.2.1
  | 160 | 171 => a.2.2.1
  | 90 => a.2.2.2.isSome
  | 153 => a.2.2.2.getD false
  | 85 | 101 => s.2.1.isSome
  | 11 => b.1
  | 96 => b.2.isSome
  | 10 => (b.2.getD none).isSome
  | 37 => (b.2.getD none).getD false
  | 87 => s.2.2 false
  | 124 => s.2.2 true
  | _ => false

theorem realized (s : View) : view (policy s) = s := by
  rcases s with ⟨a,b,z⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rcases a with _ | ⟨u,v,w,_ | t⟩ <;> simp [view, policy]
  · rcases b with _ | ⟨u,_ | (_ | t)⟩ <;> rfl
  · funext k
    cases k <;> rfl

def read (q : Query) (s : View) : Bool := passes (policy s) q

theorem preserves (w : Nat → Bool) (q : Query) :
    read q (view w) = passes w q := by
  cases q <;> simp [read, passes, mask, policy, view] <;>
    split_ifs <;> simp_all

theorem allowed : Allowed read := by
  intro q
  have left (p : Query) (h : ∀ s : View, read p s = read p (s.1,none,fun _ => false)) :
      ∃ f : Small → Bool, ∀ s : View, read p s = f s.1 :=
    ⟨fun a => read p (a,none,fun _ => false), h⟩
  have right (p : Query) (h : ∀ s : View, read p s = read p (none,s.2.1,fun _ => false)) :
      ∃ f : Large → Bool, ∀ s : View, read p s = f s.2.1 :=
    ⟨fun b => read p (none,b,fun _ => false), h⟩
  cases q
  all_goals first
    | exact Or.inl (left _ (fun _ => rfl))
    | exact Or.inr (Or.inl (right _ (fun _ => rfl)))
    | exact Or.inr (Or.inr ⟨false,fun _ h => by simpa [read, passes, mask, policy] using h⟩)
    | refine Or.inr (Or.inr ⟨true,?_⟩)
      intro s h
      simp [read, passes, mask, policy, h]

abbrev Tree := Protocol Unit Query Bool View

private def ask (q : Query) (k : Bool → Tree) : Tree := .ask () q k

private theorem value_ask (q : Query) (k : Bool → Tree) (s : View) :
    answer read (ask q k) s = answer read (k (read q s)) s := rfl

private theorem cost_ask (q : Query) (k : Bool → Tree) (s : View) :
    cost read (ask q k) s = cost read (k (read q s)) s + 1 := rfl

-- On the normal gamma branch the cube-root test already passed. Otherwise
-- check that root directly. Only one of these paths needs the negative SELU bit.
private def flags (k : Small → Tree) (t : Option Bool) : Tree :=
  ask .sub fun a => ask .positive fun b => ask .pair fun c => k (some (a,b,c,t))

private def smallTree (k : Small → Tree) : Tree :=
  ask .normal fun n =>
    if n then ask .negative fun v => flags k (some v)
    else ask .cube fun a => if a then flags k none else k none

-- Binary search on the four possible prefix lengths.
private def largeTree (k : Large → Tree) : Tree :=
  ask .large fun r =>
    if r then
      ask .high fun h => ask .trig fun t =>
        if t then ask .odd fun o => k (some (h,some (some o)))
        else ask .window fun w => k (some (h,if w then some none else none))
    else k none

private def switches (a : Small) (b : Large) : Tree :=
  ask .zero fun u => ask .sinc fun v => .done (a,b,fun k => if k then v else u)

def strategy : Tree := smallTree (fun a => largeTree (switches a))

private theorem small_cost (k : Small → Tree) (s : View) :
    answer read (smallTree k) s = answer read (k s.1) s ∧
    cost read (smallTree k) s ≤ cost read (k s.1) s + 5 := by
  rcases s with ⟨(_ | ⟨u,v,w,_ | t⟩),b,z⟩ <;>
    simp [smallTree, flags, value_ask, cost_ask, read, passes, mask, policy]

private theorem large_cost (k : Large → Tree) (s : View) :
    answer read (largeTree k) s = answer read (k s.2.1) s ∧
    cost read (largeTree k) s ≤ cost read (k s.2.1) s + 4 := by
  rcases s with ⟨a,(_ | ⟨u,_ | (_ | t)⟩),z⟩ <;>
    simp [largeTree, value_ask, cost_ask, read, passes, mask, policy]

private theorem switches_cost (s : View) :
    answer read (switches s.1 s.2.1) s = s ∧ cost read (switches s.1 s.2.1) s = 2 := by
  refine ⟨?_,rfl⟩
  change (s.1,s.2.1,fun b : Bool => if b then read .sinc s else read .zero s) = s
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k
  cases k <;> simp [read, passes, mask, policy]

/-- At most eleven questions suffice, chosen adaptively. -/
theorem upper (s : View) : answer read strategy s = s ∧ cost read strategy s ≤ 11 := by
  unfold strategy
  obtain ⟨first,ca⟩ := small_cost (fun a => largeTree (switches a)) s
  obtain ⟨second,cb⟩ := large_cost (switches s.1) s
  obtain ⟨last,cc⟩ := switches_cost s
  exact ⟨first.trans (second.trans last),by omega⟩

theorem factors : Fintype.card Small = 25 ∧ Fintype.card Large = 9 ∧
    Fintype.card Bool = 2 := by simp [Small, Large]

/-- Every strategy that determines every future verdict needs all
eleven calls on some policy with the two switches turned off. -/
theorem optimal {Y : Type} (t : Protocol Unit Query Bool Y)
    (ok : Sufficient (answer read t) (fun s => passes (policy s))) :
    ∃ a b, 11 ≤ cost read t (a,b,fun _ => false) := by
  apply eleven allowed _ factors.1 factors.2.1 factors.2.2
  intro s u same
  have agree : ∀ q, read q u = read q s := congrFun (ok s u same)
  have equal (p : Tree) : answer read p u = answer read p s := by
    induction p with
    | done => rfl
    | ask g q next ih =>
      cases g
      change answer read (next (read q u)) u = answer read (next (read q s)) s
      rw [agree]
      exact ih _
  exact (upper u).1.symm.trans ((equal strategy).trans (upper s).1)

end AsIfReal.ShiftQuestions
