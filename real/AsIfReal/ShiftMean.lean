import AsIfReal.ShiftLayer

/-!
Three optimal merged-verdict strategies. Test prerequisites first when
there is enough worst-case budget. Otherwise spend an extra question on
some shallow branches to save one on the deepest branches.

These trees do not depend on a search result. The proof computes their
pointwise costs before summing them under the uniform policy prior.
-/

namespace AsIfReal.ShiftMean

open ShiftLayer ShiftQuestions
open GuardMean (answer cost)

inductive Budget where
  | eleven | twelve | thirteen
  deriving DecidableEq, Fintype

def cap : Budget → Nat
  | .eleven => 11
  | .twelve => 12
  | .thirteen => 13

def small (x : Word) : Small :=
  if x .cube then
    some (x .sub, x .positive, x .pair, if x .normal then some (x .negative) else none)
  else none

def large (x : Word) : Large :=
  if x .large then
    some (x .high, if x .window then some (if x .trig then some (x .odd) else none) else none)
  else none

def observation (x : Word) : View :=
  (small x, large x, fun k => if k then x .sinc else x .zero)

theorem agrees (x : Word) (q : Query) :
    read q (observation x) = GuardMean.passes atoms q x := by
  rw [Bool.eq_iff_iff]
  cases q <;>
    simp [ShiftQuestions.read, passes, mask, policy, observation, small, large, GuardMean.passes, atoms] <;>
    split_ifs <;> simp_all
  exact and_comm

private def ask (q : Query) (k : Bool → Tree) : Tree := .ask () q k

private def flags (k : Small → Tree) (tail : Option Bool) : Tree :=
  ask .sub fun s => ask .positive fun p => ask .pair fun r => k (some (s,p,r,tail))

/-- The normal question combines 43 and 90. Asking it first spends a
second question when 43 is checked but saves one if both are waived. -/
def first (balance : Bool) (k : Small → Tree) : Tree :=
  if balance then
    ask .normal fun n =>
      if n then ask .negative fun m => flags k (some m)
      else ask .cube fun c => if c then flags k none else k none
  else
    ask .cube fun c =>
      if c then ask .normal fun n =>
        if n then ask .negative fun m => flags k (some m) else flags k none
      else k none

private def finish (a : Small) (b : Large) : Tree :=
  ask .zero fun z => ask .sinc fun s => .done (a,b,fun k => if k then s else z)

/-- Only invoked after the large gate passes. The four possible prefix
lengths of 96,10,37 can be read in order or by binary search. -/
def tail (balance : Bool) (a : Small) : Tree :=
  ask .high fun h =>
    let last := ask .odd fun o => finish a (some (h,some (some o)))
    let early := finish a (some (h,none))
    let middle := finish a (some (h,some none))
    if balance then
      ask .trig fun t => if t then last else ask .window fun w => if w then middle else early
    else
      ask .window fun w => if w then ask .trig fun t => if t then last else middle else early

/-- At eleven, the answer about large magnitudes determines whether the
small tree needs balancing. At twelve, the small result determines whether
the large tree needs balancing. At thirteen, neither needs it. -/
def plan : Budget → Tree
  | .eleven => ask .large fun l =>
      if l then first true (fun a => tail a.isSome a)
      else first false (fun a => finish a none)
  | .twelve => first false fun a => ask .large fun l =>
      if l then tail ((a.bind fun z => z.2.2.2).isSome) a else finish a none
  | .thirteen => first false fun a => ask .large fun l =>
      if l then tail false a else finish a none

def firstCost (balance c n : Bool) :=
  if balance then (if c then 5 else 2)
  else (if c then 5 + n.toNat else 1)

-- Include both switches. The large gate has already been paid for.
def tailCost (balance w t : Bool) :=
  if balance then 5 else (if w then 5 + t.toNat else 4)

def length (b : Budget) (v : Control) : Nat :=
  let (c,n,l,w,t) := v
  let a := firstCost (match b with | .eleven => l | _ => false) c n
  let balance := match b with
    | .eleven => c
    | .twelve => c && n
    | .thirteen => false
  1 + a + (if l then tailCost balance w t else 2)

private theorem firstRun (b : Bool) (k : Small → Tree) (x : Word) :
    answer atoms (first b k) x = answer atoms (k (small x)) x ∧
    cost atoms (first b k) x =
      cost atoms (k (small x)) x + firstCost b (x .cube) (x .normal) := by
  cases b <;> cases c : x .cube <;> cases n : x .normal <;>
    simp [first, flags, firstCost, ask, GuardMean.answer_ask, GuardMean.cost_ask,
      GuardMean.passes, atoms, small, c, n, Nat.add_assoc]

private theorem endRun (a : Small) (b : Large) (x : Word) :
    answer atoms (finish a b) x = (a,b,fun k => if k then x .sinc else x .zero) ∧
    cost atoms (finish a b) x = 2 := by
  simp [finish, ask, GuardMean.cost_ask, GuardMean.passes, atoms,
    GuardMean.answer, AsIf.Observation.Protocol.run]

private theorem tailRun (b : Bool) (a : Small) (x : Word) (hl : x .large = true) :
    answer atoms (tail b a) x = (a,large x,fun k => if k then x .sinc else x .zero) ∧
    cost atoms (tail b a) x = tailCost b (x .window) (x .trig) := by
  cases b <;> cases w : x .window <;> cases t : x .trig <;>
    simp [tail, tailCost, ask, GuardMean.answer_ask, GuardMean.cost_ask,
      GuardMean.passes, atoms, large, hl, w, t, (endRun _ _ _).1, (endRun _ _ _).2]

theorem run (b : Budget) (x : Word) :
    answer atoms (plan b) x = observation x ∧
    cost atoms (plan b) x = length b (selectBits x) := by
  have cube : (small x).isSome = x .cube := by
    cases h : x .cube <;> simp [small, h]
  have normal : ((small x).bind fun z => z.2.2.2).isSome = (x .cube && x .normal) := by
    cases c : x .cube <;> cases n : x .normal <;> simp [small, c, n]
  cases b <;> cases l : x .large
  all_goals
    simp [plan, ask, GuardMean.answer_ask, GuardMean.cost_ask, GuardMean.passes,
      atoms, l, cube, normal, (firstRun _ _ _).1, (firstRun _ _ _).2,
      (endRun _ _ _).1, (endRun _ _ _).2, observation, length, selectBits]
  all_goals first
    | solve | simp [large, l]; omega
    | simp [(tailRun _ _ _ l).1, (tailRun _ _ _ l).2]; omega

theorem identifies (b : Budget) : Identifies (plan b) := by
  intro x y eq q
  rw [(run b x).1, (run b y).1] at eq
  rw [← agrees, ← agrees, eq]

theorem capped (b : Budget) (x : Word) : cost atoms (plan b) x ≤ cap b := by
  have finite : ∀ d : Budget, ∀ v : Control, length d v ≤ cap d := by decide +kernel
  rw [(run b x).2]
  exact finite _ _

theorem attained (b : Budget) : total (cost atoms (plan b)) = price (cap b) := by
  have finite : ∀ d : Budget, smallSum (length d) = price (cap d) := by decide +kernel
  rw [show cost atoms (plan b) = fun x => length b (selectBits x) from
    funext fun x => (run b x).2, sum_five, finite]

theorem optimal {Y : Type} (b : Budget) (t : GuardMean.Tree Query Y) (ok : Identifies t)
    (depth : ∀ x, cost atoms t x ≤ cap b) :
    total (cost atoms (plan b)) ≤ total (cost atoms t) :=
  (attained b).trans_le (mean_lower t ok _ depth)

end AsIfReal.ShiftMean
