import AsIf.Optimizations.Greedy

/-!
Move the ordered layer caches to another decoder. There is no last
score row in the snapshot. Given the ID to consume next, a reader
does not need that row. If it must choose the next ID itself, it needs
enough information to reproduce at least the previous decision.
-/

namespace AsIf.Causal.Retained

variable {X K R : Type}

def clear (net : Network X K) := net.map fun l => {l with cache := []}
def save (net : Network X K) := net.map Layer.cache

/-- Reject missing or extra layers. A restore replaces every cache,
including the old cache of a reader that has processed other inputs. -/
def restore : Network X K → List (List K) → Option (Network X K)
  | [], [] => some []
  | l::ls, k::ks => do
    let rest ← restore ls ks
    return {l with cache := k} :: rest
  | _, _ => none

theorem restored {u v : Network X K} (same : clear u = clear v) :
    restore v (save u) = some u := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp [clear] at same
  | cons l ls ih =>
    cases v with
    | nil => simp [clear] at same
    | cons r rs =>
      change ({l with cache := []} :: clear ls) = ({r with cache := []} :: clear rs) at same
      obtain ⟨head, tail⟩ := List.cons.inj same
      have e := congrArg (fun q : Layer X K => {q with cache := l.cache}) head
      change l = {r with cache := l.cache} at e
      change restore (r::rs) (l.cache::save ls) = _
      rw [restore, ih tail]
      exact congrArg (fun q => some (q::ls)) e.symm

theorem equal {u v : Network X K} (same : clear u = clear v) (data : save u = save v) :
    u = v := by
  have eq := restored same
  rw [data, restored (rfl : clear v = clear v)] at eq
  exact (Option.some.inj eq).symm

theorem clear_batch (net : Network X K) (xs : List X) :
    clear (batch net xs).1 = clear net := by
  induction net generalizing xs with
  | nil => rfl
  | cons l ls ih =>
    change _ :: clear (batch ls (l.batch xs).2).1 = _ :: clear ls
    rw [ih]

theorem after (m : Model X R) (net : Network X K) (xs : List Nat) :
    clear (m.evaluate net xs).1 = clear net := clear_batch net (xs.map m.embed)

theorem teacher_append (m : Model X R) (net : Network X K) (xs ys : List Nat) :
    m.teacher net (xs++ys) =
      Model.addRows (m.teacher net xs).2 (m.teacher (m.teacher net xs).1 ys) := by
  induction xs generalizing net with
  | nil => simp [Model.teacher, Model.addRows]
  | cons x xs ih =>
    simp only [List.cons_append, Model.teacher, ih, Model.addRows, List.cons_append]

/-- Restore only the caches, process a fixed suffix with a fresh reader,
and compare every row and the final state with one-token execution. -/
theorem forced (m : Model X R) (writer reader : Network X K) (xs ys : List Nat)
    (same : clear writer = clear reader) :
    let first := m.evaluate writer xs
    (restore reader (save first.1)).map
      (fun live => Model.addRows first.2 (m.evaluate live ys)) = some (m.teacher writer (xs++ys)) := by
  dsimp only
  rw [restored ((after m writer xs).trans same)]
  simp only [Option.map_some, Model.evaluate_teacher, teacher_append m writer xs ys]

/-- With identical caches and layer functions, past score rows that choose
the same first ID can be exchanged, even with different draft functions. -/
theorem decision (m : Model X R) (p : Policy R) {u v : Network X K}
    (same : clear u = clear v) (data : save u = save v)
    {a b : R} (first : p.choose a = p.choose b) (f g : List Nat → List Nat)
    (n : Nat) (h k : List Nat) :
    m.speculate p f n n h u a = m.speculate p g n n k v b := by
  rw [equal same data, m.greedy p f n n (Nat.le_refl n), m.greedy p g n n (Nat.le_refl n)]
  cases n with
  | zero => rfl
  | succ n => rw [Model.serial, Model.serial, first]

/-- After restoring two snapshots, different greedy rows or final states
imply different saved data whenever the first choice agrees. -/
theorem diverge (m : Model X R) (p : Policy R) (reader : Network X K)
    {a b : List (List K)} {u v : Network X K}
    (left : restore reader a = some u) (right : restore reader b = some v)
    {x y : R} (first : p.choose x = p.choose y)
    (f g : List Nat → List Nat) (n : Nat) (h k : List Nat)
    (diff : m.speculate p f n n h u x ≠ m.speculate p g n n k v y) : a ≠ b := by
  intro eq
  rw [eq, right] at left
  cases Option.some.inj left
  exact diff (decision m p rfl rfl first f g n h k)

/-- In a common reader the transferred cache alone determines the entire
forced continuation. An observed difference implies unequal snapshots. -/
theorem distinguish (m : Model X R) (reader : Network X K)
    (xs : List Nat) {a b : List (List K)} {u v : Network X K}
    (left : restore reader a = some u) (right : restore reader b = some v)
    (diff : (m.evaluate u xs).2 ≠ (m.evaluate v xs).2) : a ≠ b := by
  intro eq
  rw [eq, right] at left
  exact diff (by rw [Option.some.inj left])

/-- Rows appended by a call, excluding every previous position. -/
def added (net : Network X K) (xs : List X) : List (List K) :=
  (save (batch net xs).1).zipWith (fun a b => a.drop b.length) (save net)

theorem added_cons (l : Layer X K) (ls : Network X K) (xs : List X) :
    added (l::ls) xs = xs.mapIdx (fun i => l.project (l.cache.length+i)) ::
      added ls (l.batch xs).2 := by
  change (l.batch xs).1.cache.drop l.cache.length :: added ls (l.batch xs).2 = _
  simp only [Layer.batch, List.drop_left]

/-- Replacing an existing cell in one layer may change its query, but
cannot change the new projections up to and including that layer. -/
theorem through_layer (lower upper : Network X K) (l : Layer X K)
    (ys : List K) (len : ys.length = l.cache.length) (xs : List X) :
    (added (lower ++ l::upper) xs).take (lower.length+1) =
      (added (lower ++ {l with cache := ys}::upper) xs).take (lower.length+1) := by
  induction lower generalizing xs with
  | nil => simp [added_cons, len]
  | cons a ls ih =>
    simp only [List.cons_append, List.length_cons, added_cons, List.take_succ_cons, ih]

private def model : Model Nat Nat := ⟨id, id⟩

private def writer (z : Nat) : Network Nat Nat :=
  [⟨[], fun _ i => z+i, fun i x ks => if i < 2 then x else ks.headD 0⟩]

/-- Even agreement of *every* visible prompt score is insufficient if
the two writers can project different cache entries. The same reader
and same next ID expose the difference one position later. -/
theorem hidden :
    let a := model.evaluate (writer 0) [3,7]
    let b := model.evaluate (writer 1) [3,7]
    let run := fun data => (restore (writer 0) data).map fun u => (model.evaluate u [7]).2
    a.2 = [(3,3),(7,7)] ∧ a.2 = b.2 ∧
    run (save a.1) = some [(7,3)] ∧ run (save b.1) = some [(7,4)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end AsIf.Causal.Retained
