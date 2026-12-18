/-!
Batching a causal decoder. A layer first projects *all* positions into
the cache, then evaluates an independent masked query for each position.
The single-token semantics instead sends one input all the way through
the network before the next token. Both build identical ordered caches.

`X` can include the input to a residual connection, `K` a full set of
key and value rows. The per-position operations are pure functions,
with no axioms about their arithmetic. In particular this requires the
same functions for every batch shape. It does not model a machine
reader that inspects masked-out memory or changes reduction order.
-/

namespace AsIf.Causal

structure Layer (X K : Type) where
  cache : List K
  project : Nat → X → K
  query : Nat → X → List K → X

abbrev Network (X K : Type) := List (Layer X K)

variable {X K R S : Type}

/-- An online attention fold over the physical cache. After `n` valid
entries, the mask skips every remaining cell before doing arithmetic. -/
def masked (update : S → K → S) : Nat → S → List K → S
  | _, s, [] => s
  | 0, s, _::ks => masked update 0 s ks
  | n+1, s, k::ks => masked update n (update s k) ks

theorem masked_eq (update : S → K → S) (n : Nat) (s : S) (ks padding : List K)
    (fits : n ≤ ks.length) :
    masked update n s (ks ++ padding) = (ks.take n).foldl update s := by
  have zero (ys : List K) (x : S) : masked update 0 x ys = x := by
    induction ys with
    | nil => rfl
    | cons k ys ih => exact ih
  induction ks generalizing n s with
  | nil => rw [show n = 0 by simpa using fits, zero]; rfl
  | cons k ks ih =>
    cases n with
    | zero => rw [zero]; rfl
    | succ n => exact ih n (update s k) (by simpa using fits)

namespace Layer

def step (l : Layer X K) (x : X) : Layer X K × X :=
  let i := l.cache.length
  let cache := l.cache ++ [l.project i x]
  ({l with cache}, l.query i x cache)

def batch (l : Layer X K) (xs : List X) : Layer X K × List X :=
  let p := l.cache.length
  let cache := l.cache ++ xs.mapIdx (fun i => l.project (p+i))
  let rows := xs.mapIdx (fun i x => l.query (p+i) x (cache.take (p+i+1)))
  ({l with cache}, rows)

def trim (n : Nat) (l : Layer X K) : Layer X K :=
  {l with cache := l.cache.take (l.cache.length - n)}

@[simp] theorem batch_nil (l : Layer X K) : l.batch [] = (l, []) := by simp [batch]

@[simp] theorem length (l : Layer X K) (xs : List X) : (l.batch xs).2.length = xs.length := by
  simp [batch]

theorem batch_cons (l : Layer X K) (x : X) (xs : List X) :
    l.batch (x::xs) =
      (((l.step x).1.batch xs).1, (l.step x).2 :: ((l.step x).1.batch xs).2) := by
  have pos (i : Nat) : l.cache.length + 1 + i = l.cache.length + (i+1) := by omega
  have first (ys : List K) :
      (l.cache ++ l.project l.cache.length x :: ys).take (l.cache.length+1) =
        l.cache ++ [l.project l.cache.length x] := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    rfl
  simp only [batch, step, List.mapIdx_cons, Nat.add_zero, List.length_append,
    List.length_cons, List.length_nil, List.append_assoc, List.singleton_append, first]
  simp only [Nat.zero_add, pos]

theorem trim_batch (l : Layer X K) (xs : List X) : trim xs.length (l.batch xs).1 = l := by
  simp [trim, batch, List.take_append]

end Layer

def step : Network X K → X → Network X K × X
  | [], x => ([], x)
  | l::ls, x =>
    let (l', y) := l.step x
    let (ls', z) := step ls y
    (l'::ls', z)

def batch : Network X K → List X → Network X K × List X
  | [], xs => ([], xs)
  | l::ls, xs =>
    let (l', ys) := l.batch xs
    let (ls', zs) := batch ls ys
    (l'::ls', zs)

def trim (n : Nat) (net : Network X K) := net.map (Layer.trim n)

@[simp] theorem trim_zero (net : Network X K) : trim 0 net = net := by
  induction net with
  | nil => rfl
  | cons l ls ih =>
    change Layer.trim 0 l :: trim 0 ls = _
    simp [Layer.trim, ih]

@[simp] theorem batch_nil (net : Network X K) : batch net [] = (net, []) := by
  induction net with
  | nil => rfl
  | cons l ls ih => simp [batch, ih]

theorem batch_cons (net : Network X K) (x : X) (xs : List X) :
    batch net (x::xs) =
      ((batch (step net x).1 xs).1, (step net x).2 :: (batch (step net x).1 xs).2) := by
  induction net generalizing x xs with
  | nil => rfl
  | cons l ls ih => simp only [batch, step, Layer.batch_cons, ih]

theorem trim_batch (net : Network X K) (xs : List X) :
    trim xs.length (batch net xs).1 = net := by
  induction net generalizing xs with
  | nil => rfl
  | cons l ls ih =>
    have tail := ih (l.batch xs).2
    rw [Layer.length] at tail
    simp only [batch, trim, List.map_cons, Layer.trim_batch]
    exact congrArg (l :: ·) tail

theorem append (net : Network X K) (xs ys : List X) :
    batch net (xs ++ ys) =
      ((batch (batch net xs).1 ys).1, (batch net xs).2 ++ (batch (batch net xs).1 ys).2) := by
  induction xs generalizing net with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, batch_cons, ih]

/-- The uncommitted suffix may be arbitrary. Trim exactly its length
from each layer after processing it. No state snapshot is needed. -/
theorem rollback (net : Network X K) (xs ys : List X) :
    trim ys.length (batch net (xs ++ ys)).1 = (batch net xs).1 := by
  rw [append]
  exact trim_batch _ _

structure Model (X R : Type) where
  embed : Nat → X
  readout : X → R

namespace Model

def consume (m : Model X R) (net : Network X K) (t : Nat) : Network X K × R :=
  let (after, x) := step net (m.embed t)
  (after, m.readout x)

def evaluate (m : Model X R) (net : Network X K) (ts : List Nat) :
    Network X K × List (Nat × R) :=
  let (after, xs) := batch net (ts.map m.embed)
  (after, ts.zip (xs.map m.readout))

@[simp] theorem evaluate_nil (m : Model X R) (net : Network X K) :
    m.evaluate net [] = (net, []) := by simp [evaluate]

theorem evaluate_cons (m : Model X R) (net : Network X K) (t : Nat) (ts : List Nat) :
    m.evaluate net (t::ts) =
      ((m.evaluate (m.consume net t).1 ts).1,
        (t,(m.consume net t).2)::(m.evaluate (m.consume net t).1 ts).2) := by
  simp only [evaluate, consume, List.map_cons, batch_cons, List.zip_cons_cons]

theorem rollback (m : Model X R) (net : Network X K) (ts : List Nat) :
    trim ts.length (m.evaluate net ts).1 = net := by
  have h := trim_batch net (ts.map m.embed)
  rw [List.length_map] at h
  exact h

theorem evaluate_length (m : Model X R) (net : Network X K) (ts : List Nat) :
    (m.evaluate net ts).2.length = ts.length := by
  induction ts generalizing net with
  | nil => simp
  | cons t ts ih => simp only [evaluate_cons, List.length_cons, ih]

/-- Reference prompt processing, entirely token by token. -/
def teacher (m : Model X R) (net : Network X K) : List Nat → Network X K × List (Nat × R)
  | [] => (net, [])
  | t::ts =>
    let (s, y) := m.consume net t
    let (final, rows) := m.teacher s ts
    (final, (t,y)::rows)

theorem evaluate_teacher (m : Model X R) (net : Network X K) (ts : List Nat) :
    m.evaluate net ts = m.teacher net ts := by
  induction ts generalizing net with
  | nil => simp [teacher]
  | cons t ts ih => simp only [evaluate_cons, teacher, ih]

theorem discard (m : Model X R) (net : Network X K) (ts : List Nat) (n : Nat)
    (fits : n ≤ ts.length) :
    (trim (ts.length-n) (m.evaluate net ts).1, (m.evaluate net ts).2.take n) =
      m.teacher net (ts.take n) := by
  induction ts generalizing net n with
  | nil => simp [teacher, show n = 0 by simpa using fits]
  | cons t ts ih =>
    cases n with
    | zero => simp only [Nat.sub_zero, rollback, List.take_zero, teacher]
    | succ n =>
      have h := ih (m.consume net t).1 n (by simpa using fits)
      simp only [evaluate_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.take_succ_cons, teacher]
      exact congrArg (fun r => (r.1, (t,(m.consume net t).2)::r.2)) h

end Model
end AsIf.Causal
