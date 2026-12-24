/-!
Window bounds of all groups at once, for `groupby(...).rolling`, `expanding` and `ewm` of
pandas 3.1.2. pandas asks an indexer for the bounds of each group and moves them by the start
of the group. `benchmarks/pandas/grouped_windows.py` of commit 9e28b3627a77 computes them with a
few operations on whole arrays. For every list of group sizes both give the same bounds, no window
leaves its group, and so every function of the rows in a window gives the same.

Scope: windows of a number of rows with each `closed`, centered or not, `expanding` and `ewm`,
with int64 arithmetic, up to 2^62 rows. The window is an `int` or `int64` of zero or more, and the
new function leaves one above 2^62 to the old one. For windows of a time both programs run
pandas' own function for each group. `time_windows` holds for all times, also if the arithmetic of
that function wraps and it reads memory outside of its array, because the new function then leaves
the call to the old one. It finds these calls after it has moved the ends by the start of their
group, and `moved_test` proves that this finds the same ones. `min_periods` is not used by any of
these indexers. `step` is refused by pandas for groups. A group without rows raises in pandas, and
the new function leaves it to the old one too.

Not covered: `index_array`, of which the model assumes that it holds a time for every row. pandas
takes it for each group also if the window is a number of rows, and raises an IndexError for a row
without a time (`on` with fewer times than rows). The new function leaves the call to the old one
if a row of any group is at or after the end of `index_array`, so there both run the same function,
but this condition is not in the model. `expanding` and `ewm` pass no `index_array`.

Also not covered: that pandas raises for some windows of 2^63 or more (there both run the old
function, and nothing is claimed about its value), users' indexers, the check that times rise or
fall, the state kept between columns, the Cython loops over the windows, that signed overflow wraps
in the compiled Cython loop, and that numpy does what the definitions here say.

`objects.py` is `pandas/core/indexers/objects.py`, and `indexers.pyx` is
`pandas/_libs/window/indexers.pyx`, both of pandas 3.1.2.
-/

namespace AsIf.Optimizations.GroupWindows

open List

/-! Arrays of int64, as numpy has them. -/

/-- What int64 keeps of a number. -/
def i64 (x : Int) : Int := x.bmod (2^64)

theorem i64_eq {x : Int} (low : -2^63 ≤ x) (high : x < 2^63) : i64 x = x :=
  Int.bmod_eq_of_le_mul_two (by omega) (by omega)

/-- `np.arange(a, b, dtype="int64")`. -/
def arange (a b : Int) : List Int := (range (b - a).toNat).map fun i => i64 (a + (i : Nat))

/-- `sizes.cumsum()`, from `s` on. -/
def cumsum (s : Int) : List Nat → List Int
  | [] => []
  | n :: ns => i64 (s + n) :: cumsum (i64 (s + n)) ns

/-- `np.repeat(xs, sizes)`. -/
def rep : List Int → List Nat → List Int
  | x :: xs, n :: ns => replicate n x ++ rep xs ns
  | _, _ => []

/-- `np.clip(x, low, high)`: the maximum with `low`, then the minimum with `high`. -/
def clip (x low high : Int) : Int := min (max x low) high

/-- An element of `xs.take(is)`. Below zero it counts from the end, outside it raises. -/
def takeOne (xs : List Int) (i : Int) : Option Int :=
  if 0 ≤ i then xs[i.toNat]?
  else if 0 ≤ xs.length + i then xs[(xs.length + i).toNat]? else none

def takeAll (xs : List Int) : List Int → Option (List Int)
  | [] => some []
  | i :: is =>
    match takeOne xs i, takeAll xs is with
    | some a, some r => some (a :: r)
    | _, _ => none

/-! `GroupByIndexer.get_window_bounds`, objects.py, over groups of any kind: `size` gives the
rows of a group and `own` what its indexer returns. `none` is an exception. -/

variable {γ : Type _} (size : γ → Nat) (own : γ → List Int × List Int)

def oldBounds : Int → List γ → Option (List Int × List Int)
  | _, [] => some ([], [])
  | s, g :: gs =>
    let indices := arange s (s + size g)
    match indices.getLast? with
    | none => none  -- `window_indices[-1]` of a group without rows: IndexError
    | some last =>
      let indices := indices ++ [i64 (last + 1)]
      match takeAll indices (own g).1, takeAll indices (own g).2, oldBounds (s + size g) gs with
      | some a, some b, some r => some (a ++ r.1, b ++ r.2)
      | _, _, _ => none

/-- The bounds of each group, moved by the start of the group. -/
def moved : Int → List γ → List Int × List Int
  | _, [] => ([], [])
  | s, g :: gs =>
    let r := moved (s + size g) gs
    ((own g).1.map (s + ·) ++ r.1, (own g).2.map (s + ·) ++ r.2)

/-- All rows of these groups. -/
def total (gs : List γ) : Nat := (gs.map size).sum

/-- All bounds of a group are from 0 to its size. -/
def Inside (g : γ) : Prop := ∀ x, x ∈ (own g).1 ∨ x ∈ (own g).2 → 0 ≤ x ∧ x ≤ size g

theorem arange_eq {a b : Int} (low : -2^63 ≤ a) (high : b ≤ 2^63) :
    arange a b = (range (b - a).toNat).map fun i => a + (i : Nat) := by
  refine map_congr_left fun i m => i64_eq ?_ ?_ <;> have := mem_range.1 m <;> omega

theorem take_moves {s : Int} {n : Nat} {is : List Int} (h : ∀ i ∈ is, 0 ≤ i ∧ i ≤ n) :
    takeAll ((range (n+1)).map fun i => s + (i : Nat)) is = some (is.map (s + ·)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨low, high⟩ := h i (by simp)
    have one : takeOne ((range (n+1)).map fun i => s + (i : Nat)) i = some (s + i) := by
      rw [takeOne, ite_eq_left low, getElem?_map, getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      omega
    rw [takeAll, one, ih fun j m => h j (mem_cons_of_mem _ m), map_cons]

/-- pandas moves the bounds of each group by the start of the group. -/
theorem old_eq_moved {gs : List γ} (rows : ∀ g ∈ gs, 0 < size g) (inside : ∀ g ∈ gs, Inside size own g)
    {s : Int} (low : 0 ≤ s) (high : s + total size gs ≤ 2^62) :
    oldBounds size own s gs = some (moved size own s gs) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have pos := rows g (by simp)
    have sum : total size (g :: gs) = size g + total size gs := by simp [total]
    have now := inside g (by simp)
    have rest := ih (fun g m => rows g (mem_cons_of_mem _ m)) (fun g m => inside g (mem_cons_of_mem _ m))
      (s := s + size g) (by omega) (by omega)
    obtain ⟨n, hn⟩ : ∃ n, size g = n + 1 := ⟨size g - 1, by omega⟩
    have all : arange s (s + size g) = (range (n+1)).map fun i => s + (i : Nat) := by
      rw [arange_eq (by omega) (by omega), show (s + size g - s).toNat = n + 1 by omega]
    have last : (arange s (s + size g)).getLast? = some (s + n) := by
      rw [all, range_succ, map_append]; simp
    have more : arange s (s + size g) ++ [i64 (s + n + 1)]
        = (range (size g + 1)).map fun i => s + (i : Nat) := by
      rw [all, i64_eq (by omega) (by omega), hn, range_succ (n := n+1), map_append]
      simp [Int.add_assoc]
    simp only [oldBounds, moved, last, more, rest]
    rw [take_moves fun i m => now i (.inl m), take_moves fun i m => now i (.inr m)]

/-- A group without rows raises. So the new function has to leave it to the old one. -/
theorem old_raises {gs : List γ} (h : ∃ g ∈ gs, size g = 0) (s : Int) :
    oldBounds size own s gs = none := by
  induction gs generalizing s with
  | nil => simp at h
  | cons g gs ih =>
    rw [oldBounds]
    by_cases zero : size g = 0
    · simp [zero, arange]
    · have rest := ih (by simpa [zero] using h) (s + size g)
      simp only [rest]
      split <;> simp

/-! The indexers of one group in pandas, objects.py. -/

inductive Closed
  | right | left | both | neither
  deriving DecidableEq

/-- `closed in ["left", "both"]`; `closed` may be `None`. -/
def leftIn (c : Option Closed) : Bool := c == some .left || c == some .both

/-- `closed in ["left", "neither"]`. -/
def rightOut (c : Option Closed) : Bool := c == some .left || c == some .neither

/-- `offset`, the same line in both. These are Python's integers, and `//` rounds down. -/
def offset (window : Int) (center : Bool) : Int :=
  if center || window == 0 then (window - 1) / 2 else 0

/-- `FixedWindowIndexer.get_window_bounds` without `step`. -/
def fixedOwn (window : Int) (center : Bool) (closed : Option Closed) (n : Nat) :
    List Int × List Int :=
  let stop := arange (1 + offset window center) (n + 1 + offset window center)
  let start := stop.map fun e => i64 (e - window)
  let start := if leftIn closed then start.map fun x => i64 (x - 1) else start
  let stop := if rightOut closed then stop.map fun x => i64 (x - 1) else stop
  (start.map (clip · 0 n), stop.map (clip · 0 n))

/-- `ExpandingIndexer.get_window_bounds`. -/
def expandingOwn (n : Nat) : List Int × List Int := (replicate n 0, arange 1 (n + 1))

/-- `ExponentialMovingWindowIndexer.get_window_bounds`: one window for each group. -/
def ewmOwn (n : Nat) : List Int × List Int := ([0], [(n : Int)])

/-! `get_window_bounds` and `fixed_bounds` in grouped_windows.py. -/

/-- `stops = sizes.cumsum()`, here with `s` rows before. The program has `s = 0`. -/
def stopsOf (s : Int) (sizes : List Nat) : List Int := cumsum s sizes

/-- `starts = stops - sizes`. -/
def startsOf (s : Int) (sizes : List Nat) : List Int :=
  zipWith (fun b n => i64 (b - (n : Nat))) (stopsOf s sizes) sizes

/-- `fixed_bounds`, with `s` rows before. -/
def fixedAll (window : Int) (center : Bool) (closed : Option Closed) (s : Int) (sizes : List Nat) :
    List Int × List Int :=
  let stop := arange (s + 1 + offset window center)
    ((stopsOf s sizes).getLastD s + 1 + offset window center)
  let start := stop.map fun e => i64 (e - window)
  let start := if leftIn closed then start.map fun x => i64 (x - 1) else start
  let stop := if rightOut closed then stop.map fun x => i64 (x - 1) else stop
  let low := rep (startsOf s sizes) sizes
  if offset window center = 0 ∧ 0 < window then (zipWith max start low, stop)
  else
    let high := rep (stopsOf s sizes) sizes
    (zipWith min (zipWith max start low) high, zipWith min (zipWith max stop low) high)

def expandingAll (s : Int) (sizes : List Nat) : List Int × List Int :=
  (rep (startsOf s sizes) sizes, arange (s + 1) ((stopsOf s sizes).getLastD s + 1))

def ewmAll (s : Int) (sizes : List Nat) : List Int × List Int := (startsOf s sizes, stopsOf s sizes)

/-! Both, for one group more. -/

theorem stops_cons {s : Int} {n : Nat} {ns : List Nat} (low : 0 ≤ s) (high : s + n ≤ 2^62) :
    stopsOf s (n :: ns) = (s + n) :: stopsOf (s + n) ns := by
  rw [stopsOf, cumsum, i64_eq (by omega) (by omega)]; rfl

theorem starts_cons {s : Int} {n : Nat} {ns : List Nat} (low : 0 ≤ s) (high : s + n ≤ 2^62) :
    startsOf s (n :: ns) = s :: startsOf (s + n) ns := by
  rw [startsOf, stops_cons low high, zipWith_cons_cons, i64_eq (by omega) (by omega),
    show s + n - (n : Int) = s by omega]; rfl

theorem last_stop {s : Int} {ns : List Nat} (low : 0 ≤ s) (high : s + ns.sum ≤ 2^62) :
    (stopsOf s ns).getLastD s = s + ns.sum := by
  induction ns generalizing s with
  | nil => simp [stopsOf, cumsum]
  | cons n ns ih =>
    rw [sum_cons] at high ⊢
    rw [stops_cons low (by omega), getLastD_cons, ih (by omega) (by omega)]
    omega

theorem arange_append {a b c : Int} (low : -2^63 ≤ a) (ab : a ≤ b) (bc : b ≤ c) (high : c ≤ 2^63) :
    arange a c = arange a b ++ arange b c := by
  rw [arange_eq low high, arange_eq low (by omega), arange_eq (by omega) high,
    show (c - a).toNat = (b - a).toNat + (c - b).toNat by omega, range_add, map_append, map_map]
  congr 1
  refine map_congr_left fun i _ => ?_
  simp only [Function.comp]
  omega

theorem zip_same {α β δ : Type _} (f : α → β → δ) (l : List α) {n : Nat} (h : l.length = n) (b : β) :
    zipWith f l (replicate n b) = l.map (f · b) := by
  subst h
  induction l with
  | nil => rfl
  | cons a l ih => rw [length_cons, replicate_succ, zipWith_cons_cons, ih, map_cons]

theorem arange_length {a b : Int} : (arange a b).length = (b - a).toNat := by simp [arange]

/-- What becomes of the end `e` of a window before it is cut, exactly. -/
def startAt (window : Int) (closed : Option Closed) (e : Int) : Int :=
  e - window - if leftIn closed then 1 else 0

def stopAt (closed : Option Closed) (e : Int) : Int := e - if rightOut closed then 1 else 0

theorem offset_bounds {window : Int} {center : Bool} (low : 0 ≤ window) (high : window < 2^63) :
    -1 ≤ offset window center ∧ offset window center < 2^62 := by
  rw [offset]; split <;> omega

theorem starts_exact {window : Int} {closed : Option Closed} {a b : Int} (hw : 0 ≤ window)
    (hw' : window < 2^63) (low : 0 ≤ a) (high : b ≤ 2^63) :
    (let start := (arange a b).map fun e => i64 (e - window)
     if leftIn closed then start.map fun x => i64 (x - 1) else start)
      = (range (b - a).toNat).map fun i => startAt window closed (a + (i : Nat)) := by
  rw [arange_eq (by omega) high]
  cases h : leftIn closed <;> simp only [map_map, ite_true, Bool.false_eq_true, ite_false] <;>
    refine map_congr_left fun i m => ?_ <;> have := mem_range.1 m <;>
    simp only [Function.comp, startAt, h, ite_true, Bool.false_eq_true, ite_false]
  · rw [i64_eq (by omega) (by omega)]; omega
  · rw [i64_eq (x := a + i - window) (by omega) (by omega), i64_eq (by omega) (by omega)]

theorem stops_exact {closed : Option Closed} {a b : Int} (low : 0 ≤ a) (high : b ≤ 2^63) :
    (if rightOut closed then (arange a b).map fun x => i64 (x - 1) else arange a b)
      = (range (b - a).toNat).map fun i => stopAt closed (a + (i : Nat)) := by
  rw [arange_eq (by omega) high]
  cases h : rightOut closed <;> simp only [map_map, ite_true, Bool.false_eq_true, ite_false] <;>
    refine map_congr_left fun i m => ?_ <;> have := mem_range.1 m <;>
    simp only [Function.comp, stopAt, h, ite_true, Bool.false_eq_true, ite_false]
  · omega
  · rw [i64_eq (by omega) (by omega)]

/-- `fixedAll` with exact numbers. -/
theorem fixedAll_exact {window : Int} {center : Bool} {closed : Option Closed} (hw : 0 ≤ window)
    (hw' : window < 2^63) {s : Int} {ns : List Nat} (low : 0 ≤ s) (high : s + ns.sum ≤ 2^62) :
    fixedAll window center closed s ns =
      let start := (range ns.sum).map fun i =>
        startAt window closed (s + 1 + offset window center + (i : Nat))
      let stop := (range ns.sum).map fun i => stopAt closed (s + 1 + offset window center + (i : Nat))
      let first := rep (startsOf s ns) ns
      let last := rep (stopsOf s ns) ns
      if offset window center = 0 ∧ 0 < window then (zipWith max start first, stop)
      else (zipWith min (zipWith max start first) last, zipWith min (zipWith max stop first) last) := by
  have ho := offset_bounds (center := center) hw hw'
  have count : (s + ns.sum + 1 + offset window center - (s + 1 + offset window center)).toNat
      = ns.sum := by omega
  have a := starts_exact (closed := closed) (a := s + 1 + offset window center)
    (b := s + ns.sum + 1 + offset window center) hw hw' (by omega) (by omega)
  have b := stops_exact (closed := closed) (a := s + 1 + offset window center)
    (b := s + ns.sum + 1 + offset window center) (by omega) (by omega)
  rw [count] at a b
  simp only at a
  simp only [fixedAll, last_stop low high, a, b]

theorem fixedOwn_exact {window : Int} {center : Bool} {closed : Option Closed} (hw : 0 ≤ window)
    (hw' : window < 2^63) {n : Nat} (high : (n : Int) ≤ 2^62) :
    fixedOwn window center closed n =
      ((range n).map fun i => clip (startAt window closed (1 + offset window center + (i : Nat))) 0 n,
       (range n).map fun i => clip (stopAt closed (1 + offset window center + (i : Nat))) 0 n) := by
  have ho := offset_bounds (center := center) hw hw'
  have count : (n + 1 + offset window center - (1 + offset window center)).toNat = n := by omega
  have a := starts_exact (closed := closed) (a := 1 + offset window center)
    (b := n + 1 + offset window center) hw hw' (by omega) (by omega)
  have b := stops_exact (closed := closed) (a := 1 + offset window center)
    (b := n + 1 + offset window center) (by omega) (by omega)
  rw [count] at a b
  simp only at a
  simp only [fixedOwn]
  rw [a, b, map_map, map_map]
  rfl

/-- The numbers of the rows of a first group and of the rest. -/
theorem split_rows (f : Int → Int) (s : Int) (n m : Nat) :
    ((range (n + m)).map fun i => f (s + (i : Nat)))
      = ((range n).map fun i => f (s + (i : Nat))) ++ (range m).map fun i => f (s + n + (i : Nat)) := by
  rw [range_add, map_append, map_map]
  congr 1
  refine map_congr_left fun i _ => ?_
  simp only [Function.comp]
  congr 1
  omega

theorem fixed_eq_moved {window : Int} {center : Bool} {closed : Option Closed} (hw : 0 ≤ window)
    (hw' : window < 2^63) {s : Int} {ns : List Nat} (low : 0 ≤ s) (high : s + ns.sum ≤ 2^62) :
    fixedAll window center closed s ns = moved id (fixedOwn window center closed) s ns := by
  have ho := offset_bounds (center := center) hw hw'
  induction ns generalizing s with
  | nil => simp [fixedAll, moved, stopsOf, startsOf, cumsum, rep, arange]
  | cons n ns ih =>
    have sum : (n :: ns).sum = n + ns.sum := sum_cons
    have rest := ih (s := s + n) (by omega) (by omega)
    rw [fixedAll_exact hw hw' (by omega) (by omega)] at rest
    rw [fixedAll_exact hw hw' low high, sum, stops_cons low (by omega), starts_cons low (by omega)]
    simp only [moved, id, ← rest, fixedOwn_exact hw hw' (n := n) (by omega)]
    have e : ∀ i : Nat, s + 1 + offset window center + (i : Int)
        = s + (i : Nat) + (1 + offset window center) := by omega
    have e' : ∀ i : Nat, s + n + 1 + offset window center + (i : Int)
        = s + n + (i : Nat) + (1 + offset window center) := by omega
    simp only [e, e']
    rw [split_rows (fun x => startAt window closed (x + (1 + offset window center))),
      split_rows (fun x => stopAt closed (x + (1 + offset window center)))]
    simp only [rep]
    have zip : ∀ (f : Int → Int → Int) (g : Nat → Int) (l : List Int) (b : Int) (r : List Int),
        zipWith f ((range n).map g ++ l) (replicate n b ++ r)
          = ((range n).map fun i => f (g i) b) ++ zipWith f l r := by
      intro f g l b r
      rw [zipWith_append (by simp), zip_same f _ (by simp), map_map]
      rfl
    simp only [zip]
    have cut : ∀ f g : Nat → Int, (∀ i, i < n → f i = g i) → ∀ l : List Int,
        (range n).map f ++ l = (range n).map g ++ l :=
      fun f g h l => congrArg (· ++ l) (map_congr_left fun i m => h i (mem_range.1 m))
    have none : offset window center = 0 → 0 < window → ∀ i : Nat, i < n →
        max (startAt window closed (s + (i : Nat) + (1 + offset window center))) s
          = s + clip (startAt window closed (1 + offset window center + (i : Nat))) 0 n ∧
        stopAt closed (s + (i : Nat) + (1 + offset window center))
          = s + clip (stopAt closed (1 + offset window center + (i : Nat))) 0 n := by
      intro zero pos i hi
      simp only [startAt, stopAt, clip, zero]
      constructor <;> split <;> omega
    have both : ∀ x, min (max (s + x) s) (s + n) = s + clip x 0 n := by
      intro x; simp only [clip]; omega
    split
    · rename_i h
      simp only [map_map]
      rw [cut _ _ fun i hi => (none h.1 h.2 i hi).1, cut _ _ fun i hi => (none h.1 h.2 i hi).2]
      rfl
    · have a : ∀ i : Nat, min (max (startAt window closed (s + (i : Nat) + (1 + offset window center))) s) (s + n)
          = s + clip (startAt window closed (1 + offset window center + (i : Nat))) 0 n := fun i => by
        rw [← both]; congr 2; simp only [startAt]; omega
      have b : ∀ i : Nat, min (max (stopAt closed (s + (i : Nat) + (1 + offset window center))) s) (s + n)
          = s + clip (stopAt closed (1 + offset window center + (i : Nat))) 0 n := fun i => by
        rw [← both]; congr 2; simp only [stopAt]; omega
      simp only [map_map, a, b]
      rfl

theorem expanding_eq_moved {s : Int} {ns : List Nat} (low : 0 ≤ s) (high : s + ns.sum ≤ 2^62) :
    expandingAll s ns = moved id expandingOwn s ns := by
  induction ns generalizing s with
  | nil => simp [expandingAll, moved, stopsOf, startsOf, cumsum, rep, arange]
  | cons n ns ih =>
    have sum : (n :: ns).sum = n + ns.sum := sum_cons
    have rest := ih (s := s + n) (by omega) (by omega)
    rw [expandingAll, last_stop (by omega) (by omega)] at rest
    rw [expandingAll, last_stop low high, sum, starts_cons low (by omega),
      arange_append (b := s + n + 1) (by omega) (by omega) (by omega) (by omega)]
    simp only [moved, id, ← rest, rep, expandingOwn, map_replicate, Int.add_zero]
    rw [arange_eq (a := s + 1) (by omega) (by omega), arange_eq (a := 1) (by omega) (by omega),
      map_map, show (s + n + 1 - (s + 1)).toNat = n by omega,
      show ((n : Int) + 1 - 1).toNat = n by omega,
      show s + ((n + ns.sum : Nat) : Int) + 1 = s + n + ns.sum + 1 by omega]
    congr 2
    refine map_congr_left fun i _ => ?_
    simp only [Function.comp]
    omega

theorem ewm_eq_moved {s : Int} {ns : List Nat} (low : 0 ≤ s) (high : s + ns.sum ≤ 2^62) :
    ewmAll s ns = moved id ewmOwn s ns := by
  induction ns generalizing s with
  | nil => simp [ewmAll, moved, stopsOf, startsOf, cumsum]
  | cons n ns ih =>
    have sum : (n :: ns).sum = n + ns.sum := sum_cons
    have rest := ih (s := s + n) (by omega) (by omega)
    rw [ewmAll] at rest
    rw [ewmAll, starts_cons low (by omega), stops_cons low (by omega)]
    simp only [moved, id, ← rest, ewmOwn, map_cons, map_nil, cons_append, nil_append, Int.add_zero]

/-! The two functions. -/

inductive Kind
  | fixed (window : Int) (center : Bool) (closed : Option Closed)
  | expanding
  | ewm

/-- What pandas' indexer returns for one group. -/
def ownBounds : Kind → Nat → List Int × List Int
  | .fixed window center closed => fixedOwn window center closed
  | .expanding => expandingOwn
  | .ewm => ewmOwn

/-- What the new function computes for all groups. -/
def allBounds : Kind → List Nat → List Int × List Int
  | .fixed window center closed => fixedAll window center closed 0
  | .expanding => expandingAll 0
  | .ewm => ewmAll 0

/-- `window_size` of the indexer, which stays 0 for the last two. -/
def Kind.window : Kind → Int
  | .fixed window _ _ => window
  | _ => 0

/-- `get_window_bounds` in grouped_windows.py for these kinds. -/
def newBounds (k : Kind) (sizes : List Nat) : Option (List Int × List Int) :=
  if 2^62 < k.window ∨ sizes.length = 0 ∨ 0 ∈ sizes then oldBounds id (ownBounds k) 0 sizes
  else some (allBounds k sizes)

/-- pandas refuses a window below zero, and one of 2^63 or more has no int64. The new function
stops at 2^62, so all windows that it takes fit. -/
def Kind.Fits : Kind → Prop
  | .fixed window _ _ => 0 ≤ window ∧ window < 2^63
  | _ => True

/-- For every partition of the rows into groups, also with groups without rows, the bounds from
whole arrays are those of each group, moved by its start. -/
theorem all_eq_moved {k : Kind} (fits : k.Fits) {sizes : List Nat} (rows : sizes.sum ≤ 2^62) :
    allBounds k sizes = moved id (ownBounds k) 0 sizes := by
  cases k with
  | fixed => exact fixed_eq_moved fits.1 fits.2 (by omega) (by omega)
  | expanding => exact expanding_eq_moved (by omega) (by omega)
  | ewm => exact ewm_eq_moved (by omega) (by omega)

theorem own_inside {k : Kind} (fits : k.Fits) {n : Nat} (rows : (n : Int) ≤ 2^62) :
    Inside id (ownBounds k) n := by
  intro x m
  cases k with
  | fixed window center closed =>
    rw [ownBounds, fixedOwn_exact fits.1 fits.2 rows] at m
    simp only [mem_map, clip] at m
    rcases m with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [id] <;> omega
  | expanding =>
    rw [ownBounds, expandingOwn, arange_eq (by omega) (by omega)] at m
    simp only [mem_map, mem_replicate, mem_range] at m
    rcases m with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [id] <;> omega
  | ewm => simp [ownBounds, ewmOwn] at m; simp only [id]; omega

theorem le_sum {sizes : List Nat} : ∀ n ∈ sizes, n ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons m ms ih =>
    intro n h
    rw [sum_cons]
    rcases mem_cons.1 h with rfl | h
    · omega
    · have := ih n h; omega

/-- The new function returns what pandas returns, and raises where pandas does. -/
theorem new_eq_old {k : Kind} (low : 0 ≤ k.window) {sizes : List Nat} (rows : sizes.sum ≤ 2^62) :
    newBounds k sizes = oldBounds id (ownBounds k) 0 sizes := by
  rw [newBounds]
  split
  · rfl
  · rename_i h
    rw [not_or, not_or] at h
    have fits : k.Fits := by
      cases k <;> simp only [Kind.Fits, Kind.window] at low h ⊢
      omega
    rw [all_eq_moved fits rows, old_eq_moved id (ownBounds k)
      (fun n m => Nat.pos_of_ne_zero fun z => h.2.2 (z ▸ m))
      (fun n m => own_inside fits (by have := le_sum n m; omega)) (by omega)
      (by simp only [total, map_id]; omega)]

/-! No window leaves its group. -/

/-- The rows of each window, `xs[start:end]`, none if the end is before the start. -/
def windows {α : Type _} (xs : List α) (bounds : List Int × List Int) : List (List α) :=
  zipWith (fun a b => (xs.drop a.toNat).take (b - a).toNat) bounds.1 bounds.2

theorem window_of_group {α : Type _} (l g r : List α) {a b : Int} (ha : 0 ≤ a) (hb : b ≤ g.length) :
    ((l ++ (g ++ r)).drop ((l.length : Int) + a).toNat).take ((l.length : Int) + b - (l.length + a)).toNat
      = (g.drop a.toNat).take (b - a).toNat := by
  rw [show ((l.length : Int) + a).toNat = l.length + a.toNat by omega, ← drop_drop, drop_left,
    show ((l.length : Int) + b - (l.length + a)).toNat = (b - a).toNat by omega]
  by_cases h : a.toNat ≤ g.length
  · rw [drop_append_of_le_length h, take_append_of_le_length (by rw [length_drop]; omega)]
  · rw [show (b - a).toNat = 0 by omega, take_zero, take_zero]

theorem windows_moved {α : Type _} (own : List α → List Int × List Int) {gs : List (List α)}
    (inside : ∀ g ∈ gs, Inside length own g) (pair : ∀ g ∈ gs, (own g).1.length = (own g).2.length)
    (l : List α) :
    windows (l ++ gs.flatten) (moved length own l.length gs)
      = (gs.map fun g => windows g (own g)).flatten := by
  induction gs generalizing l with
  | nil => rfl
  | cons g gs ih =>
    have rest := ih (fun g m => inside g (mem_cons_of_mem _ m)) (fun g m => pair g (mem_cons_of_mem _ m))
      (l ++ g)
    rw [append_assoc, length_append, Int.natCast_add] at rest
    rw [flatten_cons, moved, windows, zipWith_append (by simp [pair g (by simp)]), map_cons,
      flatten_cons]
    congr 1
    rw [windows, zipWith_map]
    have now := inside g (by simp)
    revert now
    simp only [Inside]
    generalize (own g).1 = as
    generalize (own g).2 = bs
    intro now
    induction as generalizing bs with
    | nil => simp
    | cons a as ih =>
      cases bs with
      | nil => simp
      | cons b bs =>
        rw [zipWith_cons_cons, zipWith_cons_cons,
          window_of_group l g _ (now a (by simp)).1 (now b (by simp)).2,
          ih bs fun x m => now x (by simpa using m.imp .inr .inr)]

theorem own_pair {k : Kind} (fits : k.Fits) {n : Nat} (rows : (n : Int) ≤ 2^62) :
    (ownBounds k n).1.length = (ownBounds k n).2.length := by
  cases k with
  | fixed => simp [ownBounds, fixedOwn_exact fits.1 fits.2 rows]
  | expanding => simp [ownBounds, expandingOwn, arange]
  | ewm => rfl

theorem moved_map {α : Type _} (size : α → Nat) (own : Nat → List Int × List Int) (s : Int) (gs : List α) :
    moved id own s (gs.map size) = moved size (fun g => own (size g)) s gs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => simp only [map_cons, moved, id, ih]

/-- In a column with the groups one after another, every window of the new function holds the
rows that it holds in the group alone. So every function `f` of those rows gives the same. -/
theorem same_aggregates {α β : Type _} (f : List α → β) {k : Kind} (fits : k.Fits)
    {gs : List (List α)} (rows : (gs.map length).sum ≤ 2^62) :
    (windows gs.flatten (allBounds k (gs.map length))).map f
      = (gs.map fun g => (windows g (ownBounds k g.length)).map f).flatten := by
  have le : ∀ g ∈ gs, (g.length : Int) ≤ 2^62 := fun g m => by
    have := le_sum _ (mem_map_of_mem (f := length) m); omega
  have := windows_moved (fun g => ownBounds k g.length) (gs := gs)
    (fun g m => own_inside (n := g.length) fits (le g m)) (fun g m => own_pair fits (le g m)) []
  rw [all_eq_moved fits rows, moved_map]
  rw [nil_append] at this
  rw [show ((0 : Int)) = (([] : List α).length : Int) from rfl, this, map_flatten, map_map]
  rfl

/-- The start is never after the end, but for an empty window that is open on both sides. -/
theorem own_ordered {k : Kind} (fits : k.Fits) {n : Nat} (rows : (n : Int) ≤ 2^62)
    (h : ∀ center, k ≠ .fixed 0 center (some .neither)) :
    ∀ p ∈ (ownBounds k n).1.zip (ownBounds k n).2, p.1 ≤ p.2 := by
  cases k with
  | fixed window center closed =>
    rw [ownBounds, fixedOwn_exact fits.1 fits.2 rows]
    simp only [zip_map', mem_map, forall_exists_index, and_imp]
    rintro _ i _ rfl
    have : leftIn closed = false → rightOut closed = true → window ≠ 0 := by
      rintro l r rfl
      cases closed with
      | none => simp [rightOut] at r
      | some c => cases c <;> simp_all [leftIn, rightOut]
    have := fits.1
    simp only [clip, startAt, stopAt]
    cases l : leftIn closed <;> cases r : rightOut closed <;> simp_all <;> omega
  | expanding =>
    rw [ownBounds, expandingOwn, arange_eq (by omega) (by omega)]
    intro p m
    have a := (of_mem_zip m).1
    have b := (of_mem_zip m).2
    simp only [mem_replicate, mem_map, mem_range] at a b
    obtain ⟨_, _, h⟩ := b
    omega
  | ewm => simp [ownBounds, ewmOwn]

/-- That window: two rows, `rolling(0, closed="neither")`. The second starts after its end. -/
example : ownBounds (.fixed 0 false (some .neither)) 2 = ([0, 1], [0, 0]) := by decide

/-! Windows of a time. -/

/-- The new function for groups whose bounds come from pandas' own function `own`:
`np.concatenate(side) + first`, with `first = np.repeat(starts, sizes)`. -/
def timeAll (s : Int) (gs : List γ) : List Int × List Int :=
  let first := rep (startsOf s (gs.map size)) (gs.map size)
  (zipWith (fun x b => i64 (x + b)) (gs.flatMap fun g => (own g).1) first,
   zipWith (fun x b => i64 (x + b)) (gs.flatMap fun g => (own g).2) first)

/-- Whatever `own` is: if its bounds are inside the group, both functions agree. -/
theorem timeAll_eq_moved {gs : List γ} (inside : ∀ g ∈ gs, Inside size own g)
    (count : ∀ g ∈ gs, (own g).1.length = size g ∧ (own g).2.length = size g)
    {s : Int} (low : 0 ≤ s) (high : s + total size gs ≤ 2^62) :
    timeAll size own s gs = moved size own s gs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    have sum : total size (g :: gs) = size g + total size gs := by simp [total]
    have rest := ih (fun g m => inside g (mem_cons_of_mem _ m)) (fun g m => count g (mem_cons_of_mem _ m))
      (s := s + size g) (by omega) (by omega)
    have now := inside g (by simp)
    have len := count g (by simp)
    have side : ∀ {l : List Int}, l.length = size g → (∀ x ∈ l, 0 ≤ x ∧ x ≤ size g) → ∀ r r' : List Int,
        zipWith (fun x b => i64 (x + b)) (l ++ r) (replicate (size g) s ++ r')
          = l.map (s + ·) ++ zipWith (fun x b => i64 (x + b)) r r' := by
      intro l h bounds r r'
      rw [zipWith_append (by simp [h]), zip_same _ l h]
      congr 1
      refine map_congr_left fun x m => ?_
      have := bounds x m
      rw [i64_eq (by omega) (by omega)]; omega
    simp only [timeAll, moved, map_cons, flatMap_cons, starts_cons low (show s + size g ≤ 2^62 by omega),
      rep, ← rest]
    rw [side len.1 fun x m => now x (.inl m), side len.2 fun x m => now x (.inr m)]

/-! `calculate_variable_window_bounds`, indexers.pyx, for one group with the times `t`. Its
numbers are int64 and its loops do not test for overflow. -/

/-- `index[i]`. Nothing tests the place, so outside of the array this is what the memory there
holds: `outside i`, which may be anything. -/
def read (t : List Int) (outside : Int → Int) (i : Int) : Int :=
  if 0 ≤ i ∧ i < t.length then t.getD i.toNat 0 else outside i

/-- `(index[j] - end_bound) * index_growth_sign`. -/
def past (t : List Int) (bound sign : Int) (j : Nat) : Int := i64 (i64 (t.getD j 0 - bound) * sign)

/-- `end[i]` from `end[i - 1]`, not centered. -/
def nextEnd (t : List Int) (outside : Int → Int) (rightIn : Bool) (sign : Int) (i : Nat) (last : Int) :
    Int :=
  let bound := t.getD i 0
  let stop : Int :=
    if read t outside last = bound ∧ rightIn = false then last + 1
    else if i64 (i64 (read t outside last - bound) * sign) ≤ 0 then i + 1
    else last
  if rightIn then stop else stop - 1

/-- The loop for `end[0]` of a centered window: `k` rows from `j` on, `value` until then. -/
def firstCentered (t : List Int) (rightIn : Bool) (sign bound : Int) : Nat → Nat → Int → Int
  | 0, _, value => value
  | k + 1, j, value =>
    if past t bound sign j < 0 then firstCentered t rightIn sign bound k (j + 1) (j + 1)
    else if past t bound sign j = 0 ∧ rightIn = true then
      firstCentered t rightIn sign bound k (j + 1) (j + 1)
    else if 0 ≤ past t bound sign j then j
    else firstCentered t rightIn sign bound k (j + 1) value

/-- The loop for `end[i]` of a centered window: `for j in range(end[i - 1], num_values + 1)`. -/
def nextCentered (t : List Int) (rightIn : Bool) (sign bound : Int) : Nat → Nat → Int → Int
  | 0, _, value => value
  | k + 1, j, value =>
    if j = t.length then nextCentered t rightIn sign bound k (j + 1) j
    else if past t bound sign j = 0 ∧ rightIn = true then
      nextCentered t rightIn sign bound k (j + 1) (j + 1)
    else if 0 ≤ past t bound sign j then j
    else nextCentered t rightIn sign bound k (j + 1) value

/-- `index_growth_sign * window_size`, and its half for a centered window, cut as in C. -/
def reach (window : Int) (center : Bool) (sign : Int) : Int :=
  if center then (i64 (sign * window)).tdiv 2 else i64 (sign * window)

/-- `start[i]` from `start[i - 1]`: the first row whose time is after `start_bound`, or `i`. -/
def nextStart (t : List Int) (back : Int) (leftIn : Bool) (sign : Int) (i last : Nat) : Nat :=
  let bound := i64 (t.getD i 0 - back)
  let bound := if leftIn then i64 (bound - sign) else bound
  ((range' last (i - last)).find? fun j => decide (0 < i64 (i64 (t.getD j 0 - bound) * sign))).getD i

/-- The loop over `i`, for the `k` rows from `i` on. -/
def timeLoop (t : List Int) (outside : Int → Int) (window : Int) (center leftIn rightIn : Bool)
    (sign : Int) : Nat → Nat → Nat → Int → List Int × List Int
  | 0, _, _, _ => ([], [])
  | k + 1, i, first, last =>
    let back := reach window center sign
    let first := nextStart t back leftIn sign i first
    let last :=
      if center then nextCentered t rightIn sign (i64 (t.getD i 0 + back))
        (t.length + 1 - last.toNat) last.toNat (-1)
      else nextEnd t outside rightIn sign i last
    let r := timeLoop t outside window center leftIn rightIn sign k (i + 1) first last
    ((first : Int) :: r.1, last :: r.2)

/-- The function for one group: the starts and the ends. -/
def timeOwn (outside : Int → Int) (window : Int) (center : Bool) (closed : Option Closed)
    (t : List Int) : List Int × List Int :=
  match t.head?, t.getLast? with
  | some first, some last =>
    -- GH 43997: a centered window of odd size is closed on both sides
    let odd := center && window.tmod 2 == 1
    let rightIn := odd || !rightOut closed
    let leftIn := odd || leftIn closed
    let sign := if last < first then -1 else 1
    let stop := if rightIn then 1 else 0
    let stop :=
      if center then firstCentered t rightIn sign (i64 (first + reach window center sign)) t.length 0 stop
      else stop
    let r := timeLoop t outside window center leftIn rightIn sign (t.length - 1) 1 0 stop
    (0 :: r.1, stop :: r.2)
  | _, _ => ([], [])

theorem nextStart_le (t : List Int) (back : Int) (leftIn : Bool) (sign : Int) (i last : Nat) :
    nextStart t back leftIn sign i last ≤ i := by
  simp only [nextStart]
  split <;> (
    generalize h : find? _ (range' last (i - last)) = r
    cases r with
    | none => simp
    | some j =>
      have := mem_range'_1.1 (mem_of_find?_eq_some h)
      simp only [Option.getD_some]; omega)

theorem read_eq {t : List Int} {i : Int} (low : 0 ≤ i) (high : i < t.length) (outside : Int → Int) :
    read t outside i = t.getD i.toNat 0 := by rw [read, ite_eq_left ⟨low, high⟩]

/-- The times rise or fall, and any two of them are less than 2^63 units apart. -/
def Near (t : List Int) : Prop :=
  t.Pairwise (fun a b => a ≤ b ∧ b - a < 2^63) ∨ t.Pairwise (fun a b => b ≤ a ∧ a - b < 2^63)

/-- No earlier time is beyond a later one, in the direction of `sign`, also in int64. -/
def Along (t : List Int) (sign : Int) : Prop :=
  ∀ j i, j ≤ i → i < t.length →
    i64 (i64 (t.getD j 0 - t.getD i 0) * sign) ≤ 0

theorem along {t : List Int} (near : Near t) {first last : Int} (hf : t.head? = some first)
    (hl : t.getLast? = some last) : Along t (if last < first then -1 else 1) := by
  intro j i ji hi
  have get : ∀ k, (h : k < t.length) → t.getD k 0 = t[k] := fun k h => by
    rw [getD_eq_getElem?_getD, getElem?_eq_getElem h]; rfl
  have pos : 0 < t.length := by omega
  have f0 : first = t[0] := by
    rw [head?_eq_getElem?, getElem?_eq_getElem pos] at hf; exact (Option.some.inj hf).symm
  have l0 : last = t[t.length - 1] := by
    rw [getLast?_eq_getElem?, getElem?_eq_getElem (by omega)] at hl; exact (Option.some.inj hl).symm
  rw [get j (by omega), get i hi]
  have both : ∀ {R : Int → Int → Prop}, (∀ x, R x x) → t.Pairwise R → ∀ a b, (h : b < t.length) →
      (ab : a ≤ b) → R (t[a]'(by omega)) t[b] := by
    intro R refl p a b h ab
    rcases Nat.lt_or_eq_of_le ab with lt | rfl
    · exact pairwise_iff_getElem.1 p a b (by omega) h lt
    · exact refl _
  rcases near with p | p
  · have a := both (fun x => by omega) p j i hi ji
    have b := both (fun x => by omega) p 0 (t.length - 1) (by omega) (by omega)
    rw [ite_eq_right (by omega), i64_eq (x := t[j] - t[i]) (by omega) (by omega),
      i64_eq (by omega) (by omega)]
    omega
  · have a := both (fun x => by omega) p j i hi ji
    have b := both (fun x => by omega) p 0 j (by omega) (by omega)
    have c := both (fun x => by omega) p i (t.length - 1) (by omega) (by omega)
    split
    · rw [i64_eq (x := t[j] - t[i]) (by omega) (by omega), i64_eq (by omega) (by omega)]
      omega
    · rw [i64_eq (x := t[j] - t[i]) (by omega) (by omega), i64_eq (by omega) (by omega)]
      omega

theorem firstCentered_inside (t : List Int) (ri : Bool) (sign bound : Int) {k j : Nat} {value : Int}
    (rows : j + k = t.length) (low : 0 ≤ value) (high : value ≤ t.length) :
    0 ≤ firstCentered t ri sign bound k j value ∧ firstCentered t ri sign bound k j value ≤ t.length := by
  induction k generalizing j value with
  | zero => exact ⟨low, high⟩
  | succ k ih =>
    rw [firstCentered]
    have next := ih (j := j + 1) (value := j + 1) (by omega) (by omega) (by omega)
    split
    · exact next
    · split
      · exact next
      · split
        · omega
        · exact ih (by omega) low high

theorem nextCentered_inside (t : List Int) (ri : Bool) (sign bound : Int) {k j : Nat} {value : Int}
    (rows : j + k = t.length + 1) (h : 0 < k ∨ 0 ≤ value ∧ value ≤ t.length) :
    0 ≤ nextCentered t ri sign bound k j value ∧ nextCentered t ri sign bound k j value ≤ t.length := by
  induction k generalizing j value with
  | zero => simpa [nextCentered] using h
  | succ k ih =>
    rw [nextCentered]
    split
    · exact ih (by omega) (.inr (by omega))
    · split
      · exact ih (by omega) (.inr (by omega))
      · split
        · omega
        · exact ih (by omega) (.inl (by omega))

/-- As long as no end is below zero, pandas' loop reads nothing outside of the array: the bounds
do not depend on what is there, and they are inside. The times may be any. -/
theorem loop_inside {t : List Int} (outside other : Int → Int) {window sign : Int} {center li ri : Bool}
    {k i s : Nat} {e : Int} (rows : i + k = t.length) (hi : 0 < i) (low : 0 ≤ e) (top : e ≤ t.length)
    (high : center = false → e + (if ri then 0 else 1) ≤ i)
    (ends : ∀ x ∈ (timeLoop t outside window center li ri sign k i s e).2, 0 ≤ x) :
    timeLoop t other window center li ri sign k i s e = timeLoop t outside window center li ri sign k i s e ∧
    (timeLoop t outside window center li ri sign k i s e).1.length = k ∧
    (timeLoop t outside window center li ri sign k i s e).2.length = k ∧
    ∀ x, x ∈ (timeLoop t outside window center li ri sign k i s e).1 ∨
      x ∈ (timeLoop t outside window center li ri sign k i s e).2 → 0 ≤ x ∧ x ≤ t.length := by
  induction k generalizing i s e with
  | zero => exact ⟨rfl, rfl, rfl, by simp [timeLoop]⟩
  | succ k ih =>
    have start := nextStart_le t (reach window center sign) li sign i s
    obtain ⟨e', here, there, top', high'⟩ : ∃ e',
        (if center then nextCentered t ri sign (i64 (t.getD i 0 + reach window center sign))
          (t.length + 1 - e.toNat) e.toNat (-1) else nextEnd t outside ri sign i e) = e' ∧
        (if center then nextCentered t ri sign (i64 (t.getD i 0 + reach window center sign))
          (t.length + 1 - e.toNat) e.toNat (-1) else nextEnd t other ri sign i e) = e' ∧
        e' ≤ t.length ∧ (center = false → e' + (if ri then 0 else 1) ≤ (i + 1 : Nat)) := by
      cases center with
      | true =>
        have := nextCentered_inside t ri sign (i64 (t.getD i 0 + reach window true sign))
          (k := t.length + 1 - e.toNat) (j := e.toNat) (value := -1) (by omega) (.inl (by omega))
        exact ⟨_, rfl, rfl, this.2, by simp⟩
      | false =>
        have high := high rfl
        have he : e ≤ i := by split at high <;> omega
        have bound : nextEnd t outside ri sign i e + (if ri then 0 else 1) ≤ (i + 1 : Nat) := by
          simp only [nextEnd]
          generalize i64 _ = past
          cases ri <;> simp at high ⊢
          · split
            · omega
            · split <;> omega
          · split <;> omega
        refine ⟨_, rfl, ?_, ?_, fun _ => bound⟩
        · simp only [Bool.false_eq_true, ite_false, nextEnd, read_eq low (show e < t.length by omega)]
        · simp only [Bool.false_eq_true, ite_false]
          split at bound <;> omega
    simp only [timeLoop, here, there] at ends ⊢
    obtain ⟨same, a, b, c⟩ := ih (s := nextStart t (reach window center sign) li sign i s) (e := e')
      (by omega) (by omega) (ends e' (by simp)) top' high' (fun x m => ends x (mem_cons_of_mem _ m))
    refine ⟨by rw [same], by simp [a], by simp [b], ?_⟩
    have := ends e' (by simp)
    intro x m
    simp only [mem_cons] at m
    rcases m with (rfl | m) | (rfl | m)
    · omega
    · exact c x (.inl m)
    · omega
    · exact c x (.inr m)

/-- Times that rise or fall and lie near each other give no end below zero. -/
theorem loop_ends {t : List Int} (outside : Int → Int) {window sign : Int} {center li ri : Bool}
    (h : center = false → Along t sign) {k i s : Nat} {e : Int} (rows : i + k = t.length)
    (low : 0 ≤ e) (high : center = false → e + (if ri then 0 else 1) ≤ i) (top : e ≤ t.length) :
    ∀ x ∈ (timeLoop t outside window center li ri sign k i s e).2, 0 ≤ x := by
  induction k generalizing i s e with
  | zero => simp [timeLoop]
  | succ k ih =>
    simp only [timeLoop, mem_cons]
    rintro x (rfl | m)
    · cases center with
      | true =>
        exact (nextCentered_inside t ri sign _ (k := t.length + 1 - e.toNat) (j := e.toNat) (value := -1)
          (by omega) (.inl (by omega))).1
      | false =>
        have high := high rfl
        have he : e ≤ i := by split at high <;> omega
        have order := h rfl e.toNat i (by omega) (by omega)
        simp only [Bool.false_eq_true, ite_false, nextEnd, read_eq low (show e < t.length by omega), order,
          ite_true]
        cases ri <;> simp
        · split <;> omega
        · omega
    · cases center with
      | true =>
        have := nextCentered_inside t ri sign (i64 (t.getD i 0 + reach window true sign))
          (k := t.length + 1 - e.toNat) (j := e.toNat) (value := -1) (by omega) (.inl (by omega))
        exact ih (by omega) this.1 (by simp) this.2 x m
      | false =>
        have high := high rfl
        have he : e ≤ i := by split at high <;> omega
        have order := h rfl e.toNat i (by omega) (by omega)
        have next : 0 ≤ nextEnd t outside ri sign i e ∧
            nextEnd t outside ri sign i e + (if ri then 0 else 1) ≤ (i + 1 : Nat) := by
          simp only [nextEnd, read_eq low (show e < t.length by omega), order, ite_true]
          cases ri <;> simp at high ⊢
          · split <;> omega
          · omega
        exact ih (by omega) next.1 (fun _ => next.2) (by have := next.2; split at this <;> omega) x m

/-- The first end is inside, for any times. -/
theorem first_end (t : List Int) (pos : 0 < t.length) (center ri : Bool) (sign bound : Int) :
    0 ≤ (if center then firstCentered t ri sign bound t.length 0 (if ri then 1 else 0)
        else if ri then 1 else 0) ∧
    (if center then firstCentered t ri sign bound t.length 0 (if ri then 1 else 0)
        else if ri then 1 else 0) ≤ t.length ∧
    (center = false → (if center then firstCentered t ri sign bound t.length 0 (if ri then 1 else 0)
        else if ri then 1 else 0) + (if ri then 0 else 1) ≤ ((1 : Nat) : Int)) := by
  cases center with
  | true =>
    have := firstCentered_inside t ri sign bound (k := t.length) (j := 0) (value := if ri then 1 else 0)
      (by omega) (by split <;> omega) (by split <;> omega)
    exact ⟨this.1, this.2, by simp⟩
  | false => cases ri <;> simp <;> omega

/-- If no end is below zero, the bounds of pandas' function are inside the group and do not
depend on the memory around the array. -/
theorem timeOwn_inside (outside other : Int → Int) (window : Int) (center : Bool) (closed : Option Closed)
    {t : List Int} (ends : ∀ x ∈ (timeOwn outside window center closed t).2, 0 ≤ x) :
    timeOwn other window center closed t = timeOwn outside window center closed t ∧
    (timeOwn outside window center closed t).1.length = t.length ∧
    (timeOwn outside window center closed t).2.length = t.length ∧
    ∀ x, x ∈ (timeOwn outside window center closed t).1 ∨ x ∈ (timeOwn outside window center closed t).2 →
      0 ≤ x ∧ x ≤ t.length := by
  cases hf : t.head? with
  | none =>
    obtain rfl := head?_eq_none_iff.1 hf
    exact ⟨rfl, rfl, rfl, by simp [timeOwn]⟩
  | some first =>
    have pos : 0 < t.length := by cases t <;> simp_all
    cases hl : t.getLast? with
    | none => simp [getLast?_eq_none_iff.1 hl] at pos
    | some last =>
      simp only [timeOwn, hf, hl] at ends ⊢
      have stop := first_end t pos center (center && window.tmod 2 == 1 || !rightOut closed)
        (if last < first then -1 else 1) (i64 (first + reach window center (if last < first then -1 else 1)))
      obtain ⟨same, a, b, c⟩ := loop_inside outside other (by omega) (by omega) stop.1 stop.2.1 stop.2.2
        (fun x m => ends x (mem_cons_of_mem _ m))
      refine ⟨by rw [same], by simp only [length_cons, a]; omega, by simp only [length_cons, b]; omega, ?_⟩
      intro x m
      simp only [mem_cons] at m
      rcases m with (rfl | m) | (rfl | m)
      · omega
      · exact c x (.inl m)
      · exact ⟨stop.1, stop.2.1⟩
      · exact c x (.inr m)

/-- Whatever is in memory, the ends are at least minus the number of rows. -/
theorem loop_low {t : List Int} (outside : Int → Int) {window sign : Int} {center li ri : Bool}
    {k i s : Nat} {e : Int} (rows : i + k = t.length) (low : -(i : Int) ≤ e) (top : e ≤ t.length)
    (high : center = false → e ≤ i) (pos : center = true → 0 ≤ e) :
    ∀ x ∈ (timeLoop t outside window center li ri sign k i s e).2, -(t.length : Int) ≤ x ∧ x ≤ t.length := by
  induction k generalizing i s e with
  | zero => simp [timeLoop]
  | succ k ih =>
    simp only [timeLoop, mem_cons]
    cases center with
    | true =>
      have pos := pos rfl
      have := nextCentered_inside t ri sign (i64 (t.getD i 0 + reach window true sign))
        (k := t.length + 1 - e.toNat) (j := e.toNat) (value := -1) (by omega) (.inl (by omega))
      rintro x (rfl | m)
      · exact ⟨by first | omega | (simp only [ite_true]; omega), this.2⟩
      · exact ih (by omega) (by first | omega | (simp only [ite_true]; omega)) this.2 (by simp) (fun _ => this.1) x m
    | false =>
      have high := high rfl
      have next : -((i + 1 : Nat) : Int) ≤ nextEnd t outside ri sign i e ∧
          nextEnd t outside ri sign i e ≤ (i + 1 : Nat) := by
        simp only [nextEnd]
        generalize i64 _ = past
        cases ri <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
          (repeat' split) <;> omega
      rintro x (rfl | m)
      · exact ⟨by first | omega | (simp only [Bool.false_eq_true, ite_false]; omega),
          by first | omega | (simp only [Bool.false_eq_true, ite_false]; omega)⟩
      · exact ih (by omega) next.1 (by first | omega | (simp only [Bool.false_eq_true, ite_false]; omega)) (fun _ => next.2)
          (by simp) x m

/-- The new function moves the ends first and then looks for one below the start of its group. That
finds the same ends as looking for one below zero before, also if pandas read outside of its array. -/
theorem moved_test (outside : Int → Int) (window : Int) (center : Bool) (closed : Option Closed)
    {t : List Int} {s : Int} (low : 0 ≤ s) (high : s + t.length ≤ 2^62) :
    ∀ x ∈ (timeOwn outside window center closed t).2, i64 (x + s) < s ↔ x < 0 := by
  intro x m
  have bounds : -(t.length : Int) ≤ x ∧ x ≤ t.length := by
    cases hf : t.head? with
    | none => simp [timeOwn, hf] at m
    | some first =>
      have pos : 0 < t.length := by cases t <;> simp_all
      cases hl : t.getLast? with
      | none => simp [getLast?_eq_none_iff.1 hl] at pos
      | some last =>
        simp only [timeOwn, hf, hl] at m
        have stop := first_end t pos center (center && window.tmod 2 == 1 || !rightOut closed)
          (if last < first then -1 else 1) (i64 (first + reach window center (if last < first then -1 else 1)))
        rcases mem_cons.1 m with rfl | m
        · exact ⟨by omega, stop.2.1⟩
        · exact loop_low outside (by omega) (by omega) stop.2.1
            (fun h => by
              have := stop.2.2 h
              have : (0 : Int) ≤ if (center && window.tmod 2 == 1 || !rightOut closed) = true then 0 else 1 := by
                split <;> omega
              omega) (fun _ => stop.1) x m
  rw [i64_eq (by omega) (by omega)]
  omega

/-- One group: its times, and what lies around them in memory, in the array of its own that
pandas makes and in the long array of the new function. -/
structure Group where
  times : List Int
  apart : Int → Int
  within : Int → Int

def Group.rows (g : Group) : Nat := g.times.length

/-- pandas, for windows of a time. -/
def oldTimes (window : Int) (center : Bool) (closed : Option Closed) (gs : List Group) :
    Option (List Int × List Int) :=
  oldBounds Group.rows (fun g => timeOwn g.apart window center closed g.times) 0 gs

/-- `get_window_bounds` in grouped_windows.py for windows of a time. It compares the moved ends with
the start of their group. `moved_test` says that this is the test for an end below zero here. -/
def newTimes (window : Int) (center : Bool) (closed : Option Closed) (gs : List Group) :
    Option (List Int × List Int) :=
  if 2^62 < window ∨ gs.length = 0 ∨ ∃ g ∈ gs, g.rows = 0 then oldTimes window center closed gs
  else if ∃ g ∈ gs, ∃ x ∈ (timeOwn g.within window center closed g.times).2, x < 0 then
    oldTimes window center closed gs
  else some (timeAll Group.rows (fun g => timeOwn g.within window center closed g.times) 0 gs)

theorem bounds_congr {own own' : γ → List Int × List Int} {gs : List γ} (h : ∀ g ∈ gs, own g = own' g)
    (s : Int) : oldBounds size own s gs = oldBounds size own' s gs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [oldBounds, h g (by simp), ih fun g m => h g (mem_cons_of_mem _ m)]

/-- Windows of a time: the new function returns what pandas returns, for any times, any window
and whatever lies around the arrays. Where pandas' loop reads outside of its array, `apart` is the
same on both sides: this says that both run the same function, not that two runs of it agree. -/
theorem time_windows (window : Int) (center : Bool) (closed : Option Closed) {gs : List Group}
    (rows : total Group.rows gs ≤ 2^62) :
    newTimes window center closed gs = oldTimes window center closed gs := by
  rw [newTimes]
  split
  · rfl
  · rename_i some_rows
    rw [not_or, not_or] at some_rows
    split
    · rfl
    · rename_i ends
      have all := fun g m => timeOwn_inside g.within g.apart window center closed (t := g.times)
        fun x mx => Int.not_lt.1 fun neg => ends ⟨g, m, x, mx, neg⟩
      have inside : ∀ g ∈ gs, Inside Group.rows
          (fun g => timeOwn g.within window center closed g.times) g := fun g m => (all g m).2.2.2
      rw [oldTimes, bounds_congr Group.rows fun g m => (all g m).1,
        old_eq_moved Group.rows _ (fun g m => Nat.pos_of_ne_zero fun z => some_rows.2.2 ⟨g, m, z⟩) inside
          (by omega) (by omega),
        timeAll_eq_moved Group.rows _ inside (fun g m => ⟨(all g m).2.1, (all g m).2.2.1⟩)
          (by omega) (by omega)]

/-- For times that rise or fall and lie near each other, and for all centered windows, no end is
below zero, so the old function does not run. -/
theorem near_times (outside : Int → Int) (window : Int) (center : Bool) (closed : Option Closed)
    {t : List Int} (near : center = false → Near t) :
    ∀ x ∈ (timeOwn outside window center closed t).2, 0 ≤ x := by
  cases hf : t.head? with
  | none => simp [timeOwn, hf]
  | some first =>
    have pos : 0 < t.length := by cases t <;> simp_all
    cases hl : t.getLast? with
    | none => simp [getLast?_eq_none_iff.1 hl] at pos
    | some last =>
      simp only [timeOwn, hf, hl]
      have stop := first_end t pos center (center && window.tmod 2 == 1 || !rightOut closed)
        (if last < first then -1 else 1) (i64 (first + reach window center (if last < first then -1 else 1)))
      intro x m
      rcases mem_cons.1 m with rfl | m
      · exact stop.1
      · exact loop_ends outside (fun hc => along (near hc) hf hl) (by omega) stop.1 stop.2.2 stop.2.1 x m

/-- 1900-01-01 and 2262-01-01 in nanoseconds. -/
def far : List Int := [-2208988800000000000, 9214646400000000000]

/-- Without the test for an end below zero, as in revision 15486628: times more than 2^63 units
apart, and `rolling("1D", closed="left")`. The difference wraps, and the end of the second window
is -1. pandas takes -1 as the last place, the end of the group. Adding the start of the group to
it gives another end, here one in the group before. -/
theorem untested_ends_differ :
    let gs : List Group := [⟨far, fun _ => 0, fun _ => 0⟩, ⟨far, fun _ => 0, fun _ => 0⟩]
    timeOwn (fun _ => 0) 86400000000000 false (some .left) far = ([0, 0], [0, -1]) ∧
    oldTimes 86400000000000 false (some .left) gs = some ([0, 0, 2, 2], [0, 2, 2, 4]) ∧
    timeAll Group.rows (fun g => timeOwn g.within 86400000000000 false (some .left) g.times) 0 gs
      = ([0, 0, 2, 2], [0, -1, 2, 1]) := by
  decide

/-- Taking the size of the group for an end of -1 is not enough. With three rows pandas then reads
the time before its array, and the result depends on what is there. -/
theorem memory_matters :
    let t := far ++ [9214646400000000000]
    timeOwn (fun _ => 0) 86400000000000 false (some .left) t = ([0, 0, 0], [0, -1, 2]) ∧
    timeOwn (fun _ => -2208988800000000000) 86400000000000 false (some .left) t = ([0, 0, 0], [0, -1, -2]) := by
  decide

/-! Wrong variants. -/

/-- Without the cut at the start of the group, a window reaches into the group before. -/
theorem uncut_differs :
    let start := (arange 1 3).map fun e => i64 (e - 2)
    zipWith max start (replicate 2 0) ≠ (allBounds (.fixed 2 false none) [1, 1]).1 := by decide

/-- A centered window needs the cut at the end of its group too. -/
theorem uncut_end_differs :
    let start := (arange 2 4).map fun e => i64 (e - 3)
    (zipWith max start (rep (startsOf 0 [1, 1]) [1, 1]), arange 2 4)
      ≠ allBounds (.fixed 3 true none) [1, 1] := by decide

end AsIf.Optimizations.GroupWindows
