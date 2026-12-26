import AsIf.Semantics.Window
import AsIf.Optimizations.Preimage
import AsIf.Optimizations.SquareMean

/-!
A parallel sum can settle a decision even when it cannot settle the mean.
Compile a Boolean filter through a chain of rounded binary32 operations,
binary32 narrowing and binary64 division. The compiled tests operate on the
unsigned binary64 sum word. They do not require a monotone Boolean result.

Only this final decision is observed. Squares round to binary32 before
widening. The serial sum and division round to binary64. Every operation
rounds to nearest, ties to even, with gradual underflow. Excludes input NaNs,
flags and traps. This is a value proof, with no assumption about the cost
of compiling a filter or executing a fallback.
-/

namespace AsIf.Optimizations.ObservedMean

open Format Observation OrderedMean

variable {n t : Nat}

/-- Form once per length and observer. A zero or infinite cut is allowed. -/
def compile (n : Nat) (ops : List Preimage.Op) (f : Filter) : Filter :=
  f.pull fun y =>
    Filter.firstAbove binary64.inf (mean (count n)) (Preimage.pull binary32 ops y)

def observe (ops : List Preimage.Op) (f : Filter) (m : Nat) : Bool :=
  f.atRank (Preimage.run binary32 ops m)

theorem compile_eq (ops : List Preimage.Op) (f : Filter)
    (hn : 0 < n) (limit : n ≤ 2^53) {s : Nat} (hs : s ≤ binary64.inf) :
    (compile n ops f).atRank s = observe ops f (mean (count n) s) := by
  obtain ⟨pos, fin, _⟩ := count_exact hn limit
  have mono : ∀ i j, i ≤ j → j ≤ binary64.inf → mean (count n) i ≤ mean (count n) j :=
    fun _ _ ij hj => mean_mono pos fin ij hj
  apply Filter.pull_eval
  intro y
  exact (Filter.firstAbove_iff mono hs _).trans
    (Preimage.run_iff binary32 ops y (mean_bound pos fin hs)).symm

def lower (n t : Nat) := t - (n-1)
def upper (n t : Nat) := min (t + (n-1)) binary64.inf

def possible (n t s : Nat) := lower n t ≤ s ∧ s ≤ upper n t

def table (n : Nat) (ops : List Preimage.Op) (f : Filter) : Filter.Table :=
  (compile n ops f).prepare binary64.inf

/-- The table is independent of t. Its entries can be reused on any
row with the same n and the same observer. -/
def guard (n t : Nat) (ops : List Preimage.Op) (f : Filter) : Option Bool :=
  ((table n ops f).resolve (lower n t) (upper n t)).toOption

/-- Compile all centers for this observer and length. The resulting
tree branches only on integer comparisons against the center word. -/
def decision (n : Nat) (ops : List Preimage.Op) (f : Filter) :=
  (compile n ops f).windowTree binary64.inf binary64.inf (lower n) (upper n)

theorem window (n : Nat) : Filter.Window binary64.inf binary64.inf (lower n) (upper n) := by
  constructor <;> intros <;> simp only [lower, upper] <;> omega

theorem decision_eq (ops : List Preimage.Op) (f : Filter) (ht : t ≤ binary64.inf) :
    ThresholdTree.run t (decision n ops f) = guard n t ops f :=
  (window n).correct (compile n ops f) ht

/-- Optimal size and depth for the three-way guard as a function of
the center, as distinct from the Boolean function of the serial sum. -/
theorem decision_minimum (ops : List Preimage.Op) (f : Filter)
    (g : ThresholdTree (Option Bool))
    (eq : ∀ t ≤ binary64.inf, ThresholdTree.run t g = guard n t ops f) :
    (decision n ops f).tests.length ≤ g.tests.length ∧ (decision n ops f).depth ≤ g.depth :=
  (window n).minimum (compile n ops f) g eq

/-- Accepts every decision forced by the distance interval. The converse
makes no claim that all the words in that interval are reachable sums. -/
theorem guard_exact (ops : List Preimage.Op) (f : Filter)
    (hn : 0 < n) (limit : n ≤ 2^53) (ht : t ≤ binary64.inf) :
    Exact (possible n t) (fun s => observe ops f (mean (count n) s)) (guard n t ops f) := by
  have valid : lower n t ≤ upper n t := by unfold lower upper; omega
  intro b
  rw [guard, table, Filter.resolve_exact _ valid (Nat.min_le_right ..) b]
  have same (s : Nat) (h : possible n t s) :=
    compile_eq ops f hn limit (Nat.le_trans h.2 (Nat.min_le_right ..))
  exact ⟨fun h s hs => (same s hs).symm.trans (h s hs),
         fun h s hs => (same s hs).trans (h s hs)⟩

/-- A rejection has a local explanation. The two adjacent sums need
neither yield adjacent mean words nor correspond to actual permutations. -/
theorem ambiguity (ops : List Preimage.Op) (f : Filter) {k : Nat}
    (hn : 0 < n) (limit : n ≤ 2^53) (ht : t ≤ binary64.inf)
    (no : (table n ops f).resolve (lower n t) (upper n t) = .error k) :
    possible n t k ∧ possible n t (k+1) ∧
      observe ops f (mean (count n) k) ≠ observe ops f (mean (count n) (k+1)) := by
  have hi : upper n t ≤ binary64.inf := Nat.min_le_right ..
  have valid : lower n t ≤ upper n t := by unfold lower upper; omega
  obtain ⟨l, r, diff⟩ := Filter.refusal valid hi no
  refine ⟨⟨l, by omega⟩, ⟨by omega, r⟩, ?_⟩
  rwa [compile_eq ops f hn limit (s := k) (by omega),
       compile_eq ops f hn limit (s := k+1) (by omega)] at diff

theorem minimum (ops : List Preimage.Op) (f g : Filter)
    (hn : 0 < n) (limit : n ≤ 2^53)
    (eq : ∀ s ≤ binary64.inf, g.atRank s = observe ops f (mean (count n) s)) :
    (table n ops f).rows.length ≤ g.edges.length :=
  Filter.minimum fun s h => (compile_eq ops f hn limit h).trans (eq s h).symm

/-- The serial execution witnesses that the set of possible words is
nonempty. The tree may group the widened squares in any order. -/
theorem correct (ops : List Preimage.Op) (f : Filter) {xs ys : List Nat}
    (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf)
    (hn : 0 < xs.length) (limit : xs.length ≤ 2^53)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t) :
    finish (guard xs.length t ops f) (fun _ => observe ops f (SquareMean.reference xs)) =
      observe ops f (SquareMean.reference xs) := by
  have serial := OrderDistance.serial (f := binary64) (xs := xs.map SquareMean.term) (by
    intro w hw
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hw
    exact SquareMean.term_bound (input x mem))
  obtain ⟨le, ge⟩ := OrderDistance.distance serial tree perm
  rw [List.length_map] at le ge
  exact (guard_exact ops f hn limit tree.bound).finish_eq
    ⟨Nat.sub_le_iff_le_add.mpr ge, Nat.le_min.mpr ⟨le, serial.bound⟩⟩

end AsIf.Optimizations.ObservedMean
