import AsIf.Optimizations.LineBatch
import AsIf.Semantics.Observation

/-!
Changing which lines share a buffer can change which writes an input sees.
An input word has just two possible sources: its initial value and the unique
output at that storage location. `Snapshot.equation` derives this description
from the semantics of a loop over buffers. The layout uses identities of
storage cells, so two virtual mappings of the same word use the same address.

The contract fixes a deterministic operation on one line. Different turns
may use different scratch contents and visit orders. Values outside the
width of a line, intermediate states, exceptions and allocation failure are
not observable. Each turn reads all its inputs before doing any writes.
-/

namespace AsIf.Optimizations.LineBatch

/-- Number of lines in the completed buffers at the read of zero-based row `j`.
We use it only for `j < counts.sum`. -/
def completed : List Nat → Nat → Nat
  | [], _ => 0
  | n :: ns, j => if j < n then 0 else n + completed ns (j - n)

theorem completed_le (ns : List Nat) (j : Nat) : completed ns j ≤ j := by
  induction ns generalizing j with
  | nil => simp [completed]
  | cons n ns ih =>
    rw [completed]
    have := ih (j - n)
    split <;> omega

/-- One address per cell, extended with fresh labels past the last row if
necessary. Source injectivity is needed only for an impulse witness. -/
structure Layout (ι : Type) (w : Nat) where
  src : Nat → Fin w → ι
  dst : Nat → Fin w → ι
  unique : ∀ {i j k l}, dst i k = dst j l → i = j ∧ k = l

abbrev Turn (ι α : Type) := Nat → (ι → α) → Nat → Nat → ι → α

namespace Layout

variable {ι α : Type} {w : Nat} (d : Layout ι w)

def Written (lo hi : Nat) (a : ι) :=
  ∃ j, lo ≤ j ∧ j < hi ∧ ∃ k, d.dst j k = a

/-- One bit for each source location: has its writer already finished? -/
def visible (ns : List Nat) (j : Nat) (k : Fin w) :=
  d.Written 0 (completed ns j) (d.src j k)

theorem split {a : ι} {i j k : Nat} (lo : i ≤ j) (hi : j ≤ k) :
    d.Written i k a ↔ d.Written i j a ∨ d.Written j k a := by
  constructor
  · rintro ⟨r, l, h, e⟩
    by_cases cut : r < j
    · exact .inl ⟨r, l, cut, e⟩
    · exact .inr ⟨r, by omega, h, e⟩
  · rintro (⟨r, l, h, e⟩ | ⟨r, l, h, e⟩) <;> exact ⟨r, by omega, by omega, e⟩

theorem later {a : ι} {i j k v : Nat} (prior : d.Written i j a) (le : j ≤ k) :
    ¬ d.Written k v a := by
  obtain ⟨r, _, h, p, rfl⟩ := prior
  rintro ⟨q, l, _, b, e⟩
  have := (d.unique e).1
  omega

open Classical in
noncomputable def readAt (s result : ι → α) (lo hi : Nat) (a : ι) :=
  if d.Written lo hi a then result a else s a

end Layout

/-- The only assumptions on the implementation of a single turn. -/
structure Snapshot {ι α : Type} {w : Nat} (d : Layout ι w)
    (F : (Fin w → α) → Fin w → α) (step : Turn ι α) : Prop where
  keep : ∀ t s a n x, ¬ d.Written a (a + n) x → step t s a n x = s x
  give : ∀ t s a n j, j < n → ∀ k, step t s a n (d.dst (a + j) k) =
    F (s ∘ d.src (a + j)) k

namespace Snapshot

variable {ι α : Type} {w : Nat} {d : Layout ι w}
  {F : (Fin w → α) → Fin w → α} {step : Turn ι α}

theorem untouched (h : Snapshot d F step) (ns : List Nat) (t a : Nat) (s : ι → α) (x : ι)
    (no : ¬ d.Written a (a + ns.sum) x) : turns step t ns a s x = s x := by
  induction ns generalizing s t a with
  | nil => rfl
  | cons n ns ih =>
    rw [List.sum_cons, ← Nat.add_assoc, d.split (Nat.le_add_right a n)
      (Nat.le_add_right _ ns.sum), not_or] at no
    rw [turns, ih _ _ _ no.2, h.keep _ _ _ _ _ no.1]

private theorem advance (h : Snapshot d F step) (ns : List Nat) (t a n m : Nat)
    (s : ι → α) (x : ι) :
    let b := step t s a n
    let r := turns step (t + 1) ns (a + n) b
    d.readAt b r (a + n) (a + n + m) x = d.readAt s r a (a + n + m) x := by
  dsimp only
  unfold Layout.readAt
  have cut := @Layout.split _ _ d x a (a+n) (a+n+m) (by omega) (by omega)
  by_cases later : d.Written (a+n) (a+n+m) x
  · rw [ite_eq_left later, ite_eq_left (cut.mpr (.inr later))]
  rw [ite_eq_right later]
  by_cases early : d.Written a (a+n) x
  · rw [ite_eq_left (cut.mpr (.inl early)), h.untouched _ _ _ _ _ (d.later early (Nat.le_refl _))]
  · rw [ite_eq_right (by rw [cut]; exact not_or.mpr ⟨early,later⟩), h.keep _ _ _ _ _ early]

/-- Read an output directly from the input visible to its producer. Although
`readAt` mentions the final state, it can use only strictly earlier rows. -/
theorem equation (h : Snapshot d F step) (ns : List Nat) (t a : Nat) (s : ι → α)
    (j : Nat) (hj : j < ns.sum) (k : Fin w) :
    let r := turns step t ns a s
    r (d.dst (a + j) k) =
      F (d.readAt s r a (a + completed ns j) ∘ d.src (a + j)) k := by
  induction ns generalizing t a s j with
  | nil => simp at hj
  | cons n ns ih =>
    rw [List.sum_cons] at hj
    dsimp only
    rw [turns]
    by_cases first : j < n
    · rw [completed, ite_eq_left first, Nat.add_zero]
      have hit : d.Written a (a + n) (d.dst (a + j) k) :=
        ⟨_, by omega, by omega, k, rfl⟩
      rw [h.untouched _ _ _ _ _ (d.later hit (Nat.le_refl _)), h.give _ _ _ _ _ first]
      have empty (r : ι → α) : d.readAt s r a a = s := by
        funext b
        unfold Layout.readAt
        exact ite_eq_right (by rintro ⟨_, _, _, _⟩; omega)
      simp only [Nat.add_zero, empty]
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt first)
      rw [completed, ite_eq_right first, Nat.add_sub_cancel_left, ← Nat.add_assoc,
        ← Nat.add_assoc, ih _ _ _ q (by omega)]
      apply congrArg (fun y => F y k)
      funext i
      exact h.advance ns t a n _ s _

theorem at_row (h : Snapshot d F step) (ns : List Nat) (s : ι → α)
    (j : Nat) (hj : j < ns.sum) :
    let r := turns step 0 ns 0 s
    r ∘ d.dst j = F (d.readAt s r 0 (completed ns j) ∘ d.src j) := by
  dsimp only
  funext k
  simpa only [Nat.zero_add, Function.comp_apply] using h.equation ns 0 0 s j hj k

/-- Two schedules can swap arbitrary buffer boundaries if all the inputs
retain their sources. Equality covers even the cells outside the output. -/
theorem same {other : Turn ι α} (h : Snapshot d F step) (g : Snapshot d F other)
    {ns ms : List Nat} (total : ns.sum = ms.sum)
    (retain : ∀ j < ns.sum, ∀ k, d.visible ns j k ↔ d.visible ms j k) (s : ι → α) :
    turns step 0 ns 0 s = turns other 0 ms 0 s := by
  have rows (j : Nat) (hj : j < ns.sum) :
      turns step 0 ns 0 s ∘ d.dst j = turns other 0 ms 0 s ∘ d.dst j := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      rw [h.at_row ns s j hj, g.at_row ms s j (by omega)]
      apply congrArg F
      funext k
      simp only [Function.comp_apply, Layout.readAt]
      have eq := retain j hj k
      unfold Layout.visible at eq
      by_cases hit : d.Written 0 (completed ns j) (d.src j k)
      · rw [ite_eq_left hit, ite_eq_left (eq.mp hit)]
        obtain ⟨r, _, lt, i, e⟩ := hit
        rw [← e]
        have before := Nat.lt_of_lt_of_le lt (completed_le ns j)
        exact congrFun (ih r before (by omega)) i
      · rw [ite_eq_right hit, ite_eq_right (mt eq.mpr hit)]
  funext x
  by_cases hit : d.Written 0 (0 + ns.sum) x
  · obtain ⟨r, _, lt, i, rfl⟩ := hit
    exact congrFun (rows r (by omega)) i
  rw [h.untouched _ _ _ _ _ hit, g.untouched _ _ _ _ _ (by rw [← total]; exact hit)]

end Snapshot

/-- Choose a background word and a marker. A line of background words
stays fixed. Replacing any one word by the marker changes some output. -/
structure Sensitive {α : Type} {w : Nat} (F : (Fin w → α) → Fin w → α)
    (base mark : α) : Prop where
  zero : F (fun _ => base) = fun _ => base
  spot : ∀ k, F (fun i => if i = k then mark else base) ≠ fun _ => base

namespace Layout

variable {ι α : Type} {w : Nat} (d : Layout ι w)

def Independent : Prop :=
  ∀ ⦃j k r i⦄, d.src j k = d.src r i → j = r ∧ k = i

open Classical in
noncomputable def impulse (base mark : α) (j : Nat) (k : Fin w) (a : ι) :=
  if a = d.src j k then mark else base

end Layout

namespace Snapshot

variable {ι α : Type} {w : Nat} {d : Layout ι w}
  {F : (Fin w → α) → Fin w → α} {step : Turn ι α} {base mark : α}

/-- A single mark at a disputed location is a distinguishing input.
Every earlier output is background, even with chains of overlapping writes. -/
theorem pulse (h : Snapshot d F step) (src : d.Independent) (sense : Sensitive F base mark)
    (ns : List Nat) (j : Nat) (hj : j < ns.sum) (k : Fin w) :
    (turns step 0 ns 0 (d.impulse base mark j k) ∘ d.dst j = fun _ => base) ↔
      d.visible ns j k := by
  let s := d.impulse base mark j k
  let r := turns step 0 ns 0 s
  have early (a : Nat) (lt : a < j) : r ∘ d.dst a = fun _ => base := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      change turns step 0 ns 0 s ∘ d.dst a = _
      rw [h.at_row ns s a (by omega)]
      refine (congrArg F ?_).trans sense.zero
      funext i
      simp only [Function.comp_apply, Layout.readAt]
      split
      · next hit =>
        obtain ⟨b, _, before, q, e⟩ := hit
        rw [← e]
        have small := Nat.lt_of_lt_of_le before (completed_le ns a)
        exact congrFun (ih b small (by omega)) q
      · unfold s Layout.impulse
        exact ite_eq_right fun e => (Nat.ne_of_lt lt) (src e).1
  have hidden (i : Fin w) (hit : d.visible ns j i) : r (d.src j i) = base := by
    obtain ⟨b, _, lt, q, e⟩ := hit
    rw [← e]
    exact congrFun (early b (Nat.lt_of_lt_of_le lt (completed_le ns j))) q
  have away (i : Fin w) (ne : i ≠ k) :
      d.readAt s r 0 (completed ns j) (d.src j i) = base := by
    unfold Layout.readAt
    split
    · exact hidden i ‹_›
    · unfold s Layout.impulse
      exact ite_eq_right fun e => ne (src e).2
  rw [h.at_row ns _ j hj]
  constructor
  · intro hz
    by_cases hit : d.visible ns j k
    · exact hit
    apply False.elim
    apply sense.spot k
    refine Eq.trans (congrArg F ?_) hz
    funext i
    by_cases same : i = k
    · subst i
      unfold Function.comp Layout.readAt
      unfold Layout.visible at hit
      rw [ite_eq_left rfl, ite_eq_right hit]
      simp [Layout.impulse]
    · rw [ite_eq_right same]
      exact (away i same).symm
  · intro hit
    refine (congrArg F ?_).trans sense.zero
    funext i
    by_cases same : i = k
    · subst i
      unfold Function.comp Layout.readAt
      unfold Layout.visible at hit
      rw [ite_eq_left hit]
      exact hidden k hit
    exact away i same

/-- An exact criterion, including partially overlapping layouts. `same`
gives the forward optimization rule without the assumptions about markers. -/
theorem same_iff {other : Turn ι α} (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark)
    {ns ms : List Nat} (total : ns.sum = ms.sum) :
    turns step 0 ns 0 = turns other 0 ms 0 ↔
      ∀ j < ns.sum, ∀ k, d.visible ns j k ↔ d.visible ms j k := by
  constructor
  · intro eq j hj k
    rw [← h.pulse src sense ns j hj k, ← g.pulse src sense ms j (by omega) k, eq]
  · exact fun retain => funext (h.same g total retain)

/-- Testing all isolated marks suffices to certify equality on every input.
A test needs to observe only whether the marked row became all background. -/
theorem impulse_test {other : Turn ι α} (h : Snapshot d F step) (g : Snapshot d F other)
    (src : d.Independent) (sense : Sensitive F base mark)
    {ns ms : List Nat} (total : ns.sum = ms.sum) :
    turns step 0 ns 0 = turns other 0 ms 0 ↔
      ∀ j < ns.sum, ∀ k,
        (turns step 0 ns 0 (d.impulse base mark j k) ∘ d.dst j = fun _ => base) ↔
        (turns other 0 ms 0 (d.impulse base mark j k) ∘ d.dst j = fun _ => base) := by
  rw [h.same_iff g src sense total]
  constructor <;> intro agree j hj k <;>
    simpa only [h.pulse src sense ns j hj k, g.pulse src sense ms j (by omega) k]
      using agree j hj k

end Snapshot

end AsIf.Optimizations.LineBatch
