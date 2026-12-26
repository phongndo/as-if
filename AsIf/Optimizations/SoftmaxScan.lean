import AsIf.Optimizations.SoftmaxPeak

/-!
One left-to-right pass over the logits. Return the original maximizing
word, including the sign of zero, its least index, and the row length.
An empty row or any nonfinite input fails the check.
-/

namespace AsIf.SoftmaxArgmax.Scan

open MathCore EFT.Lane

structure Best where
  word : W
  index : Nat
  count : Nat

def start (x : W) : Option Best :=
  if x.toNat % F.sign < F.inf then some ⟨x,0,1⟩ else none

def push (s : Option Best) (x : W) : Option Best := do
  let b ← s
  if x.toNat % F.sign < F.inf then
    if flt b.word x then some ⟨x,b.count,b.count+1⟩
    else some ⟨b.word,b.index,b.count+1⟩
  else none

def scan : List W → Option Best
  | [] => none
  | x :: xs => xs.foldl push (start x)

variable {xs : List W} {b : Best} {x : W}

/-- `Peak` alone allows either zero if both are present. In addition
the selected word must literally occur at the first numerical peak. -/
structure Correct (xs : List W) (b : Best) : Prop where
  size : b.count = xs.length
  peak : Peak xs b.word
  pos : peakPosition xs b.word = b.index
  actual : xs[b.index]? = some b.word

theorem Correct.index (h : Correct xs b) : first xs = b.index :=
  (peak_first h.peak).trans h.pos

private theorem replace (h : Correct xs b) (hx : finite x) (lt : val b.word < val x) :
    Correct (xs ++ [x]) ⟨x,b.count,b.count+1⟩ := by
  have earlier (a : W) (ha : a ∈ xs) : val a < val x := Int.lt_of_le_of_lt (h.peak.2 a ha).2 lt
  have miss : peakPosition xs x = xs.length := by
    apply List.findIdx_eq_length_of_false
    intro a ha
    exact decide_eq_false (Int.ne_of_lt (earlier a ha))
  refine ⟨by simp [h.size], ⟨by simp,?_⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with old | last
    · exact ⟨(h.peak.2 _ old).1,Int.le_of_lt (earlier _ old)⟩
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨hx,Int.le_refl _⟩
  · unfold peakPosition at *
    simp [List.findIdx_append, miss, h.size]
  · simp only [h.size, List.getElem?_concat_length]

private theorem retain (h : Correct xs b) (hx : finite x) (le : val x ≤ val b.word) :
    Correct (xs ++ [x]) ⟨b.word,b.index,b.count+1⟩ := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h.actual
  refine ⟨by simp [h.size], ⟨List.mem_append_left _ h.peak.1,?_⟩, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with old | last
    · exact h.peak.2 _ old
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨hx,le⟩
  · have pos := h.pos
    unfold peakPosition at *
    simp [List.findIdx_append, pos, lt]
  · simpa only [List.getElem?_append_left lt] using h.actual

private def Valid (xs : List W) : Option Best → Prop
  | none => ∃ x ∈ xs, ¬ finite x
  | some b => Correct xs b

private theorem add {s : Option Best} (h : Valid xs s) (x : W) :
    Valid (xs ++ [x]) (push s x) := by
  cases s with
  | none =>
    obtain ⟨y,hy,miss⟩ := h
    exact ⟨y,List.mem_append_left _ hy,miss⟩
  | some b =>
    change Correct xs b at h
    by_cases hx : finite x
    · by_cases gt : flt b.word x = true
      · have ok := replace h hx ((flt_iff h.peak.finite_peak hx).mp gt)
        unfold finite at hx
        simpa [push, hx, gt, Valid] using ok
      · have le := Int.le_of_not_gt (mt (flt_iff h.peak.finite_peak hx).mpr gt)
        have ok := retain h hx le
        unfold finite at hx
        simpa [push, hx, gt, Valid] using ok
    · have bad : ∃ a ∈ xs ++ [x], ¬ finite a := ⟨x,by simp,hx⟩
      unfold finite at hx
      simpa [push, hx, Valid] using bad

private theorem fold {s : Option Best} (h : Valid xs s) (ys : List W) :
    Valid (xs ++ ys) (ys.foldl push s) := by
  induction ys generalizing xs s with
  | nil => simpa using h
  | cons x ys ih => simpa using ih (add h x)

private theorem checked (x : W) (xs : List W) : Valid (x::xs) (scan (x::xs)) := by
  have h : Valid [x] (start x) := by
    by_cases hx : finite x
    · have ok : Correct [x] ⟨x,0,1⟩ :=
        ⟨rfl,by simp [Peak,hx],by simp [peakPosition],rfl⟩
      unfold finite at hx
      simpa [start, hx, Valid] using ok
    · have bad : ∃ a ∈ [x], ¬ finite a := ⟨x,by simp,hx⟩
      unfold finite at hx
      simpa [start, hx, Valid] using bad
  exact fold h xs

theorem correct (h : scan xs = some b) : Correct xs b := by
  cases xs with
  | nil => contradiction
  | cons x ys =>
    have ok := checked x ys
    rw [h] at ok
    exact ok

theorem accepts : (∃ b, scan xs = some b) ↔ xs ≠ [] ∧ ∀ x ∈ xs, finite x := by
  constructor
  · rintro ⟨b,h⟩
    have m := (correct h).peak
    exact ⟨List.ne_nil_of_mem m.1, fun _ hx => (m.2 _ hx).1⟩
  · rintro ⟨ne,fin⟩
    cases xs with
    | nil => contradiction
    | cons x ys =>
      have ok := checked x ys
      cases h : scan (x::ys) with
      | none =>
        rw [h] at ok
        obtain ⟨a,ha,miss⟩ := ok
        exact False.elim (miss (fin a ha))
      | some b => exact ⟨_,rfl⟩

end AsIf.SoftmaxArgmax.Scan
