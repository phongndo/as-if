import AsIf.Optimizations.StableArgsort

/-!
# A counting sort of 8-bit integers

NumPy's default sort compares 8-bit integers. The patch counts how often each of the 256
values occurs and writes each one as often. `counting_unique` shows that every sorted
rearrangement of the input is this list, so that all correct sorts return the same bytes.
`byteKey_lt` shows that the order is that of signed or unsigned integers, up or down.

Not covered: the C++ code, which writes 16 elements at a time over the input.
-/

namespace AsIf.Optimizations.CountingSort
open List StableArgsort

/-- Each value as often as it occurs, in the order of the keys. -/
def countingSort (value key : Nat → Nat) (base : Nat) (l : List Nat) : List Nat :=
  (range base).flatMap fun k => replicate (l.countP fun a => key a == k) (value k)

/-- Every element is the value of its key, and the keys are small. -/
def Coded (value key : Nat → Nat) (base : Nat) (l : List Nat) : Prop :=
  ∀ a ∈ l, value (key a) = a ∧ key a < base

variable {value key : Nat → Nat} {base : Nat} {l : List Nat}

/-- Counting and writing is a radix pass that does not move the elements. -/
theorem counting_eq_pass (h : Coded value key base l) :
    countingSort value key base l = pass key base l := by
  unfold countingSort pass
  congr 1
  funext k
  rw [fill_eq, countP_eq_length_filter]
  refine (eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩).symm
  have ⟨mem, eq⟩ := mem_filter.mp hb
  rw [← (h b mem).1, beq_iff_eq.mp eq]

theorem counting_perm (h : Coded value key base l) : countingSort value key base l ~ l := by
  rw [counting_eq_pass h]
  refine (pass_perm_filter key base l).trans (.of_eq ?_)
  exact filter_eq_self.mpr fun a ha => by simpa using (h a ha).2

theorem counting_sorted (h : Coded value key base l) :
    (countingSort value key base l).Pairwise fun a b => key a ≤ key b := by
  rw [counting_eq_pass h]
  have digit {k a : Nat} (ha : a ∈ fill key l k) : key a = k := by
    rw [fill_eq] at ha
    simpa using (mem_filter.mp ha).2
  refine pairwise_flatMap.mpr ⟨fun k _ => ?_, ?_⟩
  · refine Pairwise.imp_of_mem (R := fun _ _ => True) (fun ha hb _ => ?_) (by simp [pairwise_iff_forall_sublist])
    rw [digit ha, digit hb]
    exact Nat.le_refl k
  · refine pairwise_lt_range.imp fun lt a ha b hb => ?_
    rw [digit ha, digit hb]
    exact Nat.le_of_lt lt

/-- Whatever sorts the input returns the list of the counting sort. -/
theorem counting_unique (h : Coded value key base l) {s : List Nat} (perm : s ~ l)
    (sorted : s.Pairwise fun a b => key a ≤ key b) : s = countingSort value key base l := by
  refine Perm.eq_of_pairwise (fun a b ha hb le ge => ?_) sorted (counting_sorted h)
    (perm.trans (counting_perm h).symm)
  have ha := (h a (perm.mem_iff.mp ha)).1
  have hb := (h b ((counting_perm h).mem_iff.mp hb)).1
  rw [← ha, ← hb, Nat.le_antisymm le ge]

/-! ## The bytes -/

/-- The integer in a byte. -/
def number (signed : Bool) (x : Nat) : Int :=
  if signed && decide (128 ≤ x) then (x : Int) - 256 else x

/-- The place of a byte in the table, from the front or from the end. -/
def byteKey (signed reverse : Bool) (x : Nat) : Nat :=
  let k := if signed then (x + 128) % 256 else x
  if reverse then 255 - k else k

/-- The byte at a place. -/
def byteAt (signed reverse : Bool) (k : Nat) : Nat :=
  let k := if reverse then 255 - k else k
  if signed then (k + 128) % 256 else k

theorem byteKey_lt (signed reverse : Bool) {x y : Nat} (hx : x < 256) (hy : y < 256) :
    byteKey signed reverse x < byteKey signed reverse y ↔
      if reverse then number signed y < number signed x
      else number signed x < number signed y := by
  cases signed <;> cases reverse <;> simp [byteKey, number] <;> (repeat' split) <;> omega

/-- Every list of bytes can be counted, in all four orders. -/
theorem bytes_coded (signed reverse : Bool) (h : ∀ a ∈ l, a < 256) :
    Coded (byteAt signed reverse) (byteKey signed reverse) 256 l := by
  intro a ha
  have := h a ha
  cases signed <;> cases reverse <;> simp [byteAt, byteKey] <;> omega

/-- Without the offset of signed integers, -1 comes after 1. -/
theorem without_offset_differs :
    countingSort (byteAt false false) (byteKey false false) 256 [1, 255] ≠
      countingSort (byteAt true false) (byteKey true false) 256 [1, 255] := by
  decide +kernel

end AsIf.Optimizations.CountingSort
