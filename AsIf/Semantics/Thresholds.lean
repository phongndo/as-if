/-!
For a monotone byte conversion on an ordered interval, a pair of adjacent
inputs can witness where the output first reaches a given byte. The common
edges below are a sufficient condition. Some functions skip the interval
entirely or start above a threshold and require a different certificate.
-/
namespace AsIf

abbrev ByteMap := Nat → Fin 256

def OrderedTo (f : ByteMap) (last : Nat) : Prop :=
  ∀ i j, i ≤ j → j ≤ last → (f i).val ≤ (f j).val

def Crosses (f : ByteMap) (lo k : Nat) : Prop :=
  (f lo).val < k ∧ k ≤ (f (lo + 1)).val

def SharedEdges (f g : ByteMap) (last : Nat) : Prop :=
  ∀ k : Nat, 0 < k → k ≤ 255 →
    ∃ lo, lo < last ∧ Crosses f lo k ∧ Crosses g lo k

theorem atLeast_iff {f : ByteMap} {last i lo k : Nat}
    (ordered : OrderedTo f last) (inside : i ≤ last)
    (edge : lo < last) (crosses : Crosses f lo k) :
    k ≤ (f i).val ↔ lo < i := by
  constructor
  · intro h
    by_cases l : i ≤ lo
    · exact False.elim ((Nat.not_le_of_lt crosses.1)
        (Nat.le_trans h (ordered i lo l (Nat.le_of_lt edge))))
    · exact Nat.lt_of_not_ge l
  · intro h
    exact Nat.le_trans crosses.2 (ordered (lo + 1) i h inside)

theorem equal_of_sharedEdges {f g : ByteMap} {last : Nat}
    (hf : OrderedTo f last) (hg : OrderedTo g last)
    (edges : SharedEdges f g last) (i : Nat) (hi : i ≤ last) :
    f i = g i := by
  have same (k : Nat) (pos : 0 < k) (bound : k ≤ 255) :
      k ≤ (f i).val ↔ k ≤ (g i).val := by
    obtain ⟨lo, h, left, right⟩ := edges k pos bound
    exact (atLeast_iff hf hi h left).trans (atLeast_iff hg hi h right).symm
  apply Fin.ext
  apply Nat.le_antisymm
  · by_cases h : 0 < (f i).val
    · exact (same _ h (by omega)).mp (Nat.le_refl _)
    · omega
  · by_cases h : 0 < (g i).val
    · exact (same _ h (by omega)).mpr (Nat.le_refl _)
    · omega

end AsIf
