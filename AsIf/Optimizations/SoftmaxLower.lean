import AsIf.Optimizations.SoftmaxEncode
import AsIf.Optimizations.SoftmaxWitness

/-!
Matching lower bound. The same two suffixes distinguish every pair of
different prefix labels within a family. No property of the competing
encoder is assumed beyond the bits it is allowed to inspect.
-/

namespace AsIf.SoftmaxArgmax.Prefix

open MathCore EFT.Lane Observation

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {m k : Nat} {xs ys : List W} {d z : W}

private def extend (h : Witness m d xs) (neg : finite z ∧ val z < val (0 : W)) : Stream m where
  left := xs
  right := [0, z]
  pivot := 0
  size := h.1
  valid := by
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · have w := h.2.1 x mem
      exact ⟨w.1, Int.le_of_lt w.2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨by unfold finite; decide, Int.le_refl _⟩
      · exact ⟨neg.1, Int.le_of_lt neg.2⟩

private theorem at_split (h : Witness m d xs) (neg : finite z ∧ val z < val (0 : W)) :
    peakIndex (extend h neg) = m := by
  have left : xs.findIdx (fun x => decide (val x = val (0 : W))) = xs.length := by
    apply List.findIdx_eq_length_of_false
    intro x mem
    exact decide_eq_false (Int.ne_of_lt (h.2.1 x mem).2)
  change (xs ++ [0,z]).findIdx (fun x => decide (val x = val (0 : W))) = m
  rw [List.findIdx_append, left]
  simp [List.findIdx_cons, h.1]

private theorem extended (law : AntitoneExp) (h : Witness m d xs)
    (neg : finite z ∧ val z < val (0 : W)) :
    answer (extend h neg) =
      select (candidates xs 0) (fadd (fadd d one) (weight 0 z)) := by
  have hits : candidates [0,z] 0 = (0,0) := by
    have zero : gap 0 0 = 0 := by decide +kernel
    simp only [candidates, search, List.findIdx_cons, zero]
    simp
  obtain ⟨ord, limit⟩ := candidates_bound xs 0
  have joined : merge xs.length (candidates xs 0) (0,0) = candidates xs 0 := by
    apply Prod.ext <;> simp only [merge, continueAt] <;> split <;> omega
  rw [answer, continue_correct law (extend h neg).valid]
  change select (merge xs.length (candidates xs 0) (candidates [0,z] 0))
    (([0,z].map (weight 0)).foldl fadd (serial xs 0)) = _
  rw [hits, joined, h.2.2, List.map_cons, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_cons, List.foldl_nil, weight_self (by unfold finite; decide)]

private def key (xs : List W) (m : Nat) : Side := (xs, 0, m)

private theorem separated (law : AntitoneExp) (hx : Witness m d xs) (hy : Witness m d ys)
    (neg : finite z ∧ val z < val (0 : W))
    (different : select (candidates xs 0) (fadd (fadd d one) (weight 0 z)) ≠
                 select (candidates ys 0) (fadd (fadd d one) (weight 0 z))) :
    Confusable (main (m := m)) side answer (key xs m) (key ys m) := by
  refine ⟨extend hx neg, extend hy neg, ?_, ?_, ?_, ?_⟩
  · rw [side, at_split]; rfl
  · rw [side, at_split]; rfl
  · rw [main, main, at_split, at_split]
    simp only [extend, hx.2.2, hy.2.2]
  · rwa [extended law hx neg, extended law hy neg]

/-- Both suffixes start at the first logit maximum. Only the last
word changes, switching which of the two stored indices is used. -/
private abbrev Switch (d a b : W) :=
  (a.toNat % F.sign < F.inf ∧ val a < val (0 : W)) ∧
  (b.toNat % F.sign < F.inf ∧ val b < val (0 : W)) ∧
  useWide (fadd (fadd d one) (weight 0 a)) = true ∧
  useWide (fadd (fadd d one) (weight 0 b)) = false

private theorem family (law : AntitoneExp) {send : Side → Fin k} (ok : Enough send m)
    {a b : W} (toggle : Switch d a b)
    (witness : ∀ i : Fin (cost m), ∃ xs, Witness m d xs ∧
      label m (candidates xs 0) = i.val) : cost m ≤ k := by
  let row := fun i => Classical.choose (witness i)
  have spec (i) : Witness m d (row i) ∧ label m (candidates (row i) 0) = i.val :=
    Classical.choose_spec (witness i)
  let rows := (List.finRange (cost m)).map fun i => key (row i) m
  have pairs : rows.Pairwise (Confusable (main (m := m)) side answer) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    let u := (List.finRange (cost m))[i]
    let v := (List.finRange (cost m))[j]
    have diff : candidates (row u) 0 ≠ candidates (row v) 0 := by
      intro same
      have hv := (spec u).2.symm.trans ((congrArg (label m) same).trans (spec v).2)
      exact (Nat.ne_of_lt lt) (by simpa [u, v] using hv)
    by_cases wide : (candidates (row u) 0).1 = (candidates (row v) 0).1
    · apply separated law (spec u).1 (spec v).1 toggle.2.1
      rw [select, select, toggle.2.2.2]
      exact fun narrow => diff (Prod.ext wide narrow)
    · apply separated law (spec u).1 (spec v).1 toggle.1
      rw [select, select, toggle.2.2.1]
      exact wide
  simpa [rows] using alphabet ok pairs

theorem minimum (law : AntitoneExp) {send : Side → Fin k} (ok : Enough send m) :
    cost m ≤ k := by
  by_cases short : m ≤ 1
  · rw [cost, ite_eq_left short]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (send ([],0,0)).isLt
  by_cases two : m = 2
  · subst m
    apply family law ok (by decide +kernel : Switch 0x3fc00000 0xb4800000 0xb4000000)
    intro i
    exact ⟨_, pair_examples i⟩
  · apply family law ok (by decide +kernel : Switch 0x40000000 0xb5000000 0xb4800000)
    intro i
    have hi : i.val < triangle (m+1) := Nat.lt_of_lt_of_le i.isLt
      (Nat.le_of_eq (by rw [cost, ite_eq_right short, ite_eq_right two]))
    obtain ⟨l, r, le, b, eq⟩ := all_slots m hi
    obtain ⟨xs, w, c⟩ := realize law (by omega : 3 ≤ m) le b
    exact ⟨xs, w, by rw [c, label, ite_eq_right short, ite_eq_right (fun h => two h.1), eq]⟩

/-- The least possible cardinality, allowing arbitrary joint encodings
of the prefix, the peak word and the first exact peak index. -/
theorem optimal (law : AntitoneExp) (m : Nat) :
    Enough (encode m) m ∧ ∀ {k} (send : Side → Fin k), Enough send m → cost m ≤ k :=
  ⟨encode_enough law m, fun _ ok => minimum law ok⟩

end AsIf.SoftmaxArgmax.Prefix
