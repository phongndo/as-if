import AsIf.Optimizations.SoftmaxPadding

/-!
Sharpness for a known maximum word, first occurrence and row length.
Whenever a different answer is possible, *every* position up to that
occurrence is achievable at a common rounded denominator.
-/

namespace AsIf.SoftmaxArgmax.PeakTest

open Grid MathCore EFT.Lane

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {p x y a b d : W} {n k i : Nat}

private theorem pair (hp : finite p) (hx : Realizes p x a)
    (arithmetic : fadd (fadd 0 a) one = d ∧ first [fdiv a d, fdiv one d] = i) :
    Example p d 2 1 i := by
  have h : Peak [x,p] p := by
    refine ⟨by simp, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨hx.1, Int.le_of_lt hx.2.1⟩, hp, Int.le_refl _⟩
  have sum : serial [x,p] p = d := by
    simpa only [serial, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      hx.2.2, weight_self hp] using arithmetic.1
  refine ⟨[x,p], rfl, h, ?_, sum, ?_⟩
  · simp [peak_first h, peakPosition, List.findIdx_cons, Int.ne_of_lt hx.2.1]
  · simpa only [winner, sum, normalized, List.map_cons, List.map_nil, hx.2.2,
      weight_self hp] using arithmetic.2

theorem inner_family (law : AntitoneExp) (hp : finite p) (inside : Inner p)
    (len : 2 ≤ n) (pos : 0 < k) (last : k < n) (le : i ≤ k) :
    Example p 0x40000000 n k i := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := inner_weights law hp inside
  have z := filler law hp (by unfold Inner at inside; omega)
  apply stretch law z (by decide : 2 ≤ 2) _ len pos last le
  intro k i hk hk' hi
  have : k = 1 := by omega
  subst k
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact pair hp ha (by decide +kernel)
  · exact pair hp hb (by decide +kernel)

private def layout (k i : Nat) (x y p : W) :=
  if k = 1 then [x,p,y] else if i = 0 then [x,y,p] else [y,x,p]

private abbrev Checks (k i : Nat) (a b : W) :=
  let ws := layout k i a b one
  ws.foldl fadd 0 = 0x403ffffe ∧
    first (ws.map (fun w => fdiv w 0x403ffffe)) = i

private abbrev Panel (a b c : W) :=
  Checks 1 0 prevOne c ∧ Checks 1 1 a b ∧
  Checks 2 0 prevOne c ∧ Checks 2 1 prevOne c ∧ Checks 2 2 a b

private theorem controls :
    Panel (before 2) (before 6) (before 6) ∧
    Panel (before 3) (before 5) (before 7) := by decide +kernel

private theorem triple (hp : finite p) (hx : Realizes p x a) (hy : Realizes p y b)
    (valid : k = 1 ∨ k = 2) (arithmetic : Checks k i a b) :
    Example p 0x403ffffe 3 k i := by
  have h : Peak (layout k i x y p) p := by
    have h1 := Int.le_of_lt hx.2.1
    have h2 := Int.le_of_lt hy.2.1
    unfold Peak layout
    split <;> first | simp [hp, hx.1, hy.1, h1, h2] | skip
    split <;> simp [hp, hx.1, hy.1, h1, h2]
  have mapped : (layout k i x y p).map (weight p) = layout k i a b one := by
    simp [layout, apply_ite (List.map _), hx.2.2, hy.2.2, weight_self hp]
  have sum : serial (layout k i x y p) p = 0x403ffffe := by
    rw [serial, mapped]
    exact arithmetic.1
  refine ⟨_, ?_, h, ?_, sum, ?_⟩
  · simp [layout, apply_ite List.length]
  · rw [peak_first h, peakPosition]
    have n1 := Int.ne_of_lt hx.2.1
    have n2 := Int.ne_of_lt hy.2.1
    rcases valid with rfl | rfl
    · simp [layout, List.findIdx_cons, n1]
    · by_cases atZero : i = 0 <;> simp [layout, atZero, List.findIdx_cons, n1, n2]
  · rw [winner, sum]
    have eq : normalized (layout k i x y p) p 0x403ffffe =
        (layout k i a b one).map (fun w => fdiv w 0x403ffffe) := by
      rw [← mapped, List.map_map]
      rfl
    rw [eq]
    exact arithmetic.2

private theorem layouts {r s t c : W} (hp : finite p) (hx : Realizes p x prevOne)
    (hr : Realizes p r a) (hs : Realizes p s b) (ht : Realizes p t c)
    (checks : Panel a b c) (pos : 0 < k) (last : k < 3) (le : i ≤ k) :
    Example p 0x403ffffe 3 k i := by
  have valid : k = 1 ∨ k = 2 := by omega
  obtain ⟨u,v,w,z,q⟩ := checks
  rcases valid with rfl | rfl
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact triple hp hx ht (by decide) u
    · exact triple hp hr hs (by decide) v
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact triple hp hx ht (by decide) w
    · exact triple hp hx ht (by decide) z
    · exact triple hp hr hs (by decide) q

theorem outer_family (law : AntitoneExp) (hp : finite p) (inside : Outer p)
    (len : 3 ≤ n) (pos : 0 < k) (last : k < n) (le : i ≤ k) :
    Example p 0x403ffffe n k i := by
  have z := filler law hp (by unfold Outer at inside; omega)
  apply stretch law z (by decide : 2 ≤ 3) _ len pos last le
  obtain ⟨⟨x,hx⟩, even | odd⟩ := outer_weights law hp inside
  · obtain ⟨a,b,ha,hb⟩ := even
    exact fun _ _ => layouts hp hx ha hb hb controls.1
  · obtain ⟨a,b,c,ha,hb,hc⟩ := odd
    exact fun _ _ => layouts hp hx ha hb hc controls.2

end AsIf.SoftmaxArgmax.PeakTest
