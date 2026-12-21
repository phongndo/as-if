import AsIf.Optimizations.HeadCertificate

/-!
Compare deterministic adaptive decision trees. The tree is constructed
from the box alone. Its only access to the realized scores is one integer
per probe. A leaf must report both a row and the exact maximum.
-/

namespace AsIf.Head.Box

inductive Tree where
  | leaf : Nat → Int → Tree
  | probe : Nat → (Int → Tree) → Tree

def Tree.run (s : Scores) : Tree → (Nat × Int) × List Nat
  | .leaf i a => ((i,a),[])
  | .probe i next =>
    let (out,path) := (next (s i)).run s
    (out, i::path)

def Tree.Sound (p : Tree) (l u : Scores) (n : Nat) : Prop :=
  ∀ s, Inside l u s n →
    let answer := (p.run s).1
    Top s n answer.1 ∧ s answer.1 = answer.2

variable {s l u : Scores} {n w : Nat}

theorem Tree.same (p : Tree) {t : Scores}
    (agree : ∀ i ∈ (p.run s).2, s i = t i) : p.run s = p.run t := by
  induction p with
  | leaf => rfl
  | probe i next ih =>
    simp only [run, List.mem_cons] at agree
    have same := agree i (Or.inl rfl)
    have recurse := ih (s i) (fun j h => agree j (Or.inr h))
    simp only [run, ← same, recurse]

theorem Tree.lower {p : Tree} (h : p.Sound l u n) (hs : Inside l u s n)
    (hw : Top s n w) : ∀ i, Need l u s n w i → i ∈ (p.run s).2 := by
  refine (exact_iff (asked := fun i => i ∈ (p.run s).2) hs hw).mp ?_
  intro t ht agree
  have a := h s hs
  have b := h t ht
  dsimp only at a b
  rw [← p.same agree] at b
  rw [hw.unique a.1]
  exact ⟨b.1,a.2.trans b.2.symm⟩

def best (u : Scores) (n : Nat) : Nat := scan u u 0 n

theorem best_top (u : Scores) (hn : 0 < n) : Top u n (best u n) := by
  obtain ⟨inRange,h⟩ := scan_spec u u 0 n (fun _ _ => Int.le_refl _)
  exact ⟨by unfold best; omega,fun i hi => h i (Or.inr hi)⟩

def put (f : Scores) (i : Nat) (a : Int) : Scores := fun j => if i = j then a else f j

/-- Take the largest currently possible score, with the same tie rule
used for exact decisions. If already exact, it is the answer. Otherwise
collapse its interval and repeat. The implementation here rescans the
endpoints; only exact score probes carry a cost in this model. -/
def search (n : Nat) (l u : Scores) : Nat → Tree
  | 0 => .leaf (best u n) (u (best u n))
  | fuel+1 =>
    let i := best u n
    if l i = u i then .leaf i (u i)
    else .probe i (fun a => search n (put l i a) (put u i a) fuel)

private theorem settled (hs : Inside l u s n) (hw : Top s n w)
    {i : Nat} (h : Top u n i) (hi : l i = u i) :
    i = w ∧ u i = s w := by
  have a := hs i h.1
  have b := hs w hw.1
  have c := hw.2 i h.1
  have d := h.2 w hw.1
  unfold Leads wins at c d
  have : i = w := by omega
  subst i
  omega

private theorem path (hs : Inside l u s n) (hw : Top s n w)
    (fuel : Nat) (seen : List Nat) (distinct : seen.Nodup)
    (fixed : ∀ i ∈ seen, i < n ∧ l i = u i) (enough : n ≤ fuel + seen.length) :
    let r := (search n l u fuel).run s
    r.1 = (w,s w) ∧ r.2.Nodup ∧ ∀ i ∈ r.2, Need l u s n w i := by
  induction fuel generalizing l u seen with
  | zero =>
    have top := best_top u (show 0 < n from Nat.zero_lt_of_lt hw.1)
    have mem : best u n ∈ seen := by
      apply Classical.byContradiction
      intro miss
      have fresh := List.nodup_cons.mpr ⟨miss,distinct⟩
      have len := fresh.length_le_of_subset (l₂ := List.range n) (by
        intro j hj
        apply List.mem_range.mpr
        rcases List.mem_cons.mp hj with rfl | old
        · exact top.1
        · exact (fixed j old).1)
      simp only [List.length_cons,List.length_range] at len
      omega
    have a := settled hs hw top (fixed _ mem).2
    simp [search, Tree.run, a.1]
    simpa only [a.1] using a.2
  | succ fuel ih =>
    let k := best u n
    have top : Top u n k := best_top u (Nat.zero_lt_of_lt hw.1)
    rw [search]
    dsimp only
    split
    · rename_i eq
      have a := settled hs hw top eq
      simp [Tree.run, show best u n = w from a.1]
      simpa only [a.1] using a.2
    · rename_i neq
      change l k ≠ u k at neq
      have fresh : k ∉ seen := fun h => neq (fixed k h).2
      have inside : Inside (put l k (s k)) (put u k (s k)) s n := by
        intro j hj
        unfold put
        split
        · subst j; omega
        · exact hs j hj
      have fixed' : ∀ j ∈ k::seen, j < n ∧ put l k (s k) j = put u k (s k) j := by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | h
        · exact ⟨top.1,by simp [put]⟩
        · exact ⟨(fixed j h).1,by simp [put,(fixed j h).2]⟩
      have a := ih inside (k::seen) (List.nodup_cons.mpr ⟨fresh,distinct⟩) fixed'
        (by simp only [List.length_cons]; omega)
      have first : Need l u s n w k := by
        have wk := hs k top.1
        have ww := hs w hw.1
        have good := top.2 w hw.1
        unfold Leads wins at good
        unfold Need wins
        exact ⟨top.1,by omega,by omega⟩
      have rest (i : Nat) (h : Need (put l k (s k)) (put u k (s k)) s n w i) :
          i ≠ k ∧ Need l u s n w i := by
        by_cases eq : k = i
        · simp [Need,put,eq] at h
        · exact ⟨Ne.symm eq,by simpa [Need,put,eq] using h⟩
      simp only [Tree.run,List.nodup_cons]
      exact ⟨a.1, ⟨fun h => (rest k (a.2.2 k h)).1 rfl,a.2.1⟩,fun i hi =>
        (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ first) (fun h => (rest i (a.2.2 i h)).2)⟩


theorem search_sound (l u : Scores) (hn : 0 < n) :
    (search n l u n).Sound l u n := by
  intro s hs
  have h := best_top s hn
  have answer := (path hs h n [] (by simp) (by simp) (by simp)).1
  dsimp only
  rw [answer]
  exact ⟨h, rfl⟩

/-- Each exact query made by this search is necessary for every correct
adaptive tree on this input. The path has no repeated probes. -/
theorem optimal (hs : Inside l u s n) (hn : 0 < n) {p : Tree}
    (hp : p.Sound l u n) :
    let trace := ((search n l u n).run s).2
    trace.Nodup ∧ trace ⊆ (p.run s).2 ∧ trace.length ≤ (p.run s).2.length := by
  have h := best_top s hn
  have g := (path hs h n [] (by simp) (by simp) (by simp)).2
  have sub : ((search n l u n).run s).2 ⊆ (p.run s).2 :=
    fun i mem => Tree.lower hp hs h i (g.2 i mem)
  exact ⟨g.1,sub,g.1.length_le_of_subset sub⟩

theorem trace_iff (hs : Inside l u s n) (hw : Top s n w) (i : Nat) :
    i ∈ ((search n l u n).run s).2 ↔ Need l u s n w i :=
  ⟨(path hs hw n [] (by simp) (by simp) (by simp)).2.2 i,
   Tree.lower (search_sound l u (Nat.zero_lt_of_lt hw.1)) hs hw i⟩

def lower (w : Nat → Approx) (x : Approx) (n : Nat) : Scores :=
  fun i => center (w i) x n - radius (w i) x n

/-- Instantiate the search with the residual-norm boxes. The lower
bound concerns trees correct throughout the box, even for scores that
could not arise from a particular weight matrix. -/
theorem for_projection (w : Nat → Approx) (x : Approx) (width rows : Nat)
    (hr : 0 < rows) :
    let l := lower w x width
    let u := upper w x width
    let s := scores w x width
    let r := (search rows l u rows).run s
    Top s rows r.1.1 ∧ s r.1.1 = r.1.2 ∧
      ∀ p : Tree, p.Sound l u rows → r.2.length ≤ (p.run s).2.length := by
  have hs : Inside (lower w x width) (upper w x width) (scores w x width) rows :=
    fun i _ => enclosure (w i) x width
  have h := search_sound _ _ hr _ hs
  exact ⟨h.1,h.2,fun _ hp => (optimal hs hr hp).2.2⟩

end AsIf.Head.Box
