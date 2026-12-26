import AsIfReal.GuardTests

/-!
Accessibility of the finite unions of question masks.

An essential mask needs a private site. The unions can be built one site
at a time exactly when that site is unique in each essential mask.
Neither the question type nor the ambient set of sites has to be finite.
-/

namespace AsIfReal.GuardAccess

variable {I Q : Type} (mask : Q → Finset I)

/-- No proper submask available as a question contains this site. -/
def Private (q : Q) (i : I) : Prop :=
  i ∈ mask q ∧ ∀ r, i ∈ mask r → mask r ⊆ mask q → mask q ⊆ mask r

def Single : Prop :=
  ∀ q i j, Private mask q i → Private mask q j → i = j

theorem essential_iff (q : Q) :
    GuardTests.Essential mask (mask q) ↔ ∃ i, Private mask q i :=
  ⟨fun h => h.2, fun h => ⟨⟨q,rfl⟩,h⟩⟩

/-- Each member is covered by a mask inside the set. Taking one such
mask per member gives a finite union, including the empty union. -/
def Feasible (s : Finset I) : Prop :=
  ∀ i ∈ s, ∃ q, i ∈ mask q ∧ mask q ⊆ s

variable [DecidableEq I]

def Accessible : Prop :=
  ∀ s : Finset I, Feasible mask s → s.Nonempty → ∃ i ∈ s, Feasible mask (s.erase i)

/-- Inside any mask extending beyond s, find a question adding just one
new site. Every new site of a smallest such question must be private. -/
theorem single_step (one : Single mask) (s : Finset I) (q : Q) (outside : ¬ mask q ⊆ s) :
    ∃ r, mask r ⊆ mask q ∧ ∃ i ∈ mask r, i ∉ s ∧ mask r ⊆ insert i s := by
  classical
  have sizes : ∃ n, ∃ r, mask r ⊆ mask q ∧ ¬ mask r ⊆ s ∧ (mask r).card = n :=
    ⟨_,q,Finset.Subset.refl _,outside,rfl⟩
  obtain ⟨r,sub,more,size⟩ := Nat.find_spec sizes
  have fresh (i : I) (hi : i ∈ mask r) (new : i ∉ s) : Private mask r i := by
    refine ⟨hi,?_⟩
    intro p hp inc
    have lower : Nat.find sizes ≤ (mask p).card :=
      Nat.find_min' sizes ⟨p,inc.trans sub,fun h => new (h hp),rfl⟩
    exact (Finset.eq_of_subset_of_card_le inc (size.le.trans lower)).symm.subset
  obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp more
  refine ⟨r,sub,i,hi,miss,?_⟩
  intro j hj
  by_cases old : j ∈ s
  · exact Finset.mem_insert_of_mem old
  · exact Finset.mem_insert.mpr (.inl (one r j i (fresh j hj old) (fresh i hi miss)))

theorem accessible_iff_single : Accessible mask ↔ Single mask := by
  constructor
  · intro access q i j hi hj
    have covered : Feasible mask (mask q) := fun _ h => ⟨q,h,Finset.Subset.refl _⟩
    obtain ⟨k,hk,rest⟩ := access (mask q) covered ⟨i,hi.1⟩
    -- Every private site would lose its only covering mask on deletion.
    have forced (l : I) (hl : Private mask q l) : l = k := by
      by_contra ne
      obtain ⟨r,hr,inc⟩ := rest l (Finset.mem_erase.mpr ⟨ne,hl.1⟩)
      have all := hl.2 r hr (inc.trans (Finset.erase_subset _ _))
      exact Finset.notMem_erase k _ (inc (all hk))
    exact (forced i hi).trans (forced j hj).symm
  · intro one s hs nonempty
    -- Grow a feasible proper subset until its next step completes s.
    let goal (t : Finset I) := t ⊂ s → Feasible mask t → ∃ i ∈ s, Feasible mask (s.erase i)
    have grow : ∀ t : Finset I, t.card ≤ s.card → goal t := by
      refine Finset.strongDownwardInduction (n := s.card) (p := goal) ?_
      intro t ih _ proper feasible
      obtain ⟨x,hx,missing⟩ := Finset.not_subset.mp proper.2
      obtain ⟨q,hq,sub⟩ := hs x hx
      obtain ⟨r,inc,i,hi,miss,step⟩ := single_step mask one t q (fun h => missing (h hq))
      have inside := sub (inc hi)
      have next : insert i t ⊆ s := Finset.insert_subset inside proper.1
      by_cases last : insert i t = s
      · refine ⟨i,inside,?_⟩
        rw [← last, Finset.erase_insert miss]
        exact feasible
      refine ih (Finset.card_le_card next) (Finset.ssubset_insert miss)
        (Finset.ssubset_iff_subset_ne.mpr ⟨next,last⟩) ?_
      intro j hj
      rcases Finset.mem_insert.mp hj with eq | old
      · exact ⟨r,eq.symm ▸ hi,step⟩
      obtain ⟨p,hp,below⟩ := feasible j old
      exact ⟨p,hp,below.trans (Finset.subset_insert _ _)⟩
    exact grow ∅ (by simp) nonempty.empty_ssubset (by simp [Feasible])

end AsIfReal.GuardAccess
