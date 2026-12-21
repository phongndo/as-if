import AsIf.Optimizations.HeadSelect

/-!
Certificates for the exact maximum with a fixed tie rule. The information
model exposes only independent closed integer intervals initially. Probing
one row reveals its exact score. Lower bounds here need not apply to a
model that also exposes, for example, relations between weight vectors.
-/

namespace AsIf.Head.Box

def Inside (l u s : Scores) (n : Nat) : Prop :=
  ∀ i < n, l i ≤ s i ∧ s i ≤ u i

/-- The queried scores determine both the winning row and its value. -/
def Certificate (l u s : Scores) (n w : Nat) (asked : Nat → Prop) : Prop :=
  ∀ t, Inside l u t n → (∀ i, asked i → s i = t i) → Top t n w ∧ s w = t w

/-- The upper endpoint can tie or precede the actual winning pair.
The equality case matters exactly for the winner itself. -/
def Need (l u s : Scores) (n w i : Nat) : Prop :=
  i < n ∧ l i < u i ∧ ¬ wins (s w) w (u i) i

variable {l u s : Scores} {n w : Nat} {asked : Nat → Prop}

/-- Any omitted necessary probe can be exposed by changing just its
score, leaving the queried scores and all intervals unchanged. -/
theorem forced (hs : Inside l u s n)
    (hc : Certificate l u s n w asked) {i : Nat} (hi : Need l u s n w i) :
    asked i := by
  apply Classical.byContradiction
  intro miss
  obtain ⟨hr, delta, threat⟩ := hi
  let a := if i = w ∧ s i = u i then l i else u i
  let t : Scores := fun j => if j = i then a else s j
  have inside : Inside l u t n := by
    intro j hj
    dsimp only [t]
    split
    · subst j
      unfold a
      split <;> omega
    · exact hs j hj
  have same : ∀ j, asked j → s j = t j := by
    intro j hj
    have : j ≠ i := fun h => miss (h ▸ hj)
    simp [t,this]
  obtain ⟨ht,hv⟩ := hc t inside same
  by_cases h : i = w
  · subst i
    simp only [t, ite_true, a, true_and] at hv
    split at hv <;> omega
  · have h' := ht.2 i hr
    unfold Leads wins at h'
    unfold wins at threat
    simp [t, a, h, Ne.symm h] at h'
    omega

/-- This characterizes the exact minimum set for a given realized input.
The certificate can be used after an adaptive execution as well. -/
theorem exact_iff (hs : Inside l u s n) (hw : Top s n w) :
    Certificate l u s n w asked ↔ ∀ i, Need l u s n w i → asked i := by
  constructor
  · exact fun h _ => forced hs h
  intro cover t ht same
  have hw' := hs w hw.1
  have val : s w = t w := by
    by_cases h : l w < u w
    · exact same w (cover w ⟨hw.1,h,by unfold wins; omega⟩)
    · have := ht w hw.1
      omega
  refine ⟨⟨hw.1,fun i hi => ?_⟩,val⟩
  have lead := hw.2 i hi
  have a := hs i hi
  have b := ht i hi
  by_cases h : Need l u s n w i
  · have := same i (cover i h)
    unfold Leads wins at *
    omega
  · unfold Need wins at h
    unfold Leads wins at lead ⊢
    omega

/-- The input at all lower endpoints simultaneously requires every
probe that any completion might require. -/
theorem worst (hs : Inside l u s n) (hw : Top s n w) {k : Nat} (hk : Top l n k)
    {i : Nat} (hi : Need l u s n w i) : Need l u l n k i := by
  have h := hw.2 k hk.1
  have g := hs k hk.1
  unfold Leads wins at h
  unfold Need wins at *
  omega

theorem uniform_iff (hl : Inside l u l n) (hk : Top l n w) :
    (∀ t r, Inside l u t n → Top t n r → Certificate l u t n r asked) ↔
      ∀ i, Need l u l n w i → asked i := by
  constructor
  · exact fun good => (exact_iff hl hk).mp (good l w hl hk)
  · intro cover t r ht hr
    exact (exact_iff ht hr).mpr fun i hi => cover i (worst ht hr hk hi)

/-- The CUDA guard visits every true maximizer, even when its upper
endpoint just equals the strongest lower bound. This includes ties that
cannot win the secondary comparison. -/
theorem survives (hs : Inside l u s n) (hw : Top s n w) {k i : Nat}
    (hk : k < n) (hi : i < n) (equal : s i = s w) : l k ≤ u i := by
  have h := hw.2 k hk
  have a := hs k hk
  have b := hs i hi
  unfold Leads wins at h
  omega

theorem pruned_exact (hs : Inside l u s n) {k : Nat} (hk : k < n)
    (live : w < n ∧ l k ≤ u w)
    (localBest : ∀ i < n, l k ≤ u i → Leads s w i) : Top s n w := by
  refine ⟨live.1,fun i hi => ?_⟩
  by_cases h : l k ≤ u i
  · exact localBest i hi h
  have base := hs k hk
  have upper := hs i hi
  have best := localBest k hk (by omega)
  unfold Leads wins at *
  omega

end AsIf.Head.Box
