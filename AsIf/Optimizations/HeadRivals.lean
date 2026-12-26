import AsIf.Optimizations.HeadIndex

/-!
A closed box, a fixed tie rule and a set of observed scores. For an index
alone there can be incomparable minimal certificates. To decide whether
a candidate is forced, minimize its score and maximize all its rivals.
This completion is possible because the intervals are independent.
-/

namespace AsIf.Head.Box

variable {l u s : Scores} {n w i : Nat} {seen : List Nat}

/-- The score a competitor would need to beat. An unobserved candidate
must defend its lower endpoint. -/
def floorAt (l s : Scores) (seen : List Nat) (w : Nat) :=
  if w ∈ seen then s w else l w

def ceilingAt (u s : Scores) (seen : List Nat) (i : Nat) :=
  if i ∈ seen then s i else u i

def Dominates (u : Scores) (n w : Nat) (a : Int) :=
  ∀ i < n, i ≠ w → ¬ wins (u i) i a w

instance (u : Scores) (n w : Nat) (a : Int) : Decidable (Dominates u n w a) := by
  unfold Dominates
  infer_instance

theorem Dominates.top {a : Int} (d : Dominates u n w a) (hw : w < n)
    (lo : a ≤ s w) (bound : ∀ i < n, s i ≤ u i) : Top s n w := by
  refine ⟨hw, fun i hi => ?_⟩
  by_cases e : i = w
  · subst i
    unfold Leads wins
    omega
  have h := d i hi e
  have := bound i hi
  unfold Leads wins at *
  omega

/-- Exact certificate test, including the case where the winning score
was never observed. -/
theorem index_test (hs : Inside l u s n) (hw : Top s n w) :
    IndexCertificate l u s n seen w ↔
      Dominates (ceilingAt u s seen) n w (floorAt l s seen w) := by
  rw [index_iff hw]
  constructor
  · intro cert i hi ne
    let t := fun j => if j = w then floorAt l s seen w else ceilingAt u s seen j
    have ht : Inside l u t n := by
      intro j hj
      have := hs j hj
      unfold t floorAt ceilingAt
      split
      · subst j
        split <;> omega
      · split <;> omega
    have same : ∀ j ∈ seen, s j = t j := by
      intro j hj
      unfold t
      split
      · subst j
        simp [floorAt, hj]
      · simp [ceilingAt, hj]
    have lead := (cert t ht same).2 i hi
    simpa only [Leads, t, ite_eq_right ne, ↓reduceIte] using lead
  · intro d t ht same
    apply d.top hw.1
    · unfold floorAt
      split
      · exact Int.le_of_eq (same w ‹_›)
      · exact (ht w hw.1).1
    · intro i hi
      unfold ceilingAt
      split
      · exact Int.le_of_eq (same i ‹_›).symm
      · exact (ht i hi).2

/-- Rows that can beat the strongest lower endpoint. Its owner h is
kept separately and may never have to be read. -/
def rivals (l u : Scores) (n h : Nat) : List Nat :=
  (List.range n).filter fun i => decide (i ≠ h ∧ wins (u i) i (l h) h)

variable {h : Nat}

theorem mem_rivals :
    i ∈ rivals l u n h ↔ i < n ∧ i ≠ h ∧ wins (u i) i (l h) h := by
  simp [rivals]

theorem rivals_nodup (l u : Scores) (n h : Nat) : (rivals l u n h).Nodup :=
  List.nodup_range.filter _

/-- At a proposed floor for w, the threats with an upper endpoint
above it have to be probed. Even then their realized scores must lose. -/
private theorem defend (hs : Inside l u s n) (a : Scores) :
    Dominates (ceilingAt u s seen) n w (a w) ↔
      Dominates s n w (a w) ∧ rivals a u n w ⊆ seen := by
  constructor
  · intro d
    constructor
    · intro i hi ne
      have h := d i hi ne
      have := hs i hi
      unfold ceilingAt wins at h
      unfold wins
      split at h <;> omega
    · intro i mem
      obtain ⟨hi, ne, above⟩ := mem_rivals.mp mem
      have h := d i hi ne
      by_cases query : i ∈ seen
      · exact query
      simp only [ceilingAt, ite_eq_right query] at h
      contradiction
  · rintro ⟨safe, probes⟩ i hi ne
    unfold ceilingAt
    split
    · exact safe i hi ne
    · rename_i miss
      exact fun above => miss (probes (mem_rivals.mpr ⟨hi, ne, above⟩))

/-- Every certificate contains one of just two lists. Reading the winner
always works together with the rivals above its realized score. Omitting
the winner requires defending its lower endpoint instead. -/
theorem alternatives (hs : Inside l u s n) (hw : Top s n w) :
    IndexCertificate l u s n seen w ↔
      w :: rivals s u n w ⊆ seen ∨
      Dominates s n w (l w) ∧ rivals l u n w ⊆ seen := by
  rw [index_test hs hw]
  unfold floorAt
  by_cases hit : w ∈ seen
  · rw [ite_eq_left hit, defend hs s]
    have top : Dominates s n w (s w) := fun i hi _ => hw.2 i hi
    simp only [top, true_and, List.cons_subset, hit]
    refine ⟨Or.inl, ?_⟩
    rintro (sub | ⟨_, sub⟩)
    · exact sub
    intro i mem
    obtain ⟨hi, ne, above⟩ := mem_rivals.mp mem
    have := hs w hw.1
    apply sub
    refine mem_rivals.mpr ⟨hi, ne, ?_⟩
    unfold wins at *
    omega
  · rw [ite_eq_right hit, defend hs l]
    simp [List.cons_subset, hit]

/-- A shortest certificate, computed *after* the scores are known.
It gives a benchmark for a strategy without that hindsight. -/
def shortest (l u s : Scores) (n w : Nat) :=
  let withWinner := w :: rivals s u n w
  let without := rivals l u n w
  if Dominates s n w (l w) ∧ without.length < withWinner.length
  then without else withWinner

theorem shortest_spec (hs : Inside l u s n) (hw : Top s n w) :
    IndexCertificate l u s n (shortest l u s n w) w ∧
      ∀ ps, IndexCertificate l u s n ps w → (shortest l u s n w).length ≤ ps.length := by
  have nd : (w :: rivals s u n w).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (mem_rivals.mp h).2.1 rfl, rivals_nodup ..⟩
  unfold shortest
  dsimp only
  split
  · rename_i better
    refine ⟨(alternatives hs hw).mpr (.inr ⟨better.1, fun _ h => h⟩), ?_⟩
    intro ps cert
    rcases (alternatives hs hw).mp cert with sub | ⟨_, sub⟩
    · exact Nat.le_trans (Nat.le_of_lt better.2) (nd.length_le_of_subset sub)
    · exact (rivals_nodup ..).length_le_of_subset sub
  · rename_i no
    refine ⟨(alternatives hs hw).mpr (.inl fun _ h => h), ?_⟩
    intro ps cert
    rcases (alternatives hs hw).mp cert with sub | ⟨ok, sub⟩
    · exact nd.length_le_of_subset sub
    · exact Nat.le_trans (Nat.le_of_not_lt (fun lt => no ⟨ok, lt⟩))
        ((rivals_nodup ..).length_le_of_subset sub)

theorem winner_mem (hs : Inside l u s n) (hw : Top s n w) (hh : h < n) :
    w = h ∨ w ∈ rivals l u n h := by
  by_cases e : w = h
  · exact .inl e
  have m := hw.2 h hh
  have a := hs w hw.1
  have b := hs h hh
  refine .inr (mem_rivals.mpr ⟨hw.1, e, ?_⟩)
  unfold Leads wins at *
  omega

/-- Only the strongest lower endpoint can win without being seen.
In that case every rival is probed and loses even to that endpoint. -/
theorem omitted (hs : Inside l u s n) (hw : Top s n w) (hk : Top l n h)
    (cert : IndexCertificate l u s n seen w) (miss : w ∉ seen) :
    w = h ∧ rivals l u n h ⊆ seen ∧
      ∀ i ∈ rivals l u n h, ¬ wins (s i) i (l h) h := by
  have d := (index_test hs hw).mp cert
  rw [floorAt, ite_eq_right miss] at d
  have bound (i : Nat) (hi : i < n) : s i ≤ ceilingAt u s seen i := by
    unfold ceilingAt
    split
    · exact Int.le_refl _
    · exact (hs i hi).2
  have lead := d.top (s := l) hw.1 (Int.le_refl _) (fun i hi =>
    Int.le_trans (hs i hi).1 (bound i hi))
  have eq := lead.unique hk
  subst h
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, ne, above⟩ := mem_rivals.mp hi
    have lower := d i r ne
    by_cases query : i ∈ seen
    · exact query
    simp only [ceilingAt, ite_eq_right query] at lower
    contradiction
  · intro i hi
    obtain ⟨r, ne, _⟩ := mem_rivals.mp hi
    have lower := d i r ne
    have := bound i r
    unfold wins at *
    omega

theorem single (hs : Inside l u s n) (hw : Top s n w)
    (cert : IndexCertificate l u s n [w] w) :
    Dominates u n w (s w) ∧ best u n = w := by
  have d := (index_test hs hw).mp cert
  have strong : Dominates u n w (s w) := by
    intro i hi ne
    simpa [ceilingAt, floorAt, ne] using d i hi ne
  exact ⟨strong, (best_top u (Nat.zero_lt_of_lt hw.1)).unique
    (strong.top hw.1 (hs w hw.1).2 (fun _ _ => Int.le_refl _))⟩

end AsIf.Head.Box
