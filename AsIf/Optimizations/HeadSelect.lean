import AsIf.Optimizations.HeadBound

/-!
The score of a candidate is queried only if its upper bound can beat
the incumbent. Ties go to the smaller index. The seed may be arbitrary.
-/

namespace AsIf.Head

def wins (a : Int) (i : Nat) (b : Int) (j : Nat) : Prop :=
  b < a ∨ (a = b ∧ i < j)

instance (a b : Int) (i j : Nat) : Decidable (wins a i b j) := by
  unfold wins
  infer_instance

/-- Sharp when the only information about a competitor is a closed
upper endpoint. If it is allowed to equal the endpoint, any extra
discard can be wrong. No independence of the real scores is required
for the safe direction. -/
theorem prune_iff (u : Int) (i : Nat) (best : Int) (j : Nat) :
    ¬ wins u i best j ↔ ∀ a ≤ u, ¬ wins a i best j := by
  constructor
  · unfold wins
    intros
    omega
  · exact fun h => h u (Int.le_refl _)

abbrev Scores := Nat → Int

def Leads (s : Scores) (i j : Nat) : Prop := ¬ wins (s j) j (s i) i

theorem Leads.trans {s : Scores} {i j k : Nat} (h : Leads s i j) (g : Leads s j k) :
    Leads s i k := by
  unfold Leads wins at *
  omega

def step (s u : Scores) (j i : Nat) : Nat :=
  if wins (u i) i (s j) j then
    if wins (s i) i (s j) j then i else j
  else j

theorem step_spec {s u : Scores} {i : Nat} (j : Nat) (h : s i ≤ u i) :
    let k := step s u j i
    (k = j ∨ k = i) ∧ Leads s k i ∧ Leads s k j := by
  dsimp only [step]
  split
  · split <;> unfold Leads wins at * <;> omega
  · rename_i skipped
    exact ⟨Or.inl rfl, (prune_iff _ _ _ _).mp skipped _ h, by unfold Leads wins; omega⟩

def scan (s u : Scores) (seed : Nat) : Nat → Nat
  | 0 => seed
  | k+1 =>
    let j := scan s u seed k
    if k = seed then j else step s u j k

theorem scan_spec (s u : Scores) (seed k : Nat) (hu : ∀ i < k, s i ≤ u i) :
    let j := scan s u seed k
    (j = seed ∨ j < k) ∧ ∀ i, i = seed ∨ i < k → Leads s j i := by
  induction k with
  | zero =>
    simp only [scan]
    refine ⟨Or.inl True.intro, fun i hi => ?_⟩
    have : i = seed := by omega
    subst i
    unfold Leads wins
    omega
  | succ k ih =>
    obtain ⟨prev,old⟩ := ih (fun i h => hu i (by omega))
    simp only [scan]
    split
    · exact ⟨by omega, fun i h => old i (by omega)⟩
    · obtain ⟨which,now,prior⟩ := step_spec (scan s u seed k) (hu k (by omega))
      refine ⟨by omega, fun i h => ?_⟩
      by_cases eq : i = k
      · exact eq.symm ▸ now
      · exact prior.trans (old i (by omega))

def Top (s : Scores) (rows i : Nat) := i < rows ∧ ∀ j < rows, Leads s i j

theorem Top.unique {s : Scores} {rows a b : Nat} (ha : Top s rows a) (hb : Top s rows b) :
    a = b := by
  have left := ha.2 b hb.1
  have right := hb.2 a ha.1
  unfold Leads wins at *
  omega

def scores (w : Nat → Approx) (x : Approx) (n : Nat) : Scores :=
  fun i => dot (w i).exact x.exact n

def upper (w : Nat → Approx) (x : Approx) (n : Nat) : Scores :=
  fun i => center (w i) x n + radius (w i) x n

def choose (w : Nat → Approx) (x : Approx) (n rows seed : Nat) :=
  scan (scores w x n) (upper w x n) seed rows

theorem correct (w : Nat → Approx) (x : Approx) (n : Nat) {rows seed : Nat}
    (hs : seed < rows) :
    Top (scores w x n) rows (choose w x n rows seed) := by
  obtain ⟨ha,hb⟩ := scan_spec (scores w x n) (upper w x n) seed rows
    (fun i _ => (enclosure (w i) x n).2)
  exact ⟨by unfold choose; omega, fun j hj => hb j (Or.inr hj)⟩

/-- Changing the codes, scales or seed cannot change the winning row. -/
theorem invariant {w v : Nat → Approx} {x y : Approx} {n rows a b : Nat}
    (hw : ∀ i < rows, ∀ j < n, (w i).exact j = (v i).exact j)
    (hx : ∀ j < n, x.exact j = y.exact j) (ha : a < rows) (hb : b < rows) :
    choose w x n rows a = choose v y n rows b := by
  have same (i : Nat) (hi : i < rows) : scores w x n i = scores v y n i := by
    unfold scores
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [dot]
      rw [hw i hi n (by omega), hx n (by omega),
        ih (fun k h j h' => hw k h j (by omega)) (fun j h => hx j (by omega))]
  have h := correct v y n hb
  apply (correct w x n ha).unique
  refine ⟨h.1,fun i hi => ?_⟩
  unfold Leads
  rw [same i hi, same _ h.1]
  exact h.2 i hi

end AsIf.Head
