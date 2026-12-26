import AsIf.Semantics.Carry

/-!
When propagation preserves a row label, a fixed set of probes identifies
every schedule exactly when the codes on the rows are distinct. A *known*
schedule needs only one binary probe, regardless of the number of rows.
-/

namespace AsIf.Observation.Carry

def copy {α : Type} (_ : Nat) (a : α) := a

variable {α E : Type} {n i j : Nat}

theorem single_copy (x : Sample α) (le : i ≤ j) :
    scan copy x (single i) j = x i := by
  induction j with
  | zero =>
    rw [show i = 0 by omega]
    rfl
  | succ j ih =>
    by_cases same : j+1 = i
    · subst i
      simp [scan,single]
    · rw [scan,ih (by omega)]
      simp [single,same,copy]

theorem distinct_iff {tests : E → Sample α} :
    Sufficient (results n copy tests) (profile n) ↔
      ∀ i k, i < k → k < n → ∃ e, tests e k ≠ tests e i := by
  rw [sufficient_iff]
  constructor
  · intro sep i k lt hk
    cases k with
    | zero => omega
    | succ j =>
      obtain ⟨e,diff⟩ := sep i j (by omega) hk
      rw [single_copy _ (by omega)] at diff
      exact ⟨e,diff⟩
  · intro sep i j le hj
    obtain ⟨e,diff⟩ := sep i (j+1) (by omega) hj
    exact ⟨e,by rw [single_copy _ le]; exact diff⟩

/-- Desired output turns over whenever the next row is fresh. -/
def desired (p : Schedule) : Nat → Bool
  | 0 => false
  | j+1 => if p (j+1) then !(desired p j) else desired p j

def certificate (p : Schedule) : Sample Bool
  | 0 => false
  | j+1 => !(desired p j)

theorem prescribed (p : Schedule) (j : Nat) :
    scan copy (certificate p) p j = desired p j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [scan, ih, desired, certificate]; rfl

theorem certify (n : Nat) (p r : Schedule) :
    image n copy (certificate p) r = image n copy (certificate p) p ↔
      profile n r = profile n p := by
  constructor
  · intro same
    have exposes : Exposes n copy (fun _ : Unit => certificate p) p := by
      intro j _
      refine ⟨(),?_⟩
      rw [prescribed]
      exact fun eq => (Bool.not_eq_self _).mp eq
    exact forces_iff.mpr exposes r (funext fun _ => same)
  · exact fun eq => image_eq eq _ _

/-- With a real choice of schedules even verification needs a query. -/
theorem need_probe {step : Nat → α → α} {tests : E → Sample α} {p : Schedule}
    (large : 1 < n) (ok : Forces (fun r => results n step tests r = results n step tests p)
      (profile n) (profile n p)) : Nonempty E := by
  obtain ⟨e,_⟩ := forces_iff.mp ok 0 large
  exact ⟨e⟩

private theorem opposite (s x y : Bool) : x ≠ (s ^^ y) ↔ x = (s ^^ !y) := by
  cases s <;> cases x <;> cases y <;> decide

/-- There are only two possible binary certificates on the observed
rows of a nonempty image. They differ by a global exchange of colors. -/
theorem unique_certificate {p : Schedule} {x : Sample Bool} :
    Forces (fun r => image n copy x r = image n copy x p) (profile n) (profile n p) ↔
      ∀ j < n, x j = (x 0 ^^ certificate p j) := by
  have test : Forces (fun r => image n copy x r = image n copy x p)
      (profile n) (profile n p) ↔ Exposes n copy (fun _ : Unit => x) p := by
    rw [← forces_iff]
    exact ⟨fun ok r same => ok r (congrFun same ()),fun ok r same => ok r (funext fun _ => same)⟩
  rw [test]
  have paired (j : Nat) (hj : j < n)
      (valid : ∀ k < j, x (k+1) = (x 0 ^^ certificate p (k+1))) :
      scan copy x p j = (x 0 ^^ desired p j) := by
    induction j with
    | zero => simp [scan,desired]
    | succ j ih =>
      rw [scan, desired,ih (by omega) (fun k hk => valid _ (by omega)),valid j (by omega)]
      cases p (j+1) <;> rfl
  constructor
  · intro exposes
    have all (j : Nat) (hj : j < n) : x j = (x 0 ^^ certificate p j) := by
      induction j using Nat.strongRecOn with
      | ind j ih =>
        cases j with
        | zero => simp [certificate]
        | succ j =>
          obtain ⟨_,diff⟩ := exposes j hj
          rw [copy,paired j (by omega) (fun k hk => ih _ (by omega) (by omega))] at diff
          exact (opposite _ _ _).mp diff
    exact all
  · intro all j hj
    refine ⟨(),?_⟩
    rw [copy,paired j (by omega) (fun k hk => all _ (by omega))]
    exact (opposite _ _ _).mpr (all _ hj)

end AsIf.Observation.Carry
