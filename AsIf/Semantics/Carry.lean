import AsIf.Semantics.Observation

/-!
An unknown set of restarts in a scan. At step j either take a fresh
output, or propagate the preceding output through the step's transition.
A test supplies all fresh outputs and sees the entire result. The same
restart decisions apply to every test. The transition need not be
invertible, linear or even the same at successive steps.

There are two different problems. To check one proposed schedule we
need to separate the two actions along *its* trajectory. To identify an
arbitrary schedule we must separate all possible last restarts.
-/

namespace AsIf.Observation.Carry

abbrev Schedule := Nat → Bool
abbrev Sample (α : Type) := Nat → α

variable {α E : Type}

/-- The bit at zero is immaterial. -/
def scan (step : Nat → α → α) (x : Sample α) (p : Schedule) : Nat → α
  | 0 => x 0
  | j+1 => if p (j+1) then x (j+1) else step (j+1) (scan step x p j)

def profile (n : Nat) (p : Schedule) : Fin n → Bool :=
  fun i => if i.val = 0 then true else p i

def image (n : Nat) (step : Nat → α → α) (x : Sample α) (p : Schedule) : Fin n → α :=
  fun j => scan step x p j

def results (n : Nat) (step : Nat → α → α) (tests : E → Sample α)
    (p : Schedule) (e : E) := image n step (tests e) p

variable {n : Nat} {step : Nat → α → α} {tests : E → Sample α} {p r : Schedule}

theorem profile_iff :
    profile n r = profile n p ↔ ∀ j, j+1 < n → r (j+1) = p (j+1) := by
  constructor
  · intro same j hj
    exact congrFun same ⟨j+1,hj⟩
  · intro same
    funext j
    obtain ⟨_|j,hj⟩ := j
    · rfl
    · exact same j hj

theorem image_eq (same : profile n r = profile n p) (step : Nat → α → α) (x : Sample α) :
    image n step x r = image n step x p := by
  have agree (j : Nat) (hj : j < n) : scan step x r j = scan step x p j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [scan,scan,profile_iff.mp same j hj,ih (by omega)]
  exact funext fun i => agree i i.isLt

/-- Could a candidate change one decision without changing a response? -/
def Exposes (n : Nat) (step : Nat → α → α) (tests : E → Sample α) (p : Schedule) :=
  ∀ j, j+1 < n → ∃ e, tests e (j+1) ≠ step (j+1) (scan step (tests e) p j)

def flip (p : Schedule) (i : Nat) : Schedule := fun j => if j = i then !p i else p j

theorem flip_image {j : Nat} {x : Sample α}
    (collision : x (j+1) = step (j+1) (scan step x p j)) :
    image n step x (flip p (j+1)) = image n step x p := by
  have agree (i : Nat) : scan step x (flip p (j+1)) i = scan step x p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [scan, scan, ih]
      by_cases atJ : i+1 = j+1
      · have eq : i = j := by omega
        subst i
        simp only [← collision, ite_self]
      · rw [show flip p (j+1) (i+1) = p (i+1) from ite_eq_right atJ]
  exact funext fun i => agree i

/-- Exact teaching criterion for a known schedule. If it fails a single
flipped decision gives a counterexample. -/
theorem forces_iff :
    Forces (fun r => results n step tests r = results n step tests p)
      (profile n) (profile n p) ↔ Exposes n step tests p := by
  constructor
  · intro force j hj
    apply Classical.byContradiction
    intro missing
    have same : results n step tests (flip p (j+1)) = results n step tests p := by
      funext e
      exact flip_image (Classical.byContradiction fun diff => missing ⟨e,diff⟩)
    have eq := profile_iff.mp (force _ same) j hj
    simp [flip] at eq
  · intro exposes r same
    apply profile_iff.mpr
    intro j hj
    obtain ⟨e,diff⟩ := exposes j hj
    have here (i : Nat) (hi : i < n) :
        scan step (tests e) r i = scan step (tests e) p i :=
      congrFun (congrFun same e) ⟨i,hi⟩
    have next := here (j+1) hj
    rw [scan,scan,here j (by omega)] at next
    cases hr : r (j+1) <;> cases hp : p (j+1)
    · rfl
    · rw [hr,hp] at next
      exact False.elim (diff next.symm)
    · rw [hr,hp] at next
      exact False.elim (diff next)
    · rfl

/-- One fresh source at i, followed by pure propagation. -/
def single (i : Nat) : Schedule := fun j => decide (j = i)

theorem from_last (p : Schedule) (j : Nat) :
    ∃ i ≤ j, ∀ x : Sample α, scan step x p j = scan step x (single i) j := by
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,fun _ => rfl⟩
  | succ j ih =>
    by_cases fresh : p (j+1) = true
    · exact ⟨j+1,Nat.le_refl _,fun _ => by simp [scan,fresh,single]⟩
    · obtain ⟨i,hi,eq⟩ := ih
      refine ⟨i,by omega,fun x => ?_⟩
      rw [scan,scan,eq]
      simp [fresh,single,show j+1 ≠ i by omega]

/-- To separate all schedules, separate each fresh value from the
propagation of every possible earlier fresh value. -/
theorem sufficient_iff :
    Sufficient (results n step tests) (profile n) ↔
      ∀ i j, i ≤ j → j+1 < n →
        ∃ e, tests e (j+1) ≠ step (j+1) (scan step (tests e) (single i) j) := by
  constructor
  · exact fun ok i j _ => forces_iff.mp (ok (single i)) j
  · intro sep p
    apply forces_iff.mpr
    intro j hj
    obtain ⟨i,hi,eq⟩ := from_last (step := step) p j
    obtain ⟨e,diff⟩ := sep i j hi hj
    exact ⟨e,by rw [eq]; exact diff⟩

end AsIf.Observation.Carry
