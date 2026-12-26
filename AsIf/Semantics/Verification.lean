import AsIf.Semantics.Pruning

/-!
A fixed target is to be accepted, and any state with a different
observation rejected. A deterministic verifier's path on that target
is itself a certificate. Conversely a list of probes supporting such a
certificate can be checked with early exit. This moves lower bounds on
fixed certificates to *successful* adaptive runs, independently of
the rejection behavior.
-/

namespace AsIf.Observation.Verification

abbrev Test (Q R : Type) := Protocol Unit Q R Bool

variable {X Q R A : Type} (read : X → Q → R)

def answer (t : Test Q R) (x : X) :=
  Protocol.run (fun _ q y => read y q) (fun _ => x) t

def path (t : Test Q R) (x : X) :=
  (Protocol.trace () (fun _ q y => read y q) (fun _ => x) t).map Prod.fst

def agrees (probes : List Q) (x y : X) := ∀ q ∈ probes, read x q = read y q

theorem follow (t : Test Q R) (x y : X) (same : agrees read (path read t x) y x) :
    answer read t y = answer read t x := by
  induction t with
  | done => rfl
  | ask g q next ih =>
    cases g
    have eq : read y q = read x q := same q (by simp [path,Protocol.trace])
    simp only [answer,Protocol.run,eq]
    apply ih
    exact fun b mem => same b (List.mem_cons_of_mem _ mem)

/-- Accept exactly the states with the target observation. -/
def Checks (valid : X → Prop) (obs : X → A) (x : X) (t : Test Q R) :=
  ∀ y, valid y → (answer read t y = true ↔ obs y = obs x)

theorem certificate {valid : X → Prop} {obs : X → A} {x : X} {t : Test Q R}
    (ok : Checks read valid obs x t) (here : valid x) :
    Forces (fun y => valid y ∧ agrees read (path read t x) y x) obs (obs x) := by
  rintro y ⟨hy,agree⟩
  exact (ok _ hy).mp ((follow read t x y agree).trans ((ok x here).mpr rfl))

variable [DecidableEq R]

def compare (x : X) : List Q → Test Q R
  | [] => .done true
  | q :: qs => .ask () q (fun r => if r = read x q then compare x qs else .done false)

theorem compare_iff (x y : X) (qs : List Q) :
    answer read (compare read x qs) y = true ↔ agrees read qs y x := by
  induction qs with
  | nil => simp [answer,Protocol.run,compare,agrees]
  | cons q qs ih =>
    by_cases eq : read y q = read x q
    · simp only [answer,compare,Protocol.run,ite_eq_left eq]
      exact ih.trans (by simp [agrees,eq])
    · simp [answer,compare,Protocol.run,eq,agrees]

theorem compare_cost (x y : X) (qs : List Q) :
    (path read (compare read x qs) y).length ≤ qs.length := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    simp only [path,compare,Protocol.trace,ite_true,List.map_cons,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.succ_le_succ (Nat.zero_le _)

theorem checks_iff (valid : X → Prop) (obs : X → A) {x : X} (here : valid x)
    (stable : ∀ y, valid y → obs y = obs x → read y = read x) (d : Nat) :
    (∃ t, Checks read valid obs x t ∧ ∀ y, valid y → (path read t y).length ≤ d) ↔
      ∃ qs, qs.length ≤ d ∧ Forces (fun y => valid y ∧ agrees read qs y x) obs (obs x) := by
  constructor
  · rintro ⟨t,ok,budget⟩
    exact ⟨_,budget _ here,certificate read ok here⟩
  · rintro ⟨qs,cost,force⟩
    refine ⟨compare read x qs,?_,fun y _ => Nat.le_trans (compare_cost read x y qs) cost⟩
    intro y hy
    rw [compare_iff]
    exact ⟨fun agree => force y ⟨hy,agree⟩,fun eq q _ => congrFun (stable _ hy eq) q⟩

end AsIf.Observation.Verification
