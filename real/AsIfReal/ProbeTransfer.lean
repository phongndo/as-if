import AsIf.Semantics.Verification

/-!
# When does an exact verification budget transfer?

An implementation can return a different encoding. It must preserve
and reflect agreement with the target for every probe. A surjective
view guarantees witnesses for lower bounds as well as upper bounds.
-/

namespace AsIfReal.ProbeTransfer

open AsIf.Observation
open AsIf.Observation.Verification (Checks path checks_iff)

theorem transfer {X Y Q R S A : Type} [DecidableEq R] [DecidableEq S]
    (run : X → Q → R) (read : Y → Q → S) (obs : Y → A)
    (valid : X → Prop) (legal : Y → Prop) (view : X → Y)
    (x : X) (here : valid x)
    (into : ∀ t, valid t → legal (view t))
    (onto : ∀ v, legal v → ∃ t, valid t ∧ view t = v)
    (same : ∀ t, valid t → ∀ q, run t q = run x q ↔ read (view t) q = read (view x) q)
    (exactObs : ∀ v, legal v → (read v = read (view x) ↔ obs v = obs (view x))) (d : Nat) :
    (∃ t, Checks run valid run x t ∧ ∀ y, valid y → (path run t y).length ≤ d) ↔
    (∃ t, Checks read legal obs (view x) t ∧ ∀ y, legal y → (path read t y).length ≤ d) := by
  rw [checks_iff run _ _ here (fun _ _ h => h),
      checks_iff read _ _ (into _ here) (fun _ hv => (exactObs _ hv).mpr)]
  constructor
  · rintro ⟨qs, budget, check⟩
    refine ⟨qs, budget, ?_⟩
    rintro v ⟨hv, eq⟩
    obtain ⟨t, ht, rfl⟩ := onto v hv
    have good := check t ⟨ht, fun q h => (same t ht q).mpr (eq q h)⟩
    exact (exactObs _ hv).mp (funext fun q => (same _ ht q).mp (congrFun good q))
  · rintro ⟨qs, budget, check⟩
    refine ⟨qs, budget, ?_⟩
    rintro t ⟨ht, eq⟩
    have good := check (view t) ⟨into _ ht, fun q h => (same t ht q).mp (eq q h)⟩
    funext q
    exact (same t ht q).mpr (congrFun ((exactObs _ (into _ ht)).mpr good) q)

end AsIfReal.ProbeTransfer
