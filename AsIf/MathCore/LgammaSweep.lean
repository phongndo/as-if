import AsIf.MathCore.LgammaFar
import AsIf.MathCore.LgammaPoint
import AsIf.MathCore.TrigammaSlices

/-! One theorem of a sweep of `lgammaf` over a part of a binade. -/

namespace AsIf.Lgamma
open AsIf.Stirling AsIf.EFT.Lane
open AsIf.Digamma (Plane Marks unitN unitS withLog)

/-- The significands from `start*2^u` to `stop*2^u` of the binade `c`, with the model `S`. -/
noncomputable def partOk (S : Model → Gen) (z : Plane) (Kt c u b top : Nat) (sizes : List (Nat × Nat)) (hard : List Nat) (cuts : Marks)
    (start stop : Nat) : Bool :=
  withLog z.P fun L => strip z (S L) Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop


/-- The integers from `m + start*2^a` to `m + stop*2^a` with the fractions from `f0` to `f1`, below 0. -/
noncomputable def rowsOk (z : Plane) (K1 K0 n0 s0 K2 n1 s1 dX kt K Kt Y a m f0 L f1 : Nat) (sizes cs : List (Nat × Nat)) (hard : List Nat)
    (cuts : Marks) (start stop : Nat) : Bool :=
  withLog z.P fun T => Trigamma.slices z (poleG z.P K1 T) (ringG z.P K0 T n0 s0) (leftG z.P K2 T n1 s1) dX kt K Kt Y a m f0 L f1 sizes cs hard
    cuts start stop


/-- The runs of the code in several theorems. -/
theorem codes_join {neg : Bool} {b o : Nat} {cuts : Marks} (l : List (List (Nat × Nat × Nat))) (e : (cuts.flatMap fun ex => ex.2) = l.flatten)
    (h : ∀ u ∈ l, codes neg b o [([], u)] = true) : codes neg b o cuts = true := by
  unfold codes at h ⊢
  simp only [List.all_eq_true, List.mem_singleton, forall_eq] at h ⊢
  intro ex he t ht
  have m : t ∈ l.flatten := e ▸ List.mem_flatMap.mpr ⟨ex, he, ht⟩
  obtain ⟨u, hu, m⟩ := List.mem_flatten.mp m
  exact h u hu t m

end AsIf.Lgamma
