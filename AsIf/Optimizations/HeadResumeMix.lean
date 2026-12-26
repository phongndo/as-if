import AsIf.Optimizations.HeadSurveys.Instances

/-!
The three resumed components, including the budget-optimal choices of
their weights, instantiate the general Pareto theorem for mixtures of
adaptive surveys. The score component retains its original fuel until
a restart. The surveys can use different weights.
-/

namespace AsIf.Head.Box.Index.Resume

variable {l u : Scores} {n x y z : Nat}

/-- The score component, the forward survey and the reverse survey.
Zero weights are allowed. The two survey weights can differ. -/
def three (l u : Scores) (n x y z : Nat) : Mixture :=
  let h := best l n
  let p := (above u n h).length
  [(x, tree n l u (search n l u n)),
   (y, adaptive false n h l u p), (z, adaptive true n h l u p)]

theorem three_mass (l u : Scores) (n x y z : Nat) :
    mass (three l u n x y z) = x + y + z := by simp [three, mass, Nat.add_assoc]

namespace Surveys

theorem three_admissible (hv : Inside l u l n) (hn : 0 < n) (x y z : Nat) :
    Admissible l u n (three l u n x y z) := by
  have hh := best_top l hn
  intro entry mem
  simp only [three, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply Policy.score hv hh rfl
    have nd : (best l n :: above u n (best l n)).Nodup :=
      List.nodup_cons.mpr ⟨by simp [above, mem_rivals], rivals_nodup ..⟩
    have sub : best l n :: above u n (best l n) ⊆ List.range n := by
      intro i hit
      apply List.mem_range.mpr
      rcases List.mem_cons.mp hit with rfl | rival
      · exact hh.1
      · exact (mem_rivals.mp rival).1
    simpa [Nat.lt_iff_add_one_le] using nd.length_le_of_subset sub
  · exact Policy.adaptive hv hh rfl false
  · exact Policy.adaptive hv hh rfl true

end Surveys

/-- The whole three-component family is Pareto-undominated among sound
finite mixtures. Only score probes carry a cost. -/
theorem three_pareto (hv : Inside l u l n) (hn : 0 < n) (pos : 0 < x + y + z) :
    Pareto l u n (three l u n x y z) :=
  (Surveys.three_admissible hv hn x y z).pareto hv hn (by rw [three_mass]; exact pos)

theorem balance_pareto {f : Nat → Nat} (hv : Inside l u l n) (hn : 0 < n)
    (pos : 0 < mass (balance l u n f)) : Pareto l u n (balance l u n f) := by
  let p := (splitCounts l u n).1
  let q := (splitCounts l u n).2
  let x := delta q * f (p + q)
  let y := if q = 0 then 1 else f (p + 1)
  change 0 < mass (three l u n x y y) at pos
  rw [three_mass] at pos
  exact three_pareto hv hn pos

theorem tuned_pareto (hv : Inside l u l n) (hn : 0 < n) : Pareto l u n (tuned l u n) :=
  balance_pareto hv hn (tuned_upper hn (rfl :
    splitCounts l u n = ((splitCounts l u n).1, (splitCounts l u n).2))).2.1

end AsIf.Head.Box.Index.Resume
