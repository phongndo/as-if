import AsIf.Optimizations.SignedGuard
import AsIf.Optimizations.OrderedStripes

/-!
Two parallel reductions of binary64 terms. The signed and magnitude
accumulators can have different stripe widths, horizontal reductions
and tails. Only the magnitude accumulator is required to operate
on nonnegative inputs. The returned value is a binary32 word.
-/

namespace AsIf.Optimizations.SignedStripes
open Format IEEE754 SignedDistance

private def signed : Striped.Reduction Nat where
  zero := 0
  add := fadd binary64 .rn 0
  valid := valid binary64
  result l a := ∃ u, Tree binary64 l a u
  empty := ⟨0, .empty⟩
  leaf h := ⟨_, .leaf h⟩
  join left right := by
    obtain ⟨_, hl⟩ := left
    obtain ⟨_, hr⟩ := right
    exact ⟨_, .join hl hr⟩

/-- `ks` and `km` are the base-two logarithms of the two lane counts. -/
def run (ks km : Nat) (xs : List Nat) :=
  let a := Striped.tree signed ks xs
  let w := OrderedStripes.tree binary64 km (xs.map (magnitude binary64))
  SignedGuard.run xs a w

theorem correct (ks km : Nat) {xs : List Nat}
    (input : ∀ x ∈ xs, valid binary64 x) :
    run ks km xs = f64ToF32Mode .rn (xs.foldl (fadd binary64 .rn 0) 0) := by
  have finite : ∀ x ∈ xs.map (magnitude binary64), x ≤ binary64.inf := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_of_lt (input z hz).2
  obtain ⟨_, perm, _, sum⟩ := Striped.tree_correct (f := signed) ks input
  obtain ⟨_, order, norm⟩ := OrderedStripes.tree_correct km finite
  exact SignedGuard.independent input perm sum order norm

end AsIf.Optimizations.SignedStripes
