import AsIf.MathCore.RcbrtCore

/-!
The kernel evaluates the core of `as_if_rcbrtf_cr` at the 53 inputs that the sweep skips, and
checks that each result is the word nearest to `(2^r*m/2^23)^(-1/3)`.
-/

namespace AsIf.Rcbrt

set_option maxRecDepth 100000

theorem points0 : (points near0).all (rightAt 0) = true := by decide +kernel
theorem points1 : (points near1).all (rightAt 1) = true := by decide +kernel
theorem points2 : (points near2).all (rightAt 2) = true := by decide +kernel

/-- The listed inputs. -/
theorem listed {r m : Nat} (hr : r < 3)
    (hl : m ∈ points (match r with | 0 => near0 | 1 => near1 | _ => near2)) : ∃ n, Right r m n :=
  match r, hr with
  | 0, _ => rightAt_sound (List.all_eq_true.mp points0 m hl)
  | 1, _ => rightAt_sound (List.all_eq_true.mp points1 m hl)
  | 2, _ => rightAt_sound (List.all_eq_true.mp points2 m hl)

end AsIf.Rcbrt
