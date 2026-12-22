import AsIf.MathCore.CauchyAll

/-!
The checks behind `cauchy_pdff` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Cauchy
open Alg Packed Sweep MathCore

set_option Elab.async false

/-- The first 27 blocks of the binade 147, with the listed input 8442587. -/
def small : Run := ⟨147, 26, 11, 8388608, 27, 8388608, 8443904, 489875083954, 481272564398, [8442587]⟩

noncomputable def clears (u : Run) : Bool :=
  forceMoments (moments (28+6*u.k) u.k) fun s => u.clear s

theorem small_accepted : clears small = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears { small with skip := [] } = false := by decide +kernel
/-- Half of the bound for the rest of the Taylor series is not enough. -/
theorem needs_tail : clears { small with E := small.E/2 } = false := by decide +kernel
/-- A hundred times the distance is not true. -/
theorem needs_distance : clears { small with D := 100*small.D } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : clears { small with h := 28 } = false := by decide +kernel

theorem sizes_accept : ({ small with n := 526, hi := 9465531 } : Run).ok = true := by decide +kernel
theorem sizes_need_margin : ({ small with n := 526, hi := 9465531, D := small.E } : Run).ok = false := by
  decide +kernel
theorem sizes_need_blocks : ({ small with n := 525, hi := 9465531 } : Run).ok = false := by
  decide +kernel
theorem sizes_need_spacing : ({ small with n := 527, hi := 9465532 } : Run).ok = false := by
  decide +kernel

/-- A binade without its first run is not covered. -/
theorem cover_needs_runs : chain (runs.filter fun u => Nat.beq u.b 147) (2^23) = true ∧
    chain ((runs.filter fun u => Nat.beq u.b 147).drop 1) (2^23) = false := by decide +kernel

/-- A midpoint has distance zero, and a representable number the full distance. -/
theorem gap_of_midpoint : gap (3*2^174) (2^174) = 0 ∧ gap (4*2^174) (2^174) = 2^172 := by decide +kernel

/-- For the input closest to a midpoint, the distance alone does not show that the pair of the
scaling step is normalized. The arithmetic does. -/
theorem needs_run : Nat.ble (22*exact 188 14889020) (2^48*gap (exact 188 14889020)
    (2^(200 - fine (exact 188 14889020)))) = false ∧ pointB 188 14889020 = true := by decide +kernel

/-- The third word of `1/pi` matters: without it the constant misses `1/pi` by more than `2^-56`. -/
theorem needs_third_word : ¬ Model.Within (Real32.rv p0 + Real32.rv p1 - (invPi:Rat)/2^200) (1/2^56) ∧
    Model.Within (Real32.rv p0 + Real32.rv p1 + Real32.rv p2 - (invPi:Rat)/2^200) (1/2^76) := by
  refine ⟨?_, words_near⟩
  unfold Model.Within
  decide +kernel

end AsIf.Cauchy
