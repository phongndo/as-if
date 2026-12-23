import AsIf.MathCore.LambertWAll

/-!
The checks behind `lambert_w0f` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Lam
open MathCore Grid

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! A sweep needs each exception, the right one, and its tolerance. -/

def shortWalk (rel : Nat) (skip : List Nat) : Walk := { p38a.w with rel := rel, skip := skip }

theorem sweep_accepts : (shortWalk p38a.w.rel p38a.w.skip).part 0 1 = true := by decide +kernel
theorem sweep_needs_exception :
    (shortWalk p38a.w.rel (p38a.w.skip.erase 2400669)).part 0 1 = false := by decide +kernel
theorem sweep_needs_right_exception :
    (shortWalk p38a.w.rel (p38a.w.skip.map fun n => cond (Nat.beq n 2400669) 2400670 n)).part 0 1 = false := by
  decide +kernel
theorem sweep_needs_tolerance : (shortWalk (4*p38a.w.rel) p38a.w.skip).part 0 1 = false := by decide +kernel

/-! The tolerance has to cover the error of the iteration, and the exponent has to fit the midpoints. -/

theorem run_accepts : p17.ok = true := by decide +kernel
theorem run_needs_tolerance : Run.ok { p17 with w := { p17.w with rel := p17.w.rel - 10 } } = false := by decide +kernel
theorem run_needs_exponent : Run.ok { p18 with e := 5 } = false := by decide +kernel
theorem cover_needs_first : coverAll (runs.drop 1) = false := by decide +kernel
theorem cover_needs_last : coverAll (runs.take (runs.length - 1)) = false := by decide +kernel

/-! A skipped midpoint needs its own input. -/

def place (u : Run) (n : Nat) : Int := u.w.point (u.w.lo + (n : Int))

theorem item_accepts : itemOk exempt (place p26 359002) ⟨359002, 0x3e180fc6, 0, 0⟩ = true := by decide +kernel
theorem item_needs_input : itemOk exempt (place p26 359002) ⟨359002, 0x3e180fc7, 0, 0⟩ = false := by decide +kernel
theorem item_needs_midpoint : itemOk exempt (place p26 359003) ⟨359003, 0x3e180fc6, 0, 0⟩ = false := by decide +kernel
theorem far_accepts : itemOk exempt (place p38a 737542) ⟨737542, 0, 1742, 0⟩ = true := by decide +kernel
theorem far_needs_spacing : itemOk exempt (place p38a 737542) ⟨737542, 0, 1743, 0⟩ = false := by decide +kernel

/-! The arithmetic alone is wrong for an input of the table, and undecided for a tie. -/

theorem table_input_accepts : itemOk exempt (place p26 744759) ⟨744759, 0x3e1faebd, 0, 0⟩ = true := by decide +kernel
theorem table_input_is_wrong : itemOk [] (place p26 744759) ⟨744759, 0x3e1faebd, 0, 0⟩ = false := by decide +kernel
theorem tie_accepts : itemOk exempt (place p38a 2400669) ⟨2400669, 0x3824a345, 0, 0⟩ = true := by decide +kernel
theorem tie_is_undecided : itemOk hardWords (place p38a 2400669) ⟨2400669, 0x3824a345, 0, 0⟩ = false := by decide +kernel
theorem ties_reject : (ties.all fun t => !tieOk { t with y := t.y + 1#32 } && !tieOk { t with y := t.y - 1#32 }) = true := by
  decide +kernel

/-! The first guess needs the right words from the library: two logarithms, or a reciprocal root. -/

noncomputable def starts (x : W) (a b : Nat) : Bool := startK x (code x) a b fun _ => true

theorem logs_accept : starts 0x40400000#32 1066180436 1036033064 = true := by decide +kernel
theorem first_log_rejects : starts 0x40400000#32 1066180437 1036033064 = false := by decide +kernel
theorem second_log_rejects : starts 0x40400000#32 1066180436 1036033063 = false := by decide +kernel
theorem root_accepts : starts 0xbea8f5c3#32 1074595854 0 = true := by decide +kernel
theorem root_rejects : starts 0xbea8f5c3#32 1074595855 0 = false := by decide +kernel

/-! Every result of the table is the only one that fits. -/

theorem entries_reject : (hardPairs.all fun p => !entryOk (p.1, p.2 + 1#32) && !entryOk (p.1, p.2 - 1#32)) = true := by
  decide +kernel

end AsIf.Lam
