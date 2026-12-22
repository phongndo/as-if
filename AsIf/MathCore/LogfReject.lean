import AsIf.MathCore.LogfMain

/-!
The checks behind `logf` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Logf
open Program MathCore EFT.Lane LogTools Cross

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

/-! A walk needs each of its exceptions, and the right one. -/

/-- The first blocks of `up0`. -/
def short (hits : List (Nat × Nat × Int)) : Walk :=
  { up0 with blocks := 8, hits := hits.takeWhile fun x => Nat.blt x.1 (8*2^15) }

theorem walk_has_exceptions : 2 ≤ (short up0.hits).hits.length := by decide +kernel
theorem walk_accepts : (short up0.hits).clear grain = true := by decide +kernel
theorem walk_needs_exception : (short (up0.hits.drop 1)).clear grain = false := by decide +kernel
theorem walk_needs_right_input :
    (short (up0.hits.map fun x => (x.1, x.2.1+1, x.2.2))).clear grain = false := by decide +kernel
theorem walk_needs_right_midpoint :
    (short (up0.hits.map fun x => (x.1+1, x.2.1, x.2.2))).clear grain = false := by decide +kernel

/-! The constants of a walk have to be the powers of `e`, and each table entry the square of the one before. -/

theorem constants_accepted : up0.fits (upPowers.getD · ⟨0, 0⟩) 7 = true := by decide +kernel
theorem start_is_checked : ({ up0 with c := up0.c+2 } : Walk).fits (upPowers.getD · ⟨0, 0⟩) 7 = false := by
  decide +kernel
theorem step_is_checked : ({ up0 with step := up0.step+2 } : Walk).fits (upPowers.getD · ⟨0, 0⟩) 7 = false := by
  decide +kernel
theorem scale_is_checked : up0.fits (upPowers.getD · ⟨0, 0⟩) 8 = false := by decide +kernel
theorem sign_is_checked : up0.fits (downPowers.getD · ⟨0, 0⟩) 7 = false := by decide +kernel
theorem powers_are_checked : squares (upPowers.set 20 ⟨(upPowers.getD 20 ⟨0, 0⟩).M+8, 0⟩) = false := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

theorem table_is_needed : (hardWords.all fun x =>
    let m := ((Log2.decode x).1 &&& 0x7fffff#32).toNat
    !pointOk m (Log2.decode x).2.toInt) = true := by decide +kernel

theorem ordinary_inputs_pass : ((List.range 20).all fun i => pointOk (0x123456+i) 5) = true := by decide +kernel

/-! The error analysis needs every rounding error that the program keeps. -/

/-- Drop the low part of the leading coefficient. -/
def lostLow : Op → Op
  | .const 0xb22aaaab#32 => .const 0#32
  | op => op

/-- Change the last bit of the third coefficient. -/
def wrongCoefficient : Op → Op
  | .const 0x3eaaaaab#32 => .const 0x3eaaaaac#32
  | op => op

theorem error_needs_low_part :
    analyze (2^90) (body.map lostLow) small (bodyOk (2^90) (2^109)) = false := by decide +kernel
theorem error_needs_coefficient :
    analyze (2^90) (body.map wrongCoefficient) small (bodyOk (2^90) (2^109)) = false := by decide +kernel
theorem error_bound_is_tight : analyze (2^90) body small (bodyOk (2^90) (2^107)) = false := by decide +kernel
theorem sum_bound_is_tight :
    analyzeM (2^90) tailM (wide 5) (tailOk (2^90) (gap 5/2)) = false := by decide +kernel

/-! The branch near 1. -/

/-- `Strip.clear` with the constant `D` added to the polynomial. -/
noncomputable def shifted (D : Int) (s : Strip) : Bool := Sweep.forceMoments (Packed.moments 98 s.K) fun t =>
  Sweep.sweep t 98 s.K (388-s.a) 60 (oneMargin s.i) s.blocks
    (match Sweep.move s.lo (oneLine true) with | [] => [] | c::l => (c+D)::l) s.skip

/-- The shift that puts input `lo+n` on a midpoint. -/
def toMidpoint (s : Strip) (n : Nat) : Int :=
  2^(448-s.a) - oneTarget ((s.lo+n : Nat)*stride true) % 2^(449-s.a)

theorem strips_accept : (((minus.filter (·.K != 0)).take 4).all (shifted 0)) = true := by decide +kernel
theorem strips_reject_midpoint : (((minus.filter (·.K != 0)).take 4).all fun s =>
    !shifted (toMidpoint s 5) s && !shifted (toMidpoint s (s.hi-s.lo-1)) s) = true := by decide +kernel
theorem strips_cover : joined 1 (plus.drop 1) (2^17+1) = false := by decide +kernel
theorem near_bound_is_tight : analyze (2^70) one (interval 6 false) (oneOk (2^70) (oneGap 6/8) (2^144)) = false := by
  decide +kernel

/-! The table of hard cases needs exactly its results. -/

noncomputable def hardOk (x y : W) : Bool :=
  let m := ((Log2.decode x).1 &&& 0x7fffff#32).toNat
  sideOk (target ((m+2^16)/2^17) m (Log2.decode x).2.toInt) y

theorem hard_accepts : (ASIF_HARD_LOG.all fun l => hardOk (at1 l 0#32) (at1 l 1#32)) = true := by
  decide +kernel
theorem hard_rejects : (ASIF_HARD_LOG.all fun l => !hardOk (at1 l 0#32) (at1 l 1#32 + 1#32) &&
    !hardOk (at1 l 0#32) (at1 l 1#32 - 1#32)) = true := by decide +kernel

end AsIf.Logf
