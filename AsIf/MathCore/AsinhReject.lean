import AsIf.MathCore.AsinhRuns
import AsIf.MathCore.AsinhLow
import AsIf.MathCore.AsinhTail
/-!
The checks behind `asinhf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Asinh
open Arc Alg EFT EFT.Lane MathCore LogTools
open Hyp (Span)
open AsIf.Logf (tailM wide gap tailOk)

set_option Elab.async false
set_option maxRecDepth 100000

/-- A part with exceptions. -/
def sample : Part := near48[2]

def edit (f : Span → Span) (p : Part) : Part :=
  { p with sweep := match p.sweep with | .inl r => .inl r | .inr r => .inr (f r) }

/-! The sweep needs each exception, the second term and the odd multiples. -/

theorem sample_accepts : (sample.ok && sample.swept && sample.loose && sample.right good) = true := by decide +kernel
theorem sweep_needs_exceptions : (edit (fun r => { r with skip := [] }) sample).swept = false := by decide +kernel
theorem sweep_needs_term :
    (edit (fun r => { r with mix := { r.mix with b := -r.mix.b } }) sample).swept = false := by decide +kernel
theorem sweep_needs_offset :
    (edit (fun r => { r with mix := { r.mix with c := 0 } }) sample).swept = false := by decide +kernel

/-! The fields of the sweep, the rate, the ends and the cover are checked too. -/

theorem sound_ties_mix : { sample with w := sample.w + 1 }.sound = false := by decide +kernel
theorem sound_ties_rate : { sample with rate := sample.rate + 1 }.sound = false := by decide +kernel
theorem loose_needs_rate : { sample with rate := sample.rate - 1 }.loose = false := by decide +kernel
theorem starts_rejects : (edit (fun r => { r with lo := r.lo - 2^r.g }) sample).starts = false := by decide +kernel
theorem stops_rejects : (edit (fun r => { r with hi := r.hi + 2*2^r.g }) sample).stops = false := by decide +kernel
theorem cover_needs_all : covered (parts.filter fun p => !(p.lo == sample.lo)) sample.g (first sample.g)
    (last sample.g) = false := by decide +kernel

/-! The direct evaluation. The table is needed: the arithmetic alone is wrong on its inputs. -/

noncomputable def right (f : W → W) (x : W) : Bool := forceWord (f x) fun y => Asinh.between (-1) x y
noncomputable def plain (x : W) : W := coreF x fun r => addF r.hi r.lo fun w => w

theorem table_accepts : hardWords.all (right as_if_asinhf_cr) = true := by decide +kernel
theorem table_is_needed : hardWords.all (fun x => !right plain x) = true := by decide +kernel
theorem points_accept : sample.right (right plain) = true := by decide +kernel
theorem points_reject : sample.right (right fun x => plain x + 1#32) = false ∧
    sample.right (right fun x => plain x - 1#32) = false := by decide +kernel

/-! The two analyses of the polynomial need their gaps and coefficients. -/

/-- The first range. Its error is the largest. -/
def range : Range := ranges.headD ⟨0, 0, 0, 0, 0, 0, 0⟩

theorem poly_accepts : (lowFine lowM range && polyFine polyM range) = true := by decide +kernel
theorem low_needs_gap : lowFine lowM { range with d := range.d/2 } = false := by decide +kernel
theorem low_needs_coefficient : lowFine (lowM.set 0 (.op (.const 0x3bf71fec#32))) range = false := by decide +kernel
theorem poly_needs_gap : polyFine polyM { range with g := range.g/2 } = false := by decide +kernel
theorem poly_needs_coefficient : polyFine (polyM.set 55 (.op (.const 0xb1aaaaab#32))) range = false := by decide +kernel

/-! The analysis of the logarithm needs its gap. -/

theorem tail_accepts : (analyzeM (2^90) tailM (wide 3) fun ms => tailOk (2^90) (gap 3) ms) = true := by decide +kernel
theorem tail_needs_gap : (analyzeM (2^90) tailM (wide 3) fun ms => tailOk (2^90) (gap 3/4) ms) = false := by decide +kernel

end AsIf.Asinh
