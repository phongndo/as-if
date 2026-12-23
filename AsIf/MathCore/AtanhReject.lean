import AsIf.MathCore.AtanhRuns
import AsIf.MathCore.AtanhLow

/-!
The checks behind `atanhf` reject wrong facts. Each case is one of the real computations with one thing changed, next
to the unchanged one.
-/

namespace AsIf.Atanh
open Arc Alg EFT EFT.Lane MathCore LogTools
open Sweep (forceNat)

set_option Elab.async false
set_option maxRecDepth 100000

/-- A piece with exceptions, and the pieces around it. -/
def before : Piece := pieces[29]
def sample : Piece := pieces[30]
def after : Piece := pieces[31]

/-! The chain: the derivative, the constant term, the error and the ends. -/

theorem chain_accepts : (sample.smooth && chain before [sample, after]) = true := by decide +kernel
theorem smooth_needs_centre : { sample with C := sample.C + 1 }.smooth = false := by decide +kernel
theorem smooth_needs_degree : { sample with deg := sample.deg - 2 }.smooth = false := by decide +kernel
theorem smooth_needs_bound : { sample with eps := sample.eps/2 }.smooth = false := by decide +kernel
theorem joins_needs_base : before.joins { sample with base := sample.base + sample.eps*4 } = false := by decide +kernel
theorem joins_needs_error : before.joins { sample with err := before.err } = false := by decide +kernel
theorem chain_needs_all : chain before [after] = false := by decide +kernel

/-! The sweep and its fields. -/

theorem sweep_accepts : (sample.clear && sample.inside && sample.tolerant) = true := by decide +kernel
theorem sweep_needs_exceptions : { sample with skip := [] }.clear = false := by decide +kernel
theorem sweep_needs_input : { sample with lo := sample.lo + 1 }.clear = false := by decide +kernel
theorem inside_needs_binade : { sample with g := sample.g + 1 }.inside = false ∧
    { sample with g := sample.g - 1 }.inside = false := by decide +kernel
theorem tolerant_needs_distance : { sample with D := sample.D - 2^90 }.tolerant = false := by decide +kernel

/-! The direct evaluation. The table is needed: the arithmetic alone is wrong on its inputs. -/

noncomputable def right (f : W → W) (a : W) : Bool := forceWord (f a) fun y => forceNat y.toNat fun i =>
  forceInt (val a) fun X => Nat.blt i 0x7f800000 && side false (i-1) X && side true i X
noncomputable def plain (a : W) : W := mainF a fun w => w

theorem table_accepts : hardWords.all (right as_if_atanhf_cr) = true := by decide +kernel
theorem table_is_needed : hardWords.all (fun x => !right plain x) = true := by decide +kernel
theorem points_accept : (sample.hits (right plain) && topOk (right plain) 0 8) = true := by decide +kernel
theorem points_reject : sample.hits (right fun x => plain x + 1#32) = false ∧
    sample.hits (right fun x => plain x - 1#32) = false ∧ topOk (right fun x => plain x + 1#32) 0 8 = false := by
  decide +kernel

/-! The analysis of the polynomial needs its gap and its first coefficient. -/

/-- The first range. Its error is the largest. -/
def range : Nat × Nat × Nat := ranges.headD (0, 0, 0)

theorem poly_accepts : polyFine polyM range = true := by decide +kernel
theorem poly_needs_gap : polyFine polyM (range.1, range.2.1, range.2.2/2) = false := by decide +kernel
theorem poly_needs_coefficient : polyFine (polyM.set 0 (.op (.const 0x3e8bda39#32))) range = false := by decide +kernel

end AsIf.Atanh
