import AsIf.MathCore.J0Near

/-!
The checks of the zones of `j0f` below 8 reject wrong facts. Each case is the check of one piece of `J0Near1-4` with one thing
changed, next to the unchanged one. The pieces are small ones that list an input: piece 13 of zone 16 (segment 1, 3947 inputs)
and piece 13 of zone 20 (segment 2, 24004 inputs).
-/

namespace AsIf.J0
open MathCore EFT.Lane Alg Erf BesselI BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The two pieces as they are. -/
theorem pieces_accepted : sliceOk (jLocal 0) (seg (zone 16).seg) (zone 16) ((pieces16.drop 13).take 1) = true ∧
    sliceOk (jLocal 0) (seg (zone 20).seg) (zone 20) ((pieces20.drop 13).take 1) = true := by decide +kernel

/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : sliceOk (jLocal 0) (seg (zone 16).seg) (zone 16) (((pieces16.drop 13).take 1).map fun p => { p with band := { p.band with skip := [] } }) = false ∧
    sliceOk (jLocal 0) (seg (zone 20).seg) (zone 20) (((pieces20.drop 13).take 1).map fun p => { p with band := { p.band with skip := [] } }) = false := by decide +kernel

/-- A larger distance than the sweep clears, `D+c`, is not clear: `2^10` times in the small piece of zone 16, eight times in
the piece of zone 20. In the piece of zone 16, 8 and 64 times the distance are still clear (checked once, 2026-12-23): its 3947 inputs hold no
other input that close to a midpoint. -/
theorem needs_distance : sliceOk (jLocal 0) (seg (zone 16).seg) (zone 16) (((pieces16.drop 13).take 1).map fun p => { p with band := { p.band with D := 2^10*(p.band.D+p.band.c) } }) = false ∧
    sliceOk (jLocal 0) (seg (zone 20).seg) (zone 20) (((pieces20.drop 13).take 1).map fun p => { p with band := { p.band with D := 8*(p.band.D+p.band.c) } }) = false := by decide +kernel

/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : sliceOk (jLocal 0) (seg (zone 16).seg) (zone 16) (((pieces16.drop 13).take 1).map fun p => { p with j := p.j+1 }) = false ∧
    sliceOk (jLocal 0) (seg (zone 20).seg) (zone 20) (((pieces20.drop 13).take 1).map fun p => { p with j := p.j+1 }) = false := by decide +kernel

/-- An error that is `2^12` times as large does not fit. -/
theorem needs_errors : sliceOk (jLocal 0) ⟨(seg (zone 16).seg).z, 2^12*(seg (zone 16).seg).a, 2^12*(seg (zone 16).seg).b⟩ (zone 16) ((pieces16.drop 13).take 1) = false ∧
    sliceOk (jLocal 0) ⟨(seg (zone 20).seg).z, 2^12*(seg (zone 20).seg).a, 2^12*(seg (zone 20).seg).b⟩ (zone 20) ((pieces20.drop 13).take 1) = false := by decide +kernel

/-- The zero of segment 1 in the wrong place: the pieces of segment 2 do not fit segment 1. -/
theorem needs_segment : sliceOk (jLocal 0) (seg 1) (zone 20) ((pieces20.drop 13).take 1) = false := by decide +kernel

end AsIf.J0
