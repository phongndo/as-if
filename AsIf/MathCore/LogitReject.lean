import AsIf.MathCore.LogitTable

/-! The checks behind `logitf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. -/

namespace AsIf.Logit
open MathCore EFT EFT.Lane Grid Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem span273_accepts : cellWith span273 (backAt job.inv span273.g walk273.u span273.n 7 7) 0 span273.skip = true := by decide +kernel
theorem span273_needs_exception : cellWith span273 (backAt job.inv span273.g walk273.u span273.n 7 7) 0 (span273.skip.erase 12603) = false := by decide +kernel
theorem span273_needs_right_exception : cellWith span273 (backAt job.inv span273.g walk273.u span273.n 7 7) 0 (12604 :: span273.skip.erase 12603) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem span273_needs_terms : cellWith span273 (backAt job.inv span273.g walk273.u 2 7 7) 0 span273.skip = false := by decide +kernel

theorem range1_accepts : cellWith range1 (oddsAt range1.n 6 direct1.c) 23 range1.skip = true := by decide +kernel
theorem range1_needs_exception : cellWith range1 (oddsAt range1.n 6 direct1.c) 23 (range1.skip.erase 1472181) = false := by decide +kernel
theorem range1_needs_right_exception : cellWith range1 (oddsAt range1.n 6 direct1.c) 23 (1472182 :: range1.skip.erase 1472181) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem range1_needs_terms : cellWith range1 (oddsAt 2 6 direct1.c) 23 range1.skip = false := by decide +kernel

/-! Next to a midpoint only the right input passes, and only the right result. -/

theorem input_is_exact : ((List.range 5).map fun d => job.besideOk span273.g (-15912645) (0x3489cc34#32 + BitVec.ofNat 32 d)) =
    [false, false, true, false, false] := by decide +kernel

/-- Without an input next to the midpoint only the two neighbours pass. -/
theorem gap_is_exact : ((List.range 5).map fun d => job.gapOk span0.g (-13355271) (0x00000002#32 + BitVec.ofNat 32 d)) =
    [false, false, true, true, false] := by decide +kernel

theorem result_is_exact : ((List.range 5).map fun d => job.backIs (val 0x03d2f29f#32).toNat (1118133037 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

theorem point_is_exact : ((List.range 5).map fun d => pointIs (oddsOne direct1.c) 25 (10496181) (1061779873 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

/-- The check of one entry with the result `y`. -/
noncomputable def entryOk (x : W) (y : Nat) : Bool := job.backIs (val x).toNat y

theorem table_is_exact : (hardWords.all fun x => let y := (as_if_logitf_cr x).toNat % 2^31
    entryOk x y && !entryOk x (y+1) && !entryOk x (y-1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_logitf_cr x) = true := by decide +kernel

/-! The ranges. -/

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (directs.all fun d => !Direct.fits { d with r := { d.r with rel := d.r.rel-4096 } }) = true ∧
    (walks.all fun w => !job.fits { w.1 with r := { w.1.r with rel := w.1.r.rel-4096 } }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (range1.sound && !Span.sound { range1 with c0 := range1.c0+1, count := range1.count-1 } &&
    !Span.sound { range1 with count := range1.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range directs.length).all fun i =>
    !coverOk ((directs.eraseIdx i).map (·.r)) false 0x3e800000 0x3efff800) = true := by decide +kernel

theorem every_walk_is_needed : ((List.range 124).all fun i =>
    let spans := (walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)
    (List.range spans.length).all fun k => !coverOk (spans.eraseIdx k) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by decide +kernel

/-- Each edge between two binades is the first code of its kind. -/
theorem edges_are_exact : ((List.range 125).all fun i => !job.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) false &&
    !job.edgeAt (2^30) (edges.getD i 0) (floorOf i) true) = true := by decide +kernel

end AsIf.Logit
