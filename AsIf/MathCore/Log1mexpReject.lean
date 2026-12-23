import AsIf.MathCore.Log1mexpTable

/-! The checks behind `log1mexpf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Grid Sigmoid1
open Logit (Job backAt floorOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem span174_accepts : cellWith span174 (backAt job.inv span174.g walk174.u span174.n 8 8) 0 span174.skip = true := by decide +kernel
theorem span174_needs_exception : cellWith span174 (backAt job.inv span174.g walk174.u span174.n 8 8) 0 (span174.skip.erase 19139) = false := by decide +kernel
theorem span174_needs_right_exception : cellWith span174 (backAt job.inv span174.g walk174.u span174.n 8 8) 0 (19140 :: span174.skip.erase 19139) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem span174_needs_terms : cellWith span174 (backAt job.inv span174.g walk174.u 2 8 8) 0 span174.skip = false := by decide +kernel

theorem range22_accepts : cellWith range22 (sizeAt range22.n 9 9 direct22.c) 29 range22.skip = true := by decide +kernel
theorem range22_needs_exception : cellWith range22 (sizeAt range22.n 9 9 direct22.c) 29 (range22.skip.erase 1941178) = false := by decide +kernel
theorem range22_needs_right_exception : cellWith range22 (sizeAt range22.n 9 9 direct22.c) 29 (1941179 :: range22.skip.erase 1941178) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem range22_needs_terms : cellWith range22 (sizeAt 2 9 9 direct22.c) 29 range22.skip = false := by decide +kernel

/-! Next to a midpoint only the right input passes, and only the right result. -/

theorem input_is_exact : ((List.range 5).map fun d => job.besideOk span174.g (-11777341) (0x1f116ab6#32 + BitVec.ofNat 32 d)) =
    [false, false, true, false, false] := by decide +kernel

/-- Without an input next to the midpoint only the two neighbours pass. -/
theorem gap_is_exact : ((List.range 5).map fun d => job.gapOk span0.g (-13355271) (0x00000002#32 + BitVec.ofNat 32 d)) =
    [false, false, true, true, false] := by decide +kernel

theorem result_is_exact : ((List.range 5).map fun d => job.backIs (val 0x03d2f29f#32).toNat (1118133037 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

theorem point_is_exact : ((List.range 5).map fun d => pointIs (sizeOne direct22.c) 22 (16621242) (1016936894 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

/-- The check of one entry with the result `y`. -/
noncomputable def entryOk (x : W) (y : Nat) : Bool :=
  cond (Nat.blt x.toNat 0x3e800000) (job.backIs (val x).toNat y) (hardOk (sizeOne 1) x y)

theorem table_is_exact : (hardWords.all fun x => let y := (as_if_log1mexpf_cr x).toNat % 2^31
    entryOk x y && !entryOk x (y+1) && !entryOk x (y-1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_log1mexpf_cr x) = true := by decide +kernel

/-! The ranges. -/

/-- The smallest separation that the error bound of a range allows. -/
def least (r : Sigmoid1.Span) : Nat :=
  cond (decide ((17*2^r.g : Nat) ≤ 4*r.lo)) ((((960*2^r.g + 43*(r.hi - 1))*2^32 + (20*2^r.g - 1 : Nat))/(20*2^r.g : Nat)).toNat)
    ((zones.find? fun z => decide ((z.1*2^r.g : Nat) ≤ 4*r.lo) && decide (4*(r.hi - 1) < (z.2.1*2^r.g : Nat))).elim 0 (·.2.2*2^32))

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (directs.all fun d => Direct.fits { d with r := { d.r with rel := least d.r } } &&
    !Direct.fits { d with r := { d.r with rel := least d.r - 1 } }) = true ∧
    (walks.all fun w => !job.fits { w.1 with r := { w.1.r with rel := w.1.r.rel-4096 } }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (range1.sound && !Span.sound { range1 with c0 := range1.c0+1, count := range1.count-1 } &&
    !Span.sound { range1 with count := range1.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range directs.length).all fun i =>
    !coverOk ((directs.eraseIdx i).map (·.r)) false 0x3e800000 0x42180000) = true := by decide +kernel

theorem every_walk_is_needed : ((List.range 124).all fun i =>
    let spans := (walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)
    (List.range spans.length).all fun k => !coverOk (spans.eraseIdx k) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by decide +kernel

/-- Each edge between two binades is the first code of its kind. -/
theorem edges_are_exact : ((List.range 125).all fun i => !job.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) false &&
    !job.edgeAt (2^30) (edges.getD i 0) (floorOf i) true) = true := by decide +kernel

end AsIf.Log1mexp
