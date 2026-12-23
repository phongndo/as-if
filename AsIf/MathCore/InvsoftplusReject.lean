import AsIf.MathCore.InvsoftplusTable

/-!
The checks behind `invsoftplusf` reject wrong facts. Each case is one of the real computations with one thing changed, next to
the unchanged one.
-/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Grid Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem span100_accepts : cellWith span100 (backAt span100.g walk100.u span100.n 6 8) 12 span100.skip = true := by decide +kernel
theorem span100_needs_exception : cellWith span100 (backAt span100.g walk100.u span100.n 6 8) 12 (span100.skip.erase 99803) = false := by decide +kernel
theorem span100_needs_right_exception : cellWith span100 (backAt span100.g walk100.u span100.n 6 8) 12 (99804 :: span100.skip.erase 99803) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem span100_needs_terms : cellWith span100 (backAt span100.g walk100.u 2 6 8) 12 span100.skip = false := by decide +kernel

theorem range105_accepts : cellWith range105 (sizeAt direct105.up range105.n 6 8 direct105.c) 138 range105.skip = true := by decide +kernel
theorem range105_needs_exception : cellWith range105 (sizeAt direct105.up range105.n 6 8 direct105.c) 138 (range105.skip.erase 1137794) = false := by decide +kernel
theorem range105_needs_right_exception : cellWith range105 (sizeAt direct105.up range105.n 6 8 direct105.c) 138 (1137795 :: range105.skip.erase 1137794) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem range105_needs_terms : cellWith range105 (sizeAt direct105.up 2 6 8 direct105.c) 138 range105.skip = false := by decide +kernel

/-! Next to a midpoint only the right input passes, and only the right result. -/

theorem input_is_exact : ((List.range 5).map fun d => besideOk 12 14 span100.g (-10802458) (0x21bb4ebd#32 + BitVec.ofNat 32 d)) =
    [false, false, true, false, false] := by decide +kernel

/-- Without an input next to the midpoint only the two neighbours pass. -/
theorem gap_is_exact : ((List.range 5).map fun d => gapOk span6.g (-10988078) (0x03050388#32 + BitVec.ofNat 32 d)) =
    [false, false, true, true, false] := by decide +kernel

theorem result_is_exact : ((List.range 5).map fun d => backIs 12 14 (val 0x03d2f29f#32).toNat (1118133037 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

theorem point_is_exact : ((List.range 5).map fun d => pointIs (sizeOne true direct105.c) 22 (9526402) (1074422853 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

/-- The check of one entry with the result `y`. -/
noncomputable def entryOk (x : W) (y : Nat) : Bool :=
  cond (Nat.blt x.toNat 0x3e800000) (backIs 12 14 (val x).toNat y) (hardOk (sizeOne (Nat.ble 0x3f317218 x.toNat) (sizeOf x)) x y)

theorem table_is_exact : (hardWords.all fun x => let y := (as_if_invsoftplusf_cr x).toNat % 2^31
    entryOk x y && !entryOk x (y+1) && !entryOk x (y-1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_invsoftplusf_cr x) = true := by decide +kernel

/-! The ranges. -/

/-- With half the separation, or with one below the error bound, a span does not fit. -/
theorem separation_is_checked : (directs.all fun d => !Direct.fits { d with r := { d.r with rel := d.r.rel/2 } }) = true ∧
    (walks.all fun w => !walkFits { w with r := { w.r with rel := w.r.rel-4096 } }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (range105.sound && !Span.sound { range105 with c0 := range105.c0+1, count := range105.count-1 } &&
    !Span.sound { range105 with count := range105.count-1 }) = true := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : ((List.range directs.length).all fun i =>
    !(coverOk (((directs.eraseIdx i).filter fun d => !d.up).map (·.r)) false 0x3e800000 (0x3f000000 + (closeLow - 2^23)) &&
      coverOk (((directs.eraseIdx i).filter fun d => d.up).map (·.r)) false (0x3f000000 + (closeHigh - 2^23)) 0x41900000)) = true := by decide +kernel

theorem every_walk_is_needed : ((List.range walks.length).all fun i => let u := (walks.map (·.u)).getD i 0
    !coverOk (((walks.eraseIdx i).filter fun w => w.u == u).map (·.r)) true (edges.getD ((u + 150).toNat+1) 0)
      (edges.getD (u + 150).toNat 0)) = true := by decide +kernel

/-- Each edge between two binades is the first code of its kind. -/
theorem edges_are_exact : ((List.range 125).all fun i => !edgeAt 8 10 (2^30) (edges.getD i 0 - 1) (floorOf i) false &&
    !edgeAt 8 10 (2^30) (edges.getD i 0) (floorOf i) true) = true := by decide +kernel

end AsIf.Invsoftplus
