import AsIf.MathCore.CloglogCover

/-! The checks behind `cloglogf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Grid Sigmoid1
open Logit (Job backAt floorOf)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a span, with other exceptions. -/
noncomputable def cellWith (r : Span) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem span306_accepts : cellWith span306 (backAt job.inv span306.g walk306.u span306.n 6 6) 18 span306.skip = true := by decide +kernel
theorem span306_needs_exception : cellWith span306 (backAt job.inv span306.g walk306.u span306.n 6 6) 18 (span306.skip.erase 1151693) = false := by decide +kernel
theorem span306_needs_right_exception : cellWith span306 (backAt job.inv span306.g walk306.u span306.n 6 6) 18 (1151694 :: span306.skip.erase 1151693) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem span306_needs_terms : cellWith span306 (backAt job.inv span306.g walk306.u 2 6 6) 18 span306.skip = false := by decide +kernel

theorem range1_accepts : cellWith range1 (sizeAt direct1.up range1.n 7 direct1.c direct1.c') 3 range1.skip = true := by decide +kernel
theorem range1_needs_exception : cellWith range1 (sizeAt direct1.up range1.n 7 direct1.c direct1.c') 3 (range1.skip.erase 192649) = false := by decide +kernel
theorem range1_needs_right_exception : cellWith range1 (sizeAt direct1.up range1.n 7 direct1.c direct1.c') 3 (192650 :: range1.skip.erase 192649) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem range1_needs_terms : cellWith range1 (sizeAt direct1.up 2 7 direct1.c direct1.c') 3 range1.skip = false := by decide +kernel

/-! Next to a midpoint only the right input passes, and only the right result. -/

theorem input_is_exact : ((List.range 5).map fun d => job.besideOk span306.g (-9015532) (0x3c5d09ca#32 + BitVec.ofNat 32 d)) =
    [false, false, true, false, false] := by decide +kernel

/-- Without an input next to the midpoint only the two neighbours pass. -/
theorem gap_is_exact : ((List.range 5).map fun d => job.gapOk span0.g (-13355271) (0x00000002#32 + BitVec.ofNat 32 d)) =
    [false, false, true, true, false] := by decide +kernel

theorem result_is_exact : ((List.range 5).map fun d => job.backIs (val 0x03d2f29f#32).toNat (1118133037 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

theorem point_is_exact : ((List.range 5).map fun d => pointIs (sizeOne direct1.up direct1.c direct1.c') 25 (9084573) (1066635648 - 2 + d)) =
    [false, false, true, false, false] := by decide +kernel

/-! The table: no entry may be off by one. -/

/-- The check of one entry with the result `y`. -/
noncomputable def entryOk (x : W) (y : Nat) : Bool :=
  cond (Nat.blt x.toNat 0x3e800000) (job.backIs (val x).toNat y)
    (hardOk (sizeOne (Nat.ble (zeroAt - 2^23 + 0x3f000000) x.toNat) (cond (Nat.ble 0x3f000000 x.toNat) 2 1) (sizeFor x)) x y)

theorem table_is_exact : (hardWords.all fun x => let y := (as_if_cloglogf_cr x).toNat % 2^31
    entryOk x y && !entryOk x (y+1) && !entryOk x (y-1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_cloglogf_cr x) = true := by decide +kernel

/-! The ranges. -/

/-- The smallest separation that the error bound of a range allows. -/
def least (d : Direct) : Nat :=
  let v := low d.up d.r.g d.r.lo d.r.hi
  ((cond (decide (13*2^d.r.g ≤ 32*d.r.lo)) 71 110*2^32*10^10*2^d.r.g + (v - 1))/v).toNat

/-- A separation below the error bound does not fit. -/
theorem separation_is_checked : (directs.all fun d => Direct.fits { d with r := { d.r with rel := least d } } &&
    !Direct.fits { d with r := { d.r with rel := least d - 1 } }) = true ∧
    (walks.all fun w => !job.fits { w.1 with r := { w.1.r with rel := w.1.r.rel-4096 } }) = true := by decide +kernel

/-- Neither the first nor the last cell may be missing. -/
theorem span_needs_every_cell : (range7.sound && !Span.sound { range7 with c0 := range7.c0+1, count := range7.count-1 } &&
    !Span.sound { range7 with count := range7.count-1 }) = true := by decide +kernel

theorem every_walk_is_needed : ((List.range 124).all fun i =>
    let spans := (walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)
    (List.range spans.length).all fun k => !coverOk (spans.eraseIdx k) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by decide +kernel

/-- Each edge between two binades is the first code of its kind. -/
theorem edges_are_exact : ((List.range 125).all fun i => !job.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) false &&
    !job.edgeAt (2^30) (edges.getD i 0) (floorOf i) true) = true := by decide +kernel

/-- No block of single inputs may be missing. -/
theorem every_block_is_needed : ((List.range closes.length).all fun i =>
    !coverOk (spansOf directs (closes.eraseIdx i)) false 0x3e800000 0x3f800000) = true := by decide +kernel

/-- The zero is right: a range on the wrong side of it does not fit. -/
theorem side_is_checked : (closes.all fun b => !Close.fits { b with up := !b.up }) = true ∧
    Close.fits ⟨zeroAt-1, zeroAt+1, true, 2, 1⟩ = false ∧ Close.fits ⟨zeroAt-1, zeroAt+1, false, 2, 1⟩ = false := by decide +kernel

end AsIf.Cloglog
