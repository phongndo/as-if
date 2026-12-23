import AsIf.MathCore.Log1pDivTable

/-! The checks behind `log1p_div_xf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- One cell of a run, with another maker and other exceptions. -/
noncomputable def cellWith (d : Run) (mk : Make) (i : Nat) (skip : List Nat) : Bool := Span.part { d.r with skip := skip } mk i 1

/-! A sweep needs each exception, and the right one. -/

theorem run31_accepts : cellWith run31 run31.make 0 run31.r.skip = true := by decide +kernel
theorem run31_needs_exception : cellWith run31 run31.make 0 (run31.r.skip.erase 101921) = false := by decide +kernel
theorem run31_needs_right_exception : cellWith run31 run31.make 0 (101922 :: run31.r.skip.erase 101921) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem run31_needs_terms : cellWith run31 (makeAt run31.E run31.neg run31.c 2 run31.l) 0 run31.r.skip = false := by decide +kernel

/-- The run belongs to its sign. -/
theorem run31_needs_sign : cellWith run31 (makeAt run31.E false run31.c run31.r.n 14) 0 run31.r.skip = false := by decide +kernel

theorem run245_accepts : cellWith run245 run245.make 30 run245.r.skip = true := by decide +kernel
theorem run245_needs_exception : cellWith run245 run245.make 30 (run245.r.skip.erase 2013257) = false := by decide +kernel
theorem run245_needs_right_exception : cellWith run245 run245.make 30 (2013258 :: run245.r.skip.erase 2013257) = false := by decide +kernel

/-- With 2 coefficients the error bound is too large. -/
theorem run245_needs_terms : cellWith run245 (makeAt run245.E run245.neg run245.c 2 run245.l) 30 run245.r.skip = false := by decide +kernel

/-- The run belongs to its binade: this cell has an exception in the next one. -/
theorem run245_accepts_too : cellWith run245 run245.make 0 run245.r.skip = true := by decide +kernel
theorem run245_needs_binade : cellWith run245 (makeAt (run245.E+1) run245.neg run245.c run245.r.n run245.l) 0 run245.r.skip = false := by
  decide +kernel

/-! The runs cover every input, with a separation above the error of the arithmetic. -/

theorem rows_need_binade : rowsOk false 255 102 (above.drop 1) = false := by decide +kernel
theorem rows_need_run : rowsOk false 255 102 (above.map (·.drop 1)) = false := by decide +kernel
theorem rows_need_sign : rowsOk true 127 102 above = false := by decide +kernel
theorem runs_need_separation : (above.all fun l => l.all fun d => !Run.fits { d with r := { d.r with rel := d.r.rel*9/10 } }) = true := by
  decide +kernel

/-! Only the right result passes. -/

/-- The results next to `y`. -/
def nearby (y : W) : List W := [y - 2#32, y - 1#32, y, y + 1#32, y + 2#32]

theorem result_is_exact : ([0x37123456#32, 0xb7123456#32, 0x3d123456#32, 0xbe123456#32, 0x3f800000#32, 0xbf7fffff#32, 0x50123456#32,
    0x7f7fffff#32].all fun x =>
    (nearby (as_if_log1p_div_xf_cr x)).map (fun y => rightAt x y.toNat) == [false, false, true, false, false]) = true := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => let y := (as_if_log1p_div_xf_cr x).toNat
    rightAt x y && !rightAt x (y+1) && !rightAt x (y-1)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_log1p_div_xf_cr x) = true := by decide +kernel

end AsIf.Log1pDiv
