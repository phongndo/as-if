import AsIf.MathCore.Log2p1Main
import AsIf.MathCore.Log2p1Pieces
import AsIf.MathCore.Log2p1Walks
import AsIf.MathCore.Log2p1Analysis

/-! The checks behind `log2p1f` reject wrong facts. Each case is one of the real checks with one thing changed, next to
the unchanged one. -/

namespace AsIf.Log2p1
open MathCore Cross Program Model LogTools
open Erf (Piece)

set_option maxRecDepth 100000
set_option Elab.async false

/-! A walk needs each entry, and the right one. -/

theorem walk_accepts : clearAt grain fineA shiftS { upm3 with blocks := 2 } = true := by decide +kernel
theorem walk_needs_entry : clearAt grain fineA shiftS { upm3 with blocks := 2, hits := upm3.hits.drop 1 } = false := by
  decide +kernel
theorem walk_needs_right_entry : clearAt grain fineA shiftS { upm3 with
    blocks := 2, hits := (upm3.hits.take 1).map (fun h => (h.1, h.2.1 + 1, h.2.2)) ++ upm3.hits.drop 1 } = false := by
  decide +kernel

/-! A sweep near 0 needs each exception, and the right one. -/

/-- The pieces with the exception `m` replaced by `l`. -/
def without (m : Nat) (l : List Nat) (ps : List Piece) : List Piece :=
  ps.map fun u => { u with band := { u.band with skip := l ++ u.band.skip.erase m } }

theorem sweep_accepts : clearWith (without 0 [] (pieces 4 false)) 4 false = true := by decide +kernel
theorem sweep_needs_exception : clearWith (without 8569527 [] (pieces 4 false)) 4 false = false := by decide +kernel
theorem sweep_needs_right_exception : clearWith (without 8569527 [8569528] (pieces 4 false)) 4 false = false := by
  decide +kernel

/-- The pieces belong to one sign. -/
theorem sweep_needs_sign : clearWith (pieces 4 false) 4 true = false := by decide +kernel

/-! The error of the polynomial near 0: half the gap of the stage `A2` fails. -/

theorem stage_needs_gap : analyze (2^88) stageA2 rangeA2 (a2Ok (2^88) (2^114) (2^156) (2^136)) = false := by
  decide +kernel

/-! Only the right result passes. -/

/-- The check of `entryOk` for any result `y`. -/
noncomputable def resultOk (x y : W) : Bool :=
  cond (inMainB x) (sideOk (mainTarget x) y)
    (smallSide (smallParts x).1 (smallParts x).2.1 (smallParts x).2.2 y)

/-- The results next to `y`. -/
def nearby (y : W) : List W := [y - 2#32, y - 1#32, y, y + 1#32, y + 2#32]

theorem result_is_exact : ([0x3f000000#32, 0x40490fdb#32, 0xbf000000#32, 0x7f000000#32, 0x3d123456#32,
    0xbd123456#32].all fun x => (nearby (as_if_log2p1f_cr x)).map (resultOk x) == [false, false, true, false, false]) =
      true := by decide +kernel

/-- The sign belongs to the result. -/
theorem result_has_sign : ([0x3d123456#32, 0xbd123456#32, 0x3f000000#32, 0xbf000000#32].all fun x =>
    !resultOk x (as_if_log2p1f_cr x ^^^ 0x80000000#32)) = true := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => let y := as_if_log2p1f_cr x
    resultOk x y && !resultOk x (y + 1#32) && !resultOk x (y - 1#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_log2p1f_cr x) = true := by decide +kernel

end AsIf.Log2p1
