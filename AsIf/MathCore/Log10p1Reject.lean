import AsIf.MathCore.Log10p1Table
import AsIf.MathCore.Log10p1Walks2
import AsIf.MathCore.Log10p1Runs

/-! The checks behind `log10p1f` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. -/

namespace AsIf.Log10p1
open MathCore Cross Log2p1
open Log1p (fineA shiftS)
open Erf (Piece)

set_option maxRecDepth 100000
set_option Elab.async false

/-! A walk needs each entry, and the right one. -/

theorem walk_accepts : clearAt grain fineA shiftS { downm3 with blocks := 2 } = true := by decide +kernel
theorem walk_needs_entry : clearAt grain fineA shiftS { downm3 with blocks := 2, hits := downm3.hits.drop 1 } = false := by decide +kernel
theorem walk_needs_right_entry : clearAt grain fineA shiftS { downm3 with
    blocks := 2, hits := (downm3.hits.take 1).map (fun h => (h.1, h.2.1 + 1, h.2.2)) ++ downm3.hits.drop 1 } = false := by decide +kernel

/-! A sweep needs each exception, and the right one. -/

/-- The pieces with the exception `m` replaced by `l`. -/
def without (m : Nat) (l : List Nat) (ps : List Piece) : List Piece :=
  ps.map fun u => { u with band := { u.band with skip := l ++ u.band.skip.erase m } }

theorem sweep_accepts : clearWith (without 0 [] (pieces 4 false)) 4 false = true := by decide +kernel
theorem sweep_needs_exception : clearWith (without 8554901 [] (pieces 4 false)) 4 false = false := by decide +kernel
theorem sweep_needs_right_exception : clearWith (without 8554901 [8554902] (pieces 4 false)) 4 false = false := by decide +kernel

/-- The pieces belong to one sign. -/
theorem sweep_needs_sign : clearWith (pieces 4 false) 4 true = false := by decide +kernel

/-! Only the right result passes, on both sides of 1/8. -/

/-- The results next to `y`. -/
def nearby (y : W) : List W := [y - 2#32, y - 1#32, y, y + 1#32, y + 2#32]

theorem result_is_exact : ([0x26345678#32, 0x3d123456#32, 0xbd123456#32, 0x3e000000#32, 0x3f800000#32, 0xbf000000#32, 0x7f000000#32].all
    fun x => (nearby (as_if_log10p1f_cr x)).map (checkOk x) == [false, false, true, false, false]) = true := by decide +kernel

/-- The sign belongs to the result. -/
theorem result_has_sign : ([0x3d123456#32, 0xbd123456#32, 0x3f800000#32, 0xbf000000#32].all fun x =>
    !checkOk x (as_if_log10p1f_cr x ^^^ 0x80000000#32)) = true := by decide +kernel

/-- The bases do not mix: the results of `log1pf` and `log2p1f` fail. -/
theorem result_has_base : ([0x3d123456#32, 0xbd123456#32, 0x3f800000#32, 0xbf000000#32].all fun x =>
    !checkOk x (as_if_log1pf_cr x) && !checkOk x (as_if_log2p1f_cr x)) = true := by decide +kernel

/-! The table: no entry may be off by one. -/

theorem table_is_exact : (hardWords.all fun x => let y := as_if_log10p1f_cr x
    checkOk x y && !checkOk x (y + 1#32) && !checkOk x (y - 1#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong on some entry of the table. -/
theorem table_is_needed : (hardWords.any fun x => outcome x != as_if_log10p1f_cr x) = true := by decide +kernel

end AsIf.Log10p1
