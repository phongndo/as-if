import AsIf.MathCore.BesselKReject
import AsIf.MathCore.K1Runs

/-!
The checks behind `k1f` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. `BesselKReject.lean` has the cases that all four functions share.
-/

namespace AsIf.K1
open MathCore EFT.Lane Alg Packed Sweep Poly BesselK
open Erf (Piece Band chain inside)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The sweeps -/

theorem near_needs_all : onlyPiece (fun u => slice false (kapRise false 400) 1 400 [u]) (listed (cellPieces 400)) = true := by decide +kernel
theorem far_needs_all : onlyPiece (fun u => slice false (kapFar false 450) 1 450 [u]) (listed (cellPieces 450)) = true := by decide +kernel
/-- The function has another order and no factor `e^x`. -/
theorem needs_function : slice false (kapRise false 400) 0 400 [listed (cellPieces 400)] = false ∧
    slice true (kapRise false 400) 1 400 [listed (cellPieces 400)] = false := by decide +kernel
/-- A cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (cellHi false 450) (cellPieces 450) (cellLo false 450) = true ∧
    chain (cellHi false 450) ((cellPieces 450).drop 1) (cellLo false 450) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected : onlyCell false 1 200 (pick hardWords false 200 (cellPieces 200)) riseF = true ∧
    onlyCell false 1 400 (pick hardWords false 400 (cellPieces 400)) riseF = true ∧
    onlyCell false 1 450 (pick hardWords false 450 (cellPieces 450)) (farF 1) = true := by decide +kernel
/-- The code from 2 on for order 0 has other polynomials, and the code for `e^x*K_1 x` has the factor. -/
theorem needs_branch : onlyCell false 1 450 (pick hardWords false 450 (cellPieces 450)) (farF 0) = false ∧
    onlyCell false 1 400 (pick hardWords false 400 (cellPieces 400)) riseOutF = false := by decide +kernel

/-- Each table entry is the only word for its input. -/
theorem table_neighbours : ((ASIF_HARD_K1.zip places).all fun c => onlyEntry false 1 c.2 (at1 c.1 0#32) (at1 c.1 1#32)) = true := by
  decide +kernel

end AsIf.K1
