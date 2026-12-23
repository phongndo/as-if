import AsIf.MathCore.BesselKReject
import AsIf.MathCore.K0Runs

/-!
The checks behind `k0f` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. `BesselKReject.lean` has the cases that all four functions share.
-/

namespace AsIf.K0
open MathCore EFT.Lane Alg Packed Sweep Poly BesselK
open Erf (Piece Band chain inside)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The sweeps -/

theorem near_needs_all : onlyPiece (fun u => slice false (kapNear false 400) 0 400 [u]) (listed (cellPieces 400)) = true := by decide +kernel
theorem far_needs_all : onlyPiece (fun u => slice false (kapFar false 450) 0 450 [u]) (listed (cellPieces 450)) = true := by decide +kernel
/-- The function has another order and no factor `e^x`. -/
theorem needs_function : slice false (kapNear false 400) 1 400 [listed (cellPieces 400)] = false ∧
    slice true (kapNear false 400) 0 400 [listed (cellPieces 400)] = false := by decide +kernel
/-- A cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (cellHi false 450) (cellPieces 450) (cellLo false 450) = true ∧
    chain (cellHi false 450) ((cellPieces 450).drop 1) (cellLo false 450) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected : onlyCell false 0 100 (pick hardWords false 100 (cellPieces 100)) deepF = true ∧
    onlyCell false 0 400 (pick hardWords false 400 (cellPieces 400)) nearF = true ∧
    onlyCell false 0 450 (pick hardWords false 450 (cellPieces 450)) (farF 0) = true := by decide +kernel
/-- The code below `2^-26` leaves out the terms with `x²`, and the code from 2 on for order 1 has other polynomials. -/
theorem needs_branch : onlyCell false 0 380 (pick hardWords false 380 (cellPieces 380)) nearF = true ∧
    onlyCell false 0 380 (pick hardWords false 380 (cellPieces 380)) deepF = false ∧
    onlyCell false 0 450 (pick hardWords false 450 (cellPieces 450)) (farF 1) = false := by decide +kernel

/-- Each table entry is the only word for its input. -/
theorem table_neighbours : (((ASIF_HARD_K0.drop 16).zip places).all fun c => onlyEntry false 0 c.2 (at1 c.1 0#32) (at1 c.1 1#32)) = true := by
  decide +kernel

end AsIf.K0
