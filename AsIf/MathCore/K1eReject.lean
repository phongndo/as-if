import AsIf.MathCore.BesselKReject
import AsIf.MathCore.K1eRuns

/-!
The checks behind `k1ef` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. `BesselKReject.lean` has the cases that all four functions share.
-/

namespace AsIf.K1e
open MathCore EFT.Lane Alg Packed Sweep Poly BesselK
open Erf (Piece Band chain inside)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The sweeps -/

theorem one_needs_all : onlyPiece (fun u => slice true 10 1 42 [u]) (listed (cellPieces 42)) = true := by decide +kernel
theorem near_needs_all : onlyPiece (fun u => slice true (kapRise true 400) 1 400 [u]) (listed (cellPieces 400)) = true := by decide +kernel
theorem far_needs_all : onlyPiece (fun u => slice true 29 1 600 [u]) (listed (cellPieces 600)) = true := by decide +kernel
/-- The function has another order and is not `K_1 x` itself. -/
theorem needs_function : slice true 29 0 500 [listed (cellPieces 500)] = false ∧ slice false 29 1 500 [listed (cellPieces 500)] = false := by
  decide +kernel
/-- A cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (cellHi true 400) (cellPieces 400) (cellLo true 400) = true ∧
    chain (cellHi true 400) ((cellPieces 400).drop 1) (cellLo true 400) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected : onlyCell true 1 120 (pick hardWords true 120 (cellPieces 120)) recipOneF = true ∧
    onlyCell true 1 190 (pick hardWords true 190 (cellPieces 190)) riseOneF = true ∧
    onlyCell true 1 400 (pick hardWords true 400 (cellPieces 400)) riseOutF = true ∧
    onlyCell true 1 600 (pick hardWords true 600 (cellPieces 600)) (wideF 1) = true := by decide +kernel
/-- The code for `1/x + 1` fails above `2^-12`, and the code from 2 on for order 0 has other polynomials. -/
theorem needs_branch : onlyCell true 1 300 (pick hardWords true 300 (cellPieces 300)) riseOutF = true ∧
    onlyCell true 1 300 (pick hardWords true 300 (cellPieces 300)) recipOneF = false ∧
    onlyCell true 1 600 (pick hardWords true 600 (cellPieces 600)) (wideF 0) = false := by decide +kernel
theorem tail_needs_scale : tailAccepts 1 803 (pick [] true 803 (cellPieces 803)) 1 = true ∧
    tailAccepts 1 803 (pick [] true 803 (cellPieces 803)) 0 = false ∧ tailAccepts 1 803 (pick [] true 803 (cellPieces 803)) 2 = false := by
  decide +kernel

/-- Each table entry is the only word for its input. -/
theorem table_neighbours : ((ASIF_HARD_K1E.zip places).all fun c => onlyEntry true 1 c.2 (at1 c.1 0#32) (at1 c.1 1#32)) = true := by
  decide +kernel

end AsIf.K1e
