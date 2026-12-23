import AsIf.MathCore.BesselKReject
import AsIf.MathCore.K0eRuns

/-!
The checks behind `k0ef` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. `BesselKReject.lean` has the cases that all four functions share.
-/

namespace AsIf.K0e
open MathCore EFT.Lane Alg Packed Sweep Poly BesselK
open Erf (Piece Band chain inside)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The sweeps -/

theorem near_needs_all : onlyPiece (fun u => slice true (kapNear true 400) 0 400 [u]) (listed (cellPieces 400)) = true := by decide +kernel
theorem far_needs_all : onlyPiece (fun u => slice true 29 0 600 [u]) (listed (cellPieces 600)) = true := by decide +kernel
/-- `K_0 (x/2^k)` for `k = 3`. Another `k` moves the values by `log 2`. -/
theorem tiny_needs_all : onlyPiece (fun u => tinySlice 18 3 0 [u]) (listed (scaledPieces 16)) = true ∧
    tinySlice 18 4 0 [listed (scaledPieces 16)] = false := by decide +kernel
/-- The function has another order and is not `K_0 x` itself. -/
theorem needs_function : slice true 29 1 440 [listed (cellPieces 440)] = false ∧ slice false 29 0 440 [listed (cellPieces 440)] = false := by
  decide +kernel
/-- A cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (cellHi true 400) (cellPieces 400) (cellLo true 400) = true ∧
    chain (cellHi true 400) ((cellPieces 400).drop 1) (cellLo true 400) = false ∧
    chain (cellHi false 0) ((scaledPieces 16).drop 1) (cellLo false 0) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected : onlyCell true 0 41 (pick hardWords true 41 (cellPieces 41)) tinyOutF = true ∧
    onlyCell true 0 400 (pick hardWords true 400 (cellPieces 400)) nearF = true ∧
    onlyCell true 0 600 (pick hardWords true 600 (cellPieces 600)) (wideF 0) = true := by decide +kernel
/-- The branch below `2^-47` leaves out the factor `1+x`, and the one below `2^-26` the series. They fail above. -/
theorem needs_branch : onlyCell true 0 230 (pick hardWords true 230 (cellPieces 230)) nearF = true ∧
    onlyCell true 0 230 (pick hardWords true 230 (cellPieces 230)) deepF = false := by decide +kernel
theorem tail_needs_scale : tailAccepts 0 803 (pick [] true 803 (cellPieces 803)) 1 = true ∧
    tailAccepts 0 803 (pick [] true 803 (cellPieces 803)) 0 = false ∧ tailAccepts 0 803 (pick [] true 803 (cellPieces 803)) 2 = false := by
  decide +kernel

/-- Each table entry is the only word for its input. -/
theorem table_neighbours : (((ASIF_HARD_K0E.drop 16).zip places).all fun c => onlyEntry true 0 c.2 (at1 c.1 0#32) (at1 c.1 1#32)) = true := by
  decide +kernel

end AsIf.K0e
