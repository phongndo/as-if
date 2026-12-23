import AsIf.MathCore.I0eAll

/-!
The checks behind `i0ef` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one. `I1eReject.lean` uses the same definitions.
-/

namespace AsIf.I0e
open MathCore EFT.Lane Alg Packed Sweep Poly BesselI
open Erf (Piece Band chain inside totalN)
open Cell (forceInts)
open Arc (evalI)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The functions -/

/-- `nearResOk` after a change of the coefficients. -/
noncomputable def seriesAccepts (f : List Int → List Int) : Bool :=
  serI 106 0 (2^130) fun l => forceInts (f (2^130::l)) fun p => forceInts (der p) fun q => forceInts (der q) fun r =>
  forceInts (nearRes p q r) fun s => match s with
    | [] => false
    | c::t => decide (c = 0) && totalN t 0 fun R => Nat.ble R (2^20)
theorem series_needs_terms : seriesAccepts id = true ∧ seriesAccepts (fun p => p.set 5 (p.getD 5 0 + 2^40)) = false := by
  decide +kernel

/-- `widesOk` for the centers `cs`, from other values at 8. -/
noncomputable def widesAccept (cs : List Int) (d e : Int) : Bool :=
  serI 106 0 (2^130) fun l => forceInts (2^130::l) fun p => forceInts (add (scale 8 p) (der p)) fun q =>
  evalI p 1 fun u => evalI q 1 fun v => wides 0 cs (u/2^10+d) (v/2^13+e) (2^10)
/-- The start and the centers are needed to `2^-93`. -/
theorem cells_need_centers : widesAccept (wideCenters.take 3) 0 0 = true ∧ widesAccept (wideCenters.take 3) (2^27) 0 = false ∧
    widesAccept (wideCenters.take 3) 0 (2^27) = false ∧
    widesAccept ((wideCenters.take 3).set 1 (wideCenters.getD 1 0 + 2^27)) 0 0 = false := by decide +kernel

/-! ### The sweeps -/

/-- The test of one piece in cells of `2^15` inputs with six coefficients. -/
noncomputable def smallAccepts (n k : Nat) (u : Piece) : Bool := cellLanes 176 6 15 98 (smallSlice n k [u])
noncomputable def wideAccepts (n i : Nat) (u : Piece) : Bool := cellLanes 176 6 15 98 (wideSlice n i [u])

/-- The first piece of the binade `[2, 4)` and the one of the cell 383. -/
def smallFirst : Piece := (smallPieces 128).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩
def widePiece : Piece := (widePieces 383).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩

theorem first_accepted : smallAccepts 0 128 smallFirst = true ∧ wideAccepts 0 383 widePiece = true := by decide +kernel
/-- Four coefficients are not enough for such a cell. -/
theorem needs_coefficients : cellLanes 176 4 15 98 (smallSlice 0 128 [smallFirst]) = false ∧
    cellLanes 176 4 15 98 (wideSlice 0 383 [widePiece]) = false := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : smallAccepts 0 128 { smallFirst with band := { smallFirst.band with skip := [] } } = false ∧
    wideAccepts 0 383 { widePiece with band := { widePiece.band with skip := [] } } = false := by decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : smallAccepts 0 128 { smallFirst with band := { smallFirst.band with D := 8*smallFirst.band.D } } = false ∧
    smallAccepts 0 128 { smallFirst with band := { smallFirst.band with D := smallFirst.band.D/2 } } = false ∧
    wideAccepts 0 383 { widePiece with band := { widePiece.band with D := 8*widePiece.band.D } } = false ∧
    wideAccepts 0 383 { widePiece with band := { widePiece.band with D := widePiece.band.D/2 } } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : smallAccepts 0 128 { smallFirst with j := smallFirst.j+1 } = false ∧
    smallAccepts 0 128 { smallFirst with j := smallFirst.j-1 } = false ∧
    wideAccepts 0 383 { widePiece with j := widePiece.j+1 } = false ∧
    wideAccepts 0 383 { widePiece with j := widePiece.j-1 } = false := by decide +kernel
/-- The function has another order. -/
theorem needs_order : smallAccepts 1 128 smallFirst = false ∧
    wideAccepts 1 40 ((widePieces 40).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩) = false := by decide +kernel
/-- A binade or a cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (binHi 128) ((smallPieces 128).drop 1) (binLo 128) = false ∧
    chain (16*2^20) ((widePieces 383).drop 1) (15*2^20) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
noncomputable def onlySmall (n g m : Nat) (run : W → (W → Bool) → Bool) : Bool :=
  smallLineI n g fun L => forceWord (wordOf g m) fun a => run a fun y =>
  smallOk n L g m y && !smallOk n L g m (y+1#32) && !smallOk n L g m (y-1#32)
noncomputable def onlyWide (n i m : Nat) (run : W → (W → Bool) → Bool) : Bool :=
  wideLineI n i fun L => forceWord (wideWord i m) fun a => run a fun y =>
  wideOk n i L m y && !wideOk n i L m (y+1#32) && !wideOk n i L m (y-1#32)
theorem neighbours_rejected : onlySmall 0 22 8407566 (nearF 0) = true ∧ onlyWide 0 383 15993296 (wideF 0) = true ∧
    onlyWide 0 349 0xd36d77 (fun a k => k (closest a)) = true := by decide +kernel

/-- After a factor of 4 the result is half as large. -/
noncomputable def tailAccepts (n i m j d : Nat) : Bool :=
  wideLineI n i fun L => forceNat (wideU n i) fun T => forceWord (wideWord i m) fun a =>
  farBaseF (DF.mk 0x3f800000#32 0x00000000#32) a fun b => evalI L ((m:Int)-(wideO i:Int)) fun S => forceInt (S*97/2^58+1) fun R =>
  forceWord ((-halfExpo (shifted a j)) - 1#32) fun w => forceInt w.toInt fun e => Hyp.scaleF b.hi b.lo e fun y => inside (T+d) S R y.toNat
theorem tail_needs_scale : tailAccepts 0 383 15993296 1 1 = true ∧ tailAccepts 0 383 15993296 1 0 = false ∧
    tailAccepts 0 383 15993296 1 2 = false := by decide +kernel

/-- The arithmetic alone is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_I0E.all fun l => forceWord (at1 l 0#32) fun a =>
    cond (BitVec.ult a 0x40800000#32) (nearF 0 a fun y => !scaledEntry 0 a y) (wideF 0 a fun y => !scaledEntry 0 a y)) = true := by
  decide +kernel

/-- The product with the polynomial for `x ≥ 16` (`s = 1`) or for `8 ≤ x < 16` (`s = 3`). -/
noncomputable def branchF (n s : Nat) (a : W) (k : W → Bool) : Bool :=
  farArgF s a fun u => polyF (farT n s) u fun P => farBaseF P a fun b =>
  forceWord ((-halfExpo a) - 1#32) fun w => forceInt w.toInt fun e => Hyp.scaleF b.hi b.lo e k
theorem needs_branch : onlyWide 0 0 8388609 (branchF 0 3) = true ∧ onlyWide 0 0 8388609 (branchF 0 1) = false := by decide +kernel

end AsIf.I0e
