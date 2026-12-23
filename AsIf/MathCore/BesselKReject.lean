import AsIf.MathCore.BesselKFacts
import AsIf.MathCore.BesselKSeries
import AsIf.MathCore.BesselKSeries1
import AsIf.MathCore.BesselKRecip

/-!
The checks that the proofs of `k0f`, `k1f`, `k0ef` and `k1ef` share reject wrong facts. Each case is one of the real computations
with one thing changed, next to the unchanged one. `K0eReject.lean` and its siblings use the definitions for the sweeps.
-/

namespace AsIf.BesselK
open MathCore EFT.Lane Alg Packed Sweep Poly
open Erf (Piece Band chain inside zoom)
open Arc (evalI)
open BesselI (tableOk reachOk seriesOk der halfExpo)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The chain of cells -/

/-- Four cells from the mark `m` down, after a change of the third center. -/
noncomputable def chainAccepts (low v : Bool) (U i : Nat) (l : List (Int × Int)) (m : Mark) (c d : Int) (E : Nat) : Bool :=
  forceInt ((l.getD 2 (0, 0)).1+c) fun c => forceInt ((l.getD 2 (0, 0)).2+d) fun d =>
  cells low v U i ((l.take 4).set 2 (c, d)) m.P m.Q (m.E+E) fun _ _ _ => true
theorem chain_needs_centers : chainAccepts false true 160 815 vFar (far 0) 0 0 0 = true ∧
    chainAccepts false true 160 815 vFar (far 0) (2^80) 0 0 = false := by
  decide +kernel
theorem chain_needs_start : chainAccepts false true 160 815 vFar (far 0) 0 0 (2^80) = false ∧
    chainAccepts false true 160 815 vFar ⟨top0+2^80, top1, 2^38⟩ 0 0 0 = false ∧
    chainAccepts false true 160 815 vFar ⟨top0, top1+2^80, 2^38⟩ 0 0 0 = false := by decide +kernel
/-- The equation of `K_n x` is not that of `e^x*K_n x`. -/
theorem chain_needs_equation : chainAccepts false false 288 519 kTop (top 0) 0 0 0 = true ∧
    chainAccepts false true 288 519 kTop (top 0) 0 0 0 = false ∧
    chainAccepts false false 288 519 kTop (top 0) (2^80) 0 0 = false := by decide +kernel
theorem chain_needs_centers_below : chainAccepts true true 160 407 vLow (low 0) 0 0 0 = true ∧
    chainAccepts true true 160 407 vLow (low 0) (2^92) 0 0 = false ∧ chainAccepts true true 160 407 vLow (low 0) 0 0 (2^92) = false := by
  decide +kernel

/-! ### Large arguments -/

/-- The orders have different equations, and one coefficient cannot change. -/
theorem star_needs_order : starOk 1 16 1 (starRho 0) (star 0 0) = false ∧ starOk 0 16 3 (starRho 0) (star 0 0) = false ∧
    starOk 0 16 1 (starRho 0) ((star 0 0).set 3 ((star 0 0).getD 3 0 + 2^20)) = false := by decide +kernel
/-- The tables of the C code belong to these polynomials, and the bound of the errors is not twice too large. -/
theorem far_needs_table : tableOk (farT 0 0) (2^100) (star 0 1) = false ∧ tableOk (farT 1 0) (2^100) (star 0 0) = false ∧
    tableOk ((farT 0 0).set 2 ((farT 0 0).getD 3 ⟨0, 0⟩)) (2^100) (star 0 0) = false ∧
    reachOk (farT 0 0) (farMax 0 0) (farErr 0 0/2) = false := by decide +kernel
theorem start_needs_order : startsWell 3 (move (-1) (star 0 0)) = false ∧ startsWell (-1) (move (-1) (star 1 0)) = false := by
  decide +kernel
/-- `K_0 101` is not below half of the least number. -/
noncomputable def zeroFrom (i : Nat) : Bool := cellLineI false 0 i fun L =>
  evalI L ((cellLo false i:Int)-(cellO false i:Int)) fun S => decide (S*2^150*(2^20+1) ≤ 2^20*2^lineU false 0 i)
theorem zero_needs_size : zeroFrom 518 = true ∧ zeroFrom 517 = false := by decide +kernel
/-- The two patterns of the C code give the word `patternOut`, and not a neighbour. -/
noncomputable def patternIs (n i m : Nat) (d : W) : Bool :=
  cellLineI true n i fun L => cellOk true n i L m (patternOut (cellWord true i m) + d)
theorem pattern_neighbours : patternIs 0 785 0x98825d 0#32 = true ∧ patternIs 0 785 0x98825d 1#32 = false ∧
    patternIs 0 785 0x98825d (-1#32) = false ∧ patternIs 0 793 0x9bffa4 0#32 = true ∧ patternIs 0 793 0x9bffa4 1#32 = false := by
  decide +kernel

/-! ### The series below 2 -/

/-- The constant `-γ` is determined by the value of the chain at 2. -/
theorem series_needs_euler : constOk eulerQ = true ∧ constOk (eulerQ+1/2^60) = false ∧ constOk (eulerQ-1/2^60) = false := by
  decide +kernel
theorem series_needs_coefficients : floorsOk (coef0 eulerQ) (low0.set 3 (low0.getD 3 0 + 2)) = false ∧
    floorsOk (coef1 eulerQ) low0 = false ∧ seriesOk R0 19 (17*2^101/100) (zoom 1 1 low1) = false ∧
    seriesOk R1 19 (3*2^101/100) (zoom 1 1 low0) = false := by decide +kernel
/-- Half of the bounds of the errors is not enough, and neither is a larger range. -/
theorem zone_needs_bounds : zoneOk (zones.getD 5 ⟨0, 0, 0, 0, 0, 0⟩) = true ∧
    zoneOk { zones.getD 5 ⟨0, 0, 0, 0, 0, 0⟩ with ks := 115 } = false ∧ zoneOk { zones.getD 5 ⟨0, 0, 0, 0, 0, 0⟩ with kp := 101 } = false ∧
    endOk 388 (zones.getD 5 ⟨0, 0, 0, 0, 0, 0⟩).k = true ∧ endOk 388 (2*(zones.getD 5 ⟨0, 0, 0, 0, 0, 0⟩).k) = false := by decide +kernel
theorem rise_needs_bounds : riseOk (rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩) = true ∧
    riseOk { rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩ with ks := (rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩).ks/2 } = false ∧
    riseOk { rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩ with kp := (rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩).kp/2 } = false ∧
    riseEnd (riseEnds.getD 5 0) (2*(rises.getD 5 ⟨0, 0, 0, 0, 0, 0, 0⟩).k) = false ∧ riseFirst 184 27 6 = false := by decide +kernel

/-! ### The sweeps -/

/-- The first piece of the cell with a listed input. -/
def listed (l : List Piece) : Piece := (l.find? fun u => !u.band.skip.isEmpty).getD ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩

/-- The check `p` of a piece fails after each change of the piece: without the listed inputs, with eight times the distance and with half
of it, and with the midpoints of the next binades. -/
noncomputable def onlyPiece (p : Piece → Bool) (u : Piece) : Bool := p u &&
  !p { u with band := { u.band with skip := [] } } && !p { u with band := { u.band with D := 8*u.band.D } } &&
  !p { u with band := { u.band with D := u.band.D/2 } } && !p { u with j := u.j+1 } && !p { u with j := u.j-1 }

/-- The first listed input that is not in the table. -/
def pick (hard : List W) (v : Bool) (i : Nat) (l : List Piece) : Nat :=
  ((l.flatMap fun u => u.band.skip.filter fun m => Nat.blt m (u.band.lo+u.band.n)).find? fun m => !hard.contains (cellWord v i m)).getD 0

/-- The code gives the only word that the check accepts. -/
noncomputable def onlyCell (v : Bool) (n i m : Nat) (run : W → (W → Bool) → Bool) : Bool :=
  cellLineI v n i fun L => forceNat m fun m => forceWord (cellWord v i m) fun a => run a fun y =>
  cellOk v n i L m y && !cellOk v n i L m (y+1#32) && !cellOk v n i L m (y-1#32)

/-- An entry of a table with the next words. -/
noncomputable def onlyEntry (v : Bool) (n i : Nat) (a y : W) : Bool :=
  entry v n i a y && !entry v n i a (y+1#32) && !entry v n i a (y-1#32)

/-- After a factor of 4 the result is half as large. -/
noncomputable def tailAccepts (n i m d : Nat) : Bool :=
  cellLineI true n i fun L => forceNat (lineU true n i) fun T => forceNat m fun m => forceWord (cellWord true i m) fun a =>
  farBaseF (DF.mk 0x3f800000#32 0x00000000#32) a fun b => evalI L ((m:Int)-(cellO true i:Int)) fun S => forceInt (S*97/2^58+1) fun R =>
  forceWord (-halfExpo (shifted a 1)) fun w => forceInt w.toInt fun e => Hyp.scaleF b.hi b.lo e fun y => inside (T+d) S R y.toNat

/-! ### `1/x` below `2^-27`, for `K_1` -/

theorem recip_needs_all : onlyPiece (fun u => cellLineI false 1 3 fun L =>
    sliceL L (recipU 3) (cellO false 3) (cellLo false 3) (cellHi false 3) 8 [u]) (listed (recipPieces 3)) = true := by decide +kernel
/-- The scale `t` and its neighbours. -/
noncomputable def recipAccepts (i m t d : Nat) : Bool :=
  cellLineI false 1 i fun L => forceNat (recipU i) fun T =>
  dfDivF (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (BitVec.ofNat 32 (0x3f000000+m)) 0x00000000#32) fun q =>
  evalI L ((m:Int)-(cellO false i:Int)) fun S => forceInt (S*13/2^53+1) fun R =>
  Hyp.scaleF q.hi q.lo ((128:Int)-t) fun y => inside (T+d) S R y.toNat
theorem recip_needs_scale : recipAccepts 0 8479920 40 40 = true ∧ recipAccepts 0 8479920 40 39 = false ∧
    recipAccepts 0 8479920 40 41 = false ∧ recipAccepts 0 8479921 40 40 = true := by decide +kernel

end AsIf.BesselK
