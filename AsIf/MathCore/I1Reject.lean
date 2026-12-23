import AsIf.MathCore.I1All
import AsIf.MathCore.BesselITable

/-!
The checks behind `i1f` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one. The cells and the residuals are shared with `i0f`; `I0Reject` has their cases.
-/

namespace AsIf.I1
open MathCore EFT.Lane Alg Packed Sweep Poly BesselI
open Erf (Piece Band chain ints pairs zoom reach)
open Cell (forceInts)
open Arc (evalI)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The functions -/

/-- The coefficient `i` of a table with another last bit in its high word. -/
def nudge (T : List DF) (i : Nat) : List DF :=
  T.set i ⟨(T.getD i ⟨0#32, 0#32⟩).hi ^^^ 1#32, (T.getD i ⟨0#32, 0#32⟩).lo⟩

/-- One unit in the last place of a high word is too much, in each of the first five coefficients. -/
theorem table_needs_words : ((List.range 5).all fun i =>
    !seriesOk (nudge U04 i) 18 (11*2^101/100) (zoom 3 1 (besList 1)) && !tableOk (nudge (farT 1 3) i) (2^100) (star 1 3)) = true := by
  decide +kernel
/-- Half of the distance is not true, and neither is the next segment. -/
theorem table_needs_gap : seriesOk U04 18 (5*2^101/100) (zoom 3 1 (besList 1)) = false ∧
    seriesOk U46 19 (35*2^101/10) (zoom 3 7 oddList) = false := by decide +kernel
/-- The polynomial in `1/x` belongs to its order, and its residual is not smaller. -/
theorem star_needs_order : farOk 0 3 (rho 3) (star 1 3) = false ∧ farOk 1 3 (rho 3/4) (star 1 3) = false := by decide +kernel
theorem value_needs_exp : ¬ (8*(expm+2^12)^8*first1*2^198 - Erf.kappa*value1*2^890).natAbs ≤ 2^1002 := by decide +kernel

/-! ### The sweeps -/

noncomputable def nearAccepts (u : Piece) : Bool :=
  forceInts (nearLine 22) fun L => u.ok L (nearU 22 + 9) 0 9 (nearNeed 0)

noncomputable def cellAccepts (u : Piece) : Bool :=
  forceInts (cellLine 40) fun L => forceNat (cellU 40 + cellE 40) fun U => evalI L ((u.band.last:Int)-(cellO 40:Int)) fun v =>
  forceNat (farRel 18*v.toNat/2^(U-12-18) + 1) fun need => u.ok L U (cellO 40) (cellE 40 : Nat) need

/-- The first piece of the binade `[2, 4)` and the third one of the cell `[40, 41]`. -/
def nearFirst : Piece := (nearPieces 128).getD 0 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩
def cellThird : Piece := (cellPieces 40).getD 2 ⟨0, 0, ⟨0, 0, 0, 0, 0, 0, 0, 0, []⟩⟩

theorem first_accepted : nearAccepts nearFirst = true ∧ cellAccepts cellThird = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : nearAccepts { nearFirst with band := { nearFirst.band with skip := [] } } = false ∧
    cellAccepts { cellThird with band := { cellThird.band with skip := [] } } = false := by decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : cellAccepts { cellThird with band := { cellThird.band with D := 8*cellThird.band.D } } = false ∧
    cellAccepts { cellThird with band := { cellThird.band with D := cellThird.band.D/2 } } = false := by decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : cellAccepts { cellThird with j := cellThird.j+1 } = false ∧
    cellAccepts { cellThird with j := cellThird.j-1 } = false := by decide +kernel
/-- A binade or a cell without its first piece is not covered. -/
theorem cover_needs_pieces : chain (nearHi 128) ((nearPieces 128).drop 1) (nearLo 128) = false ∧
    chain (cellEnd 40) ((cellPieces 40).drop 1) (40*2^18) = false := by decide +kernel
/-- The results do not overflow one input earlier. -/
theorem top_needs_place : evalI (cellLine 91) ((topFrom-1:Int)-(cellO 91:Int))
    (fun S => decide (((2^(cellU 91+128) : Nat) : Int) ≤ S)) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted. -/
theorem neighbours_rejected :
    (forceInts (nearLine 22) fun L => forceWord (wordOf 22 8421824) fun a => nearF 0 a fun y =>
      nearOk L 22 8421824 y && !nearOk L 22 8421824 (y+1#32) && !nearOk L 22 8421824 (y-1#32)) = true ∧
    (forceInts (cellLine 40) fun L => forceWord (wordOf 18 10513412) fun a => farF 1 1 a fun y =>
      cellOk L 40 10513412 y && !cellOk L 40 10513412 (y+1#32) && !cellOk L 40 10513412 (y-1#32)) = true := by decide +kernel

/-- The arithmetic alone is wrong for every input in the table of the function. -/
theorem table_needed : (ASIF_HARD_I1.all fun l => forceWord (at1 l 0#32) fun a =>
    cond (BitVec.ult a 0x40800000#32) (nearF 0 a fun y => !tableEntry a y)
      (farF 1 (cond (BitVec.ult a 0x41800000#32) 3 1) a fun y => !tableEntry a y)) = true := by decide +kernel

/-- The polynomial for `x ≥ 16` gives a wrong word below 16. -/
theorem needs_branch : (forceInts (cellLine 8) fun L => forceWord (wordOf 20 8388610) fun a => farF 1 3 a fun y => cellOk L 8 8388610 y) = true ∧
    (forceInts (cellLine 8) fun L => forceWord (wordOf 20 8388610) fun a => farF 1 1 a fun y => cellOk L 8 8388610 y) = false := by
  decide +kernel

end AsIf.I1
