import AsIf.MathCore.TanpiMain

/-!
The checks behind `tanpif` reject wrong facts. Each case is one of the real computations with
one thing changed, next to the unchanged one.
-/

namespace AsIf.Tanpi
open MathCore Real32 Poly

set_option maxRecDepth 100000
set_option Elab.async false

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def arithmetic (i : Nat) (e : Hard) : Bool :=
  signPoint (tile i) (if e.flip then -1 else 1) e.t (quotient e.flip e.g e.p e.m*2^e.p)

/-- The tiles of the hard inputs. -/
def hardTiles : List Nat := [63, 64, 43, 44, 30, 20, 11, 79]

theorem hard_tiles : ((hardTiles.zip hards).all fun (i, e) => (tile i).points.contains e.m &&
    (tile i).g == e.g && (tile i).flip == e.flip && (tile i).p == e.p) = true := by decide +kernel

theorem hard_inputs_are_wrong : ((hardTiles.zip hards).all fun (i, e) => !arithmetic i e) = true := by decide +kernel

/-! The table has the right results: one unit more or less fails. -/

def entryOk (d : Int) (e : Hard) : Bool :=
  let r := (e.r + d).toNat
  let P := quotient e.flip e.g e.p e.m*2^e.p
  decide (((mid (r-1)*2^(50+24*e.g) : Nat) : Int) < P) &&
    decide (P < ((mid r*2^(50+24*e.g) : Nat) : Int))

theorem table_accepts : hards.all (entryOk 0) = true := by decide +kernel
theorem table_rejects : (hards.all fun e => !entryOk 1 e && !entryOk (-1) e) = true := by
  decide +kernel

/-! A sweep needs its exceptions, and the polynomial of each piece. -/

noncomputable def sweepWith (f : Piece → Piece) : Bool :=
  let t := tile 108
  Tile.far { t with pieces := t.pieces.map f }

def lostSkips (c : Piece) : Piece := { c with skip := [] }
def wrongPolynomial (c : Piece) : Piece := { c with q := add c.q [2^(c.w-50)] }

theorem sweep_accepts : sweepWith id = true := by decide +kernel
theorem sweep_needs_exceptions : sweepWith lostSkips = false := by decide +kernel
theorem sweep_needs_polynomial : sweepWith wrongPolynomial = false := by decide +kernel

/-! The declared errors may not be much smaller. -/

def lessSine (t : Tile) : Tile := { t with ds := t.ds/2 }
def lessCosine (t : Tile) : Tile := { t with dc := t.dc/2 }
def lessMargin (t : Tile) : Tile := { t with d := t.d/2 }

theorem errors_accept : ((tile 108).ranges && (tile 108).shape) = true := by decide +kernel
theorem errors_need_sine : (lessSine (tile 108)).ranges = false := by decide +kernel
theorem errors_need_cosine : (lessCosine (tile 108)).ranges = false := by decide +kernel
theorem errors_need_margin : (lessMargin (tile 108)).shape = false := by decide +kernel

end AsIf.Tanpi
