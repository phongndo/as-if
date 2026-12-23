import AsIf.MathCore.DawsnAll

/-!
The checks behind `dawsnf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Dawsn
open MathCore EFT.Lane Alg Erf Poly
open Mills (covers Patch grow resid)
open Erfcx (bigWord oddFact)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The test by blocks of inputs. -/
noncomputable def blocks : Many := many [] 0 0 0

/-! ### The table and the cells -/

/-- The cell 5 with a value that is 2^8 units too large, and against the value after the next one. -/
theorem needs_value : ((eval (dCell 5) 1 - pointAt 6).natAbs ≤ 2^4) ∧
    ¬((eval (grow (-2) 5 5 5 24 0 0 (pointAt 5 + 2^8) (2^120)) 1 - pointAt 6).natAbs ≤ 2^4) ∧
    ¬((eval (dCell 5) 1 - pointAt 7).natAbs ≤ 2^4) := by decide +kernel
/-- The cells solve `y' = 1-2xy`, not `y' = 1-xy` and not the equation of the next cell. -/
theorem needs_equation : total (resid (-2) 5 5 5 0 0 (2^120) (dCell 5)) ≤ 2^23 ∧
    ¬(total (resid (-1) 5 5 5 0 0 (2^120) (dCell 5)) ≤ 2^23) ∧
    ¬(total (resid (-2) 6 5 5 0 0 (2^120) (dCell 5)) ≤ 2^23) := by decide +kernel
/-- The polynomials of the code are near the function on their own segments only. -/
theorem needs_segment : fitOk 1 23 = true ∧ fitOk 4 91 = true ∧ fitOk 3 91 = false ∧ fitOk 5 91 = false ∧ fitOk 1 60 = false := by
  decide +kernel

/-! ### The sweeps -/

/-- Patches with a listed input: below 1, below 3, and from 10 on. -/
def low : Patch := ⟨23, 11796480, 12320768, 0, [
  ⟨24, 1, ⟨11796480, 524288, 25, 12, 8, 182, 53909185337788836421793862619593689268225,
    447811615637142452057111497502192283156481, [11948368]⟩⟩]⟩
def mid : Patch := ⟨91, 11862016, 11993088, 0, [
  ⟨22, 3, ⟨11862016, 131072, 27, 12, 8, 168, 922718806707148493250746497311571969,
    39876844944149877100031817795223158785, [11883193]⟩⟩]⟩
def high : Patch := ⟨167, 10878976, 11010048, 0, [
  ⟨20, 2, ⟨10878976, 131072, 26, 12, 8, 168, 745250639104505529684841837990379521,
    28319483405864137853481887324593717249, [10921725]⟩⟩]⟩
def change (f : Piece → Piece) (p : Patch) : Patch := { p with pieces := p.pieces.map f }
def unlist : Piece → Piece := fun u => { u with band := { u.band with skip := [] } }
def widen : Piece → Piece := fun u => { u with band := { u.band with D := 64*u.band.D } }
def narrow : Piece → Piece := fun u => { u with band := { u.band with D := u.band.D/8 } }

theorem all_accepted : dClear blocks 1 24 low = true ∧ dRuns 24 hardAbs (nearF 1) low = true ∧
    dClear blocks 4 22 mid = true ∧ dRuns 22 hardAbs (nearF 4) mid = true ∧
    farClear blocks 3 55 (-3) high = true ∧ farRuns 3 [3] hardAbs farF high = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : dClear blocks 1 24 (change unlist low) = false ∧ dClear blocks 4 22 (change unlist mid) = false ∧
    farClear blocks 3 55 (-3) (change unlist high) = false := by decide +kernel
/-- 64 times the distance is not true, and an eighth of it is not enough. -/
theorem needs_distance : dClear blocks 1 24 (change widen low) = false ∧ dClear blocks 4 22 (change widen mid) = false ∧
    farClear blocks 3 55 (-3) (change widen high) = false ∧ dClear blocks 1 24 (change narrow low) = false ∧
    dClear blocks 4 22 (change narrow mid) = false ∧ farClear blocks 3 55 (-3) (change narrow high) = false := by decide +kernel
/-- Midpoints of the next binades are not midpoints here. -/
theorem needs_spacing : dClear blocks 1 24 (change (fun u => { u with j := u.j+1 }) low) = false ∧
    dClear blocks 4 22 (change (fun u => { u with j := u.j+1 }) mid) = false ∧
    farClear blocks 3 55 (-3) (change (fun u => { u with j := u.j-1 }) high) = false := by decide +kernel
/-- The polynomials belong to their points of the table, to the branch and to the scale. -/
theorem needs_point : dClear blocks 1 24 { low with i := low.i+1 } = false ∧ dClear blocks 4 22 { mid with i := mid.i-1 } = false ∧
    farClear blocks 3 55 (-3) { high with i := high.i+1 } = false ∧ dClear blocks 3 22 mid = false ∧ dClear blocks 4 21 mid = false := by decide +kernel
/-- A thousand times the error has no room. -/
theorem needs_error : farClear blocks 3 55000 (-3) high = false := by decide +kernel
/-- A piece around the maximum near 0.924 is not accepted: its ends do not bound its values. -/
theorem needs_shape : shapeOk 24 ⟨24, 2, ⟨15000000, 1000000, 25, 12, 8, 182, 0, 0, []⟩⟩ = false := by decide +kernel
/-- A group without one of its patches is not covered. -/
theorem cover_needs_patches :
    covers (2^24) (((nearGroups 1 24).flatMap nearPatches).drop 1) (2^23) = false ∧
    covers (2^24) ((farGroups 5).flatMap farPatches).dropLast (farFirst 5) = false := by decide +kernel
/-- One term less of the series is not enough for 10. -/
theorem needs_terms : Nat.ble (oddFact 11*2^(13*11+64)) (2^(2*3*11)*160^(2*11)) = false := by decide +kernel

/-! ### Single inputs -/

/-- The results for listed inputs, and their neighbours. -/
theorem neighbours_rejected :
    (forceWord (wordOf 24 12551162) fun a => nearF 1 a fun y => dAt 24 24 12551162 y) = true ∧
    (forceWord (wordOf 24 12551162) fun a => nearF 1 a fun y => dAt 24 24 12551162 (y+1#32)) = false ∧
    (forceWord (wordOf 24 12551162) fun a => nearF 1 a fun y => dAt 24 24 12551162 (y-1#32)) = false ∧
    (forceWord (wordOf 22 11883193) fun a => nearF 4 a fun y => dAt 91 22 11883193 y) = true ∧
    (forceWord (wordOf 22 11883193) fun a => nearF 4 a fun y => dAt 91 22 11883193 (y+1#32)) = false ∧
    (forceWord (wordOf 22 11883193) fun a => nearF 4 a fun y => dAt 91 22 11883193 (y-1#32)) = false ∧
    (forceWord (bigWord 3 10921725) fun a => farF 3 a fun y => farAt 3 167 10921725 y) = true ∧
    (forceWord (bigWord 3 10921725) fun a => farF 3 a fun y => farAt 3 167 10921725 (y+1#32)) = false ∧
    (forceWord (bigWord 3 10921725) fun a => farF 3 a fun y => farAt 3 167 10921725 (y-1#32)) = false := by decide +kernel

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed :
    ((nearF 0 0x399285ff#32 fun y => dAt 0 35 0x9285ff y) || (nearF 0 0x39d352c7#32 fun y => dAt 0 35 0xd352c7 y) ||
      (nearF 0 0x3a59099d#32 fun y => dAt 0 34 0xd9099d y) || (nearF 0 0x3a88b9a0#32 fun y => dAt 0 33 0x88b9a0 y) ||
      (nearF 0 0x3b50b93e#32 fun y => dAt 0 32 0xd0b93e y) || (nearF 0 0x3d63612a#32 fun y => dAt 2 28 0xe3612a y) ||
      (nearF 0 0x3da0bfd4#32 fun y => dAt 3 27 0xa0bfd4 y) || (nearF 1 0x3f365150#32 fun y => dAt 23 24 0xb65150 y) ||
      (nearF 2 0x3f9912c7#32 fun y => dAt 38 23 0x9912c7 y) || (nearF 6 0x40a8eba0#32 fun y => dAt 169 21 0xa8eba0 y) ||
      (nearF 7 0x411e78d5#32 fun y => dAt 317 20 0x9e78d5 y) || (farF 3 0x417f799e#32 fun y => farAt 3 255 0xff799e y) ||
      (farF 6 0x42b5df40#32 fun y => farAt 6 181 0xb5df40 y) || (farF 9 0x4405fa2c#32 fun y => farAt 9 133 0x85fa2c y) ||
      (farF 13 0x4618e832#32 fun y => farAt 13 153 0x98e832 y)) = false := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (dAt 0 35 0x9285ff 0x399285fe#32 || dAt 0 35 0x9285ff 0x39928600#32 ||
    dAt 317 20 0x9e78d5 0x3d4fd85b#32 || dAt 317 20 0x9e78d5 0x3d4fd85d#32 ||
    farAt 13 153 0x98e832 0x38564cd8#32 || farAt 13 153 0x98e832 0x38564cda#32) = false := by decide +kernel

/-! ### The branches without arithmetic -/

/-- Twice the limit of the first branch is too much: the result is not the input there. -/
theorem limit_needed : as_if_dawsnf_cr 0x39800000#32 ≠ 0x39800000#32 := by decide +kernel

end AsIf.Dawsn
