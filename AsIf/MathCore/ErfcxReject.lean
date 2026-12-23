import AsIf.MathCore.ErfcxAll

/-!
The checks behind `erfcxf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Erfcx
open MathCore EFT.Lane Alg Erf Mills Erfc Packed Sweep

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The test by blocks of inputs. -/
noncomputable def blocks : Many := many [] 0 0 0

/-! ### The sweeps -/

/-- Patches with a listed input: negative inputs, positive inputs, and inputs from 10 on. -/
def one : Patch := ⟨77, 10027008, 10158080, 3, [
  ⟨22, 1, ⟨10027008, 131072, 25, 9, 10, 201, 47549147633391021121671333938570306667277431990,
    503164858921512529651876736149134942977835139073, [10143315]⟩⟩]⟩
def two : Patch := ⟨85, 11075584, 11206656, 3, [
  ⟨22, 3, ⟨11075584, 131072, 27, 12, 7, 153, 19673579129483989393176946676462, 219951525928148167272975030026241, [11108979]⟩⟩]⟩
def three : Patch := ⟨213, 13893632, 14024704, 0, [
  ⟨20, 2, ⟨13893632, 131072, 26, 12, 8, 171, 721544230995006893153877109881853407, 39738356076971965265960658410248601601,
    [13901868]⟩⟩]⟩
def change (f : Piece → Piece) (p : Patch) : Patch := { p with pieces := p.pieces.map f }
def unlist : Piece → Piece := fun u => { u with band := { u.band with skip := [] } }
def widen (r : Nat) : Piece → Piece := fun u => { u with band := { u.band with D := r*u.band.D } }
def narrow : Piece → Piece := fun u => { u with band := { u.band with D := u.band.D/8 } }

theorem all_accepted : xClear blocks true 4 22 one = true ∧ xRuns true 22 (hardAbs true) (nearF true 4) one = true ∧
    xClear blocks false 4 22 two = true ∧ xRuns false 22 (hardAbs false) (nearF false 4) two = true ∧
    farClear blocks 3 11 (-3) three = true ∧ farRuns 3 [3] (hardAbs false) farF three = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : xClear blocks true 4 22 (change unlist one) = false ∧ xClear blocks false 4 22 (change unlist two) = false ∧
    farClear blocks 3 11 (-3) (change unlist three) = false := by decide +kernel
/-- A larger distance is not true, and an eighth of it is not enough. -/
theorem needs_distance : xClear blocks true 4 22 (change (widen 64) one) = false ∧ xClear blocks false 4 22 (change (widen 64) two) = false ∧
    farClear blocks 3 11 (-3) (change (widen 64) three) = false ∧ xClear blocks true 4 22 (change narrow one) = false ∧
    xClear blocks false 4 22 (change narrow two) = false ∧ farClear blocks 3 11 (-3) (change narrow three) = false := by decide +kernel
/-- A cell of the fast test. It rejects the same changes, a bound that is too small, a term less and lanes that are too narrow. -/
def cell : Patch := ⟨213, 13893632, 13910016, 0, [
  ⟨20, 2, ⟨13893632, 16384, 26, 14, 5, 109, 548112263589696313, 8616882397931110401, [13901868]⟩⟩]⟩
noncomputable def fast (w d : Nat) (p : Patch) : Bool := wires w d 14 fun ok => farClear ok 3 11 (-3) p
theorem fast_rejects : fast 144 5 cell = true ∧ fast 144 5 (change unlist cell) = false ∧ fast 144 5 (change (widen 1024) cell) = false ∧
    fast 144 5 (change narrow cell) = false ∧ fast 144 5 (change (fun u => { u with band := { u.band with c := u.band.c/8 } }) cell) = false ∧
    fast 144 5 (change (fun u => { u with band := { u.band with deg := 4 } }) cell) = false ∧ fast 100 5 cell = false ∧
    fast 144 4 cell = false ∧ fast 144 5 (change (fun u => { u with j := u.j-1 }) cell) = false ∧
    fast 144 5 { cell with i := cell.i+1 } = false := by decide +kernel
/-- Midpoints of the next binades are not midpoints here. -/
theorem needs_spacing : xClear blocks true 4 22 (change (fun u => { u with j := u.j+1 }) one) = false ∧
    xClear blocks false 4 22 (change (fun u => { u with j := u.j+1 }) two) = false ∧
    farClear blocks 3 11 (-3) (change (fun u => { u with j := u.j-1 }) three) = false := by decide +kernel
/-- The polynomials belong to their points of the table, to the sign, to the scale and to the exponent. -/
theorem needs_point : xClear blocks true 4 22 { one with i := one.i+1 } = false ∧ xClear blocks false 4 22 { two with i := two.i-1 } = false ∧
    farClear blocks 3 11 (-3) { three with i := three.i+1 } = false ∧ xClear blocks false 4 22 one = false ∧ xClear blocks true 4 22 two = false ∧
    xClear blocks true 4 21 one = false ∧ farClear blocks 4 11 (-4) three = false := by decide +kernel
/-- The exponential needs the size of the square. -/
theorem needs_square : xClear blocks true 4 22 { one with e := 2 } = false := by decide +kernel
/-- A thousand times the error has no room. -/
theorem needs_error : farClear blocks 3 11000 (-3) three = false := by decide +kernel
/-- A group without one of its patches is not covered. -/
theorem cover_needs_patches :
    covers (nearLast true 4 22) (((nearGroups true 4 22).flatMap nearPatches).drop 1) (nearFirst 4 22) = false ∧
    covers (2^24) ((farGroups 5).flatMap farPatches).dropLast (farFirst 5) = false := by decide +kernel
/-- The input before `overFrom` is not known to overflow. -/
theorem needs_over : xOver 1000 300 20 (overFrom-1) = false := by decide +kernel
/-- One term less of the series is not enough for 10, and the fraction with one level less is not close enough. -/
theorem needs_terms : Nat.ble (oddFact 11*2^(13*11+64)) (2^(2*3*11)*160^(2*11)) = false ∧
    Nat.ble (weigh 100 (plus (List.replicate 15 0 ++ scaled (2^15) levelPolys.1) (scaled (-1) (times levelPolys.1 (seriesPoly 15))))*2^63)
      (2^15*256*100^23) = false := by decide +kernel

/-! ### Single inputs -/

/-- The results for the listed inputs, and their neighbours. -/
theorem neighbours_rejected :
    (forceWord (wordOf 22 10143315) fun a => nearF true 4 a fun y => xAt true 77 22 10143315 y) = true ∧
    (forceWord (wordOf 22 10143315) fun a => nearF true 4 a fun y => xAt true 77 22 10143315 (y+1#32)) = false ∧
    (forceWord (wordOf 22 10143315) fun a => nearF true 4 a fun y => xAt true 77 22 10143315 (y-1#32)) = false ∧
    (forceWord (wordOf 22 11108979) fun a => nearF false 4 a fun y => xAt false 85 22 11108979 y) = true ∧
    (forceWord (wordOf 22 11108979) fun a => nearF false 4 a fun y => xAt false 85 22 11108979 (y+1#32)) = false ∧
    (forceWord (wordOf 22 11108979) fun a => nearF false 4 a fun y => xAt false 85 22 11108979 (y-1#32)) = false ∧
    (forceWord (bigWord 3 13901868) fun a => farF 3 a fun y => farAt 3 213 13901868 y) = true ∧
    (forceWord (bigWord 3 13901868) fun a => farF 3 a fun y => farAt 3 213 13901868 (y+1#32)) = false ∧
    (forceWord (bigWord 3 13901868) fun a => farF 3 a fun y => farAt 3 213 13901868 (y-1#32)) = false := by decide +kernel

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed :
    ((nearF false 1 0x3e723653#32 fun y => xAt false 8 26 0xf23653 y) ||
      (nearF false 2 0x3f3a8ed5#32 fun y => xAt false 23 24 0xba8ed5 y) ||
      (nearF false 2 0x3f704786#32 fun y => xAt false 30 24 0xf04786 y) ||
      (nearF false 3 0x3f8fce4e#32 fun y => xAt false 36 23 0x8fce4e y) ||
      (nearF false 4 0x3febd466#32 fun y => xAt false 59 23 0xebd466 y) ||
      (nearF false 4 0x40322af2#32 fun y => xAt false 89 22 0xb22af2 y) ||
      (nearF false 4 0x40576047#32 fun y => xAt false 108 22 0xd76047 y) ||
      (nearF false 4 0x40d1ea77#32 fun y => xAt false 210 21 0xd1ea77 y) ||
      (nearF false 4 0x41016f41#32 fun y => xAt false 259 20 0x816f41 y) ||
      (nearF true 1 0x3e925671#32 fun y => xAt true 9 25 0x925671 y) ||
      (nearF true 4 0x4003ef23#32 fun y => xAt true 66 22 0x83ef23 y) ||
      (nearF true 4 0x40c7d8c1#32 fun y => xAt true 200 21 0xc7d8c1 y) ||
      (nearF true 4 0x40ce56a8#32 fun y => xAt true 206 21 0xce56a8 y) ||
      (nearF true 4 0x40edeed2#32 fun y => xAt true 238 21 0xedeed2 y) ||
      (nearF true 4 0x40f3f19d#32 fun y => xAt true 244 21 0xf3f19d y) ||
      (nearF true 4 0x4113d26a#32 fun y => xAt true 296 20 0x93d26a y) ||
      (nearF true 4 0x41157561#32 fun y => xAt true 299 20 0x957561 y) ||
      (farF 4 0x419972ac#32 fun y => farAt 4 153 0x9972ac y) ||
      (farF 21 0x4a1d88b1#32 fun y => farAt 21 157 0x9d88b1 y) ||
      (farF 21 0x4a4ecf8b#32 fun y => farAt 21 207 0xcecf8b y) ||
      (farF 21 0x4a7a083a#32 fun y => farAt 21 251 0xfa083a y)) = false := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (xAt false 8 26 0xf23653 0x3f47cc42#32 || xAt false 8 26 0xf23653 0x3f47cc44#32 ||
    xAt true 299 20 0x957561 0x7eec79d0#32 || xAt true 299 20 0x957561 0x7eec79d2#32 ||
    farAt 21 251 0xfa083a 0x3413e140#32 || farAt 21 251 0xfa083a 0x3413e142#32) = false := by decide +kernel

/-! ### The branches without arithmetic -/

/-- The limits of the branches: at `2^-24` the result is not 1, and before `overFrom` it is finite. -/
theorem limits_needed : as_if_erfcxf_cr 0x33800000#32 ≠ 0x3f800000#32 ∧
    as_if_erfcxf_cr (BitVec.ofNat 32 (2^31 + 129*2^23 + overFrom - 1)) ≠ 0x7f800000#32 ∧
    as_if_erfcxf_cr (BitVec.ofNat 32 (2^31 + 129*2^23 + overFrom)) = 0x7f800000#32 := by decide +kernel

end AsIf.Erfcx
