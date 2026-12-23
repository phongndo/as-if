import AsIf.MathCore.NormcdfAll

/-!
The checks behind `normcdff` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Ncdf
open Alg Packed Sweep MathCore EFT.Lane Mills Erf

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The test by blocks of inputs. -/
noncomputable def blocks : Test := fun L U o E need u => u.ok L U o E need

/-! ### The sweeps -/

/-- A patch with a listed input. -/
def one : Patch := ⟨68, 8847360, 8897463, 0, [
      ⟨22, 6, ⟨8847360, 50103, 30, 11, 7, 147, 19479838626205649792597701382, 3094850098213450687247810560001,
        [8888499]⟩⟩]⟩
noncomputable def clears (p : Patch) : Bool := p.sideClear blocks true 1 rootInv 0 20000 22
noncomputable def runs (p : Patch) : Bool := p.sideRuns true 1 rootInv 22 (hardAbs true) (mainF true)
def change (f : Piece → Piece) (p : Patch) : Patch := { p with pieces := p.pieces.map f }

theorem one_accepted : clears one = true ∧ runs one = true := by decide +kernel
/-- The listed input is really close to a midpoint. -/
theorem needs_listed : clears (change (fun u => { u with band := { u.band with skip := [] } }) one) = false := by
  decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : clears (change (fun u => { u with band := { u.band with D := 8*u.band.D } }) one) = false ∧
    clears (change (fun u => { u with band := { u.band with D := u.band.D/2 } }) one) = false := by decide +kernel
/-- Twice the errors have no room, whether they are absolute or relative. -/
theorem needs_errors : one.sideClear blocks true 1 rootInv 0 40000 22 = false ∧ one.sideClear blocks true 1 rootInv 20000 0 22 = false := by
  decide +kernel
/-- Midpoints of the next binades are not midpoints here. -/
theorem needs_spacing : clears (change (fun u => { u with j := u.j+1 }) one) = false ∧
    clears (change (fun u => { u with j := u.j-1 }) one) = false := by decide +kernel
/-- The polynomial belongs to its point of the table. -/
theorem needs_point : clears { one with i := one.i+1 } = false ∧ clears { one with i := one.i-1 } = false := by decide +kernel
/-- The constant factor in front of the tail is needed, and so is the sign of the argument. -/
theorem needs_factor : one.sideClear blocks true 1 (rootInv + rootInv/2^20) 0 20000 22 = false ∧
    one.sideRuns true 1 (rootInv + rootInv/2^20) 22 (hardAbs true) (mainF true) = false ∧
    one.sideClear blocks false 1 rootInv 0 20000 22 = false ∧
    one.sideRuns false 1 rootInv 22 (hardAbs true) (mainF true) = false := by decide +kernel
/-- A group without one of its patches is not covered. -/
theorem cover_needs_patches :
    covers (sideLast true false 23) (((sideGroups true false 23).flatMap sidePatches).drop 1) (sideFirst false 23) = false ∧
    covers (tailLast 20) ((tailGroups 20).flatMap tailPatches).dropLast (tailFirst 20) = false := by decide +kernel
/-- The input before `goneFrom` is not known to be below the smallest midpoint. -/
theorem needs_gone : goneAt 1 rootInv 1000 453 20 (goneFrom-1) = false := by decide +kernel

/-! ### Single inputs -/

/-- The result for a listed input, and its neighbours. -/
theorem neighbours_rejected :
    (forceWord (wordOf 22 8888499) fun a => mainF true a fun y => sideAt true 1 rootInv 68 22 8888499 y) = true ∧
    (forceWord (wordOf 22 8888499) fun a => mainF true a fun y => sideAt true 1 rootInv 68 22 8888499 (y+1#32)) = false ∧
    (forceWord (wordOf 22 8888499) fun a => mainF true a fun y => sideAt true 1 rootInv 68 22 8888499 (y-1#32)) = false := by
  decide +kernel

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed :
    ((mainF true 0x3fe180b1#32 fun y => hardAt 1 rootInv 56 23 0xe180b1 y) || (mainF true 0x3fec349a#32 fun y => hardAt 1 rootInv 59 23 0xec349a y) ||
      (mainF true 0x40c7557e#32 fun y => hardAt 1 rootInv 199 21 0xc7557e y) || (mainF true 0x40cf95dc#32 fun y => hardAt 1 rootInv 208 21 0xcf95dc y) ||
      (mainF true 0x40d807f9#32 fun y => hardAt 1 rootInv 216 21 0xd807f9 y) || (mainF true 0x40e64eb0#32 fun y => hardAt 1 rootInv 230 21 0xe64eb0 y) ||
      (mainF true 0x4144a258#32 fun y => hardAt 1 rootInv 393 20 0xc4a258 y)) = false := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (hardAt 1 rootInv 56 23 0xe180b1 0x3d1ff9da#32 || hardAt 1 rootInv 56 23 0xe180b1 0x3d1ff9d8#32 ||
    hardAt 1 rootInv 393 20 0xc4a258 0x0688defa#32 || hardAt 1 rootInv 393 20 0xc4a258 0x0688def8#32) = false := by decide +kernel
/-- The value at the first input that gives 1 is not closer to the word below 1. -/
theorem one_exact : sideAt false 1 rootInv 181 21 0xb504f3 0x3f7fffff#32 = false := by decide +kernel

/-! ### The branches -/

/-- The four special inputs are on the other side of `k/2` than their quotients in the code. -/
theorem specials_needed : ∀ k < 5, k = 2 ∨ crossWord (k+1) ∈ specials ∧
    2*(Grid.value F.n (crossWord (k+1))*(2^40-1))^2 < ((k+1)*2^149*2^40)^2 := by decide +kernel
/-- The branches change exactly at the words of the list. -/
theorem cross_needs_word : ∀ k < 8,
    (forceWord (BitVec.ofNat 32 (crossWord (k+1))) fun a =>
      dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun t => flt t.hi (halfWord (k+1))) = false ∧
    (forceWord (BitVec.ofNat 32 (crossWord (k+1) - 1)) fun a =>
      dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun t => flt t.hi (halfWord (k+1))) = true := by decide +kernel
/-- The bounds of Horner's scheme need the errors of the products. -/
theorem reach_needs_error : ¬ (reach (251/1000) (49/4) headT).2.2 ≤ 20000/2^60 ∧
    ¬ (reach (251/1000) (segRel 0) (segT 0)).2.2 ≤ 27000/2^60 := by decide +kernel

end AsIf.Ncdf
