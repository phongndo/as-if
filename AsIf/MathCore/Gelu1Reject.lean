import AsIf.MathCore.Gelu1All

/-!
The checks behind `geluf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Gelu
open Alg Packed Sweep MathCore EFT.Lane Mills Erf Ncdf

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- The test by blocks of inputs. -/
noncomputable def blocks : Many := many [] 0 0 0

/-! ### The sweeps -/

/-- Patches with a listed input, near the maximum of the magnitude and in the tail. -/
def one : Patch := ⟨65, 8454144, 8585216, 0, [
      ⟨22, 7, ⟨8454144, 131072, 31, 11, 8, 171, 905935134044498414240615152195113866, 33212445726598580338856314118300762113, [8512272]⟩⟩]⟩
def two : Patch := ⟨142, 9273344, 9338880, 4, [
      ⟨21, 4, ⟨9273344, 65536, 28, 9, 9, 178, 384765406767670882175152882645850910551, 16644362429548209654930745219882248306689, [9276436]⟩⟩]⟩
noncomputable def clears (p : Patch) : Bool := bellClear blocks true 0 (AsIf.Gelu.flat true false) 22 p
noncomputable def falls (p : Patch) : Bool := fallClear blocks fallBase 21 p
def change (f : Piece → Piece) (p : Patch) : Patch := { p with pieces := p.pieces.map f }

theorem both_accepted : clears one = true ∧ bellRuns true 22 (hardAbs true) (magF true) one = true ∧
    falls two = true ∧ bellRuns true 21 (hardAbs true) (magF true) two = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : clears (change (fun u => { u with band := { u.band with skip := [] } }) one) = false ∧
    falls (change (fun u => { u with band := { u.band with skip := [] } }) two) = false := by decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : clears (change (fun u => { u with band := { u.band with D := 8*u.band.D } }) one) = false ∧
    clears (change (fun u => { u with band := { u.band with D := u.band.D/2 } }) one) = false ∧
    falls (change (fun u => { u with band := { u.band with D := 8*u.band.D } }) two) = false ∧
    falls (change (fun u => { u with band := { u.band with D := u.band.D/2 } }) two) = false := by decide +kernel
/-- Twice the errors have no room. -/
theorem needs_errors : bellClear blocks true 0 (2*AsIf.Gelu.flat true false) 22 one = false ∧
    bellClear blocks true (AsIf.Gelu.flat true false) 0 22 one = false ∧ fallClear blocks (8*fallBase) 21 two = false := by decide +kernel
/-- Midpoints of the next binades are not midpoints here. -/
theorem needs_spacing : clears (change (fun u => { u with j := u.j+1 }) one) = false ∧
    clears (change (fun u => { u with j := u.j-1 }) one) = false := by decide +kernel
/-- The polynomials belong to their points of the table, to the sign, and to the scale. -/
theorem needs_point : clears { one with i := one.i+1 } = false ∧ clears { one with i := one.i-1 } = false ∧
    falls { two with i := two.i+1 } = false ∧ bellClear blocks false 0 (AsIf.Gelu.flat true false) 22 one = false ∧
    bellClear blocks true 0 (AsIf.Gelu.flat true false) 21 one = false := by decide +kernel
/-- The ends of a piece around the maximum do not bound its values. -/
theorem needs_shape : shaped true 24 ⟨24, 3, ⟨3*2^22 - 2^21, 2^22, 27, 11, 7, 147, 0, 1, []⟩⟩ = false ∧
    shaped true 24 ⟨24, 3, ⟨3*2^22, 2^22, 27, 11, 7, 147, 0, 1, []⟩⟩ = true := by decide +kernel
/-- A group without one of its patches is not covered. -/
theorem cover_needs_patches :
    covers (sideLast true false 23) (((sideGroups true false 23).flatMap sidePatches).drop 1) (sideFirst false 23) = false ∧
    covers (tailLast 20) ((tailGroups 20).flatMap tailPatches).dropLast (tailFirst 20) = false := by decide +kernel
/-- The input before `goneFrom` is not known to be below the smallest midpoint. -/
theorem needs_gone : fallGone 1000 459 20 (goneFrom-1) = false := by decide +kernel

/-! ### Single inputs -/

/-- The results for the listed inputs, and their neighbours. -/
theorem neighbours_rejected : (forceWord (wordOf 22 8512272) fun a => magF true a fun y => bellAt true 65 22 8512272 y) = true ∧
    (forceWord (wordOf 22 8512272) fun a => magF true a fun y => bellAt true 65 22 8512272 (y+1#32)) = false ∧
    (forceWord (wordOf 22 8512272) fun a => magF true a fun y => bellAt true 65 22 8512272 (y-1#32)) = false ∧
    (forceWord (wordOf 21 9276436) fun a => magF true a fun y => bellAt true 142 21 9276436 y) = true ∧
    (forceWord (wordOf 21 9276436) fun a => magF true a fun y => bellAt true 142 21 9276436 (y+1#32)) = false ∧
    (forceWord (wordOf 21 9276436) fun a => magF true a fun y => bellAt true 142 21 9276436 (y-1#32)) = false := by
  decide +kernel

/-- The arithmetic is wrong for every input in the table of the function. -/
theorem table_needed :
    ((magF true 0x3feff58d#32 fun y => bellAt true 60 23 0xeff58d y) ||
      (magF true 0x3ff8122b#32 fun y => bellAt true 62 23 0xf8122b y) ||
      (magF true 0x3ffa2f0c#32 fun y => bellAt true 63 23 0xfa2f0c y) ||
      (magF true 0x402fe332#32 fun y => bellAt true 88 22 0xafe332 y) ||
      (magF true 0x40925885#32 fun y => bellAt true 146 21 0x925885 y) ||
      (magF true 0x409f7c81#32 fun y => bellAt true 159 21 0x9f7c81 y) ||
      (magF true 0x41092947#32 fun y => bellAt true 274 20 0x892947 y) ||
      (magF true 0x41159aa2#32 fun y => bellAt true 299 20 0x959aa2 y) ||
      (magF true 0x4122c946#32 fun y => bellAt true 326 20 0xa2c946 y) ||
      (magF true 0x41231a84#32 fun y => bellAt true 326 20 0xa31a84 y) ||
      (magF true 0x4127be2a#32 fun y => bellAt true 335 20 0xa7be2a y)) = false := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (bellAt true 60 23 0xeff58d 0x3d6992a6#32 ||
    bellAt true 60 23 0xeff58d 0x3d6992a4#32 ||
    bellAt true 146 21 0x925885 0x37382e07#32 ||
    bellAt true 146 21 0x925885 0x37382e05#32 ||
    bellAt true 335 20 0xa7be2a 0x1726208a#32 ||
    bellAt true 335 20 0xa7be2a 0x17262088#32) = false := by decide +kernel

/-! ### The branches without arithmetic -/

/-- Half of an odd subnormal number is a tie, and the sign of the input decides it. -/
theorem ties_need_sign : as_if_geluf_cr 3#32 = 2#32 ∧ as_if_geluf_cr 0x80000003#32 = 0x80000001#32 := by decide +kernel
/-- The limits of the branches: just below 5.5 the result is not yet the input, and before the last limit it is not `-0`. -/
theorem limits_needed : as_if_geluf_cr 0x40a00000#32 ≠ 0x40a00000#32 ∧
    as_if_geluf_cr (0x80000000#32 ||| BitVec.ofNat 32 (goneFrom - 2^23 + 130*2^23 - 1)) ≠ 0x80000000#32 := by decide +kernel

end AsIf.Gelu
