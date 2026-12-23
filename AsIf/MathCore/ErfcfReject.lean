import AsIf.MathCore.ErfcfAll

/-!
The checks behind `erfcf` reject wrong facts. Each case is one of the real computations with one thing
changed, next to the unchanged one.
-/

namespace AsIf.Erfc
open Alg Packed Sweep MathCore EFT.Lane Mills
open Cell (forceInts)
open Arc (lineFrom)
open Erf (exactI exactT inside headT segT kappa wordOf)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The polynomial of the tail -/

/-- The coefficient `i` of a table with another last bit in its high word. -/
def nudge (T : List DF) (i : Nat) : List DF :=
  T.set i ⟨(T.getD i ⟨0#32, 0#32⟩).hi ^^^ 1#32, (T.getD i ⟨0#32, 0#32⟩).lo⟩

/-- One unit in the last place of a high word is too much, in each of the first four coefficients. -/
theorem fit_needs_table : fitOk tailT 45 50 = true ∧
    ((List.range 4).all fun i => !fitOk (nudge tailT i) 45 50) = true := by decide +kernel
theorem fit_needs_error : fitOk tailT 60 50 = false := by decide +kernel
/-- Only the last point of the table has the value `1/(2*x)` with which the walk starts. -/
theorem walk_needs_start : walkTop 2 412 4 = true ∧ walkTop 2 412 3 = false := by decide +kernel
/-- The error of Horner's scheme is more than 4. -/
theorem reach_needs_error : ¬ (Erf.reach (107/1000) 26 tailT).2.2 ≤ 4/2^48 := by decide +kernel
/-- A pair that is not normalized has no error bound. -/
theorem reach_needs_pairs : (Erf.reach (1/4) 26 [⟨0x3f800000#32, 0x3f800000#32⟩]).1 = false := by decide +kernel

/-! ### The sweeps of the tail -/

/-- A patch with listed inputs. -/
def one : Patch := ⟨128, 8388608, 8421376, 5, [
  ⟨21, 2, ⟨8388608, 8666, 26, 15, 7, 137, 229435485351189392355642967, 33941615429496963054971125761, []⟩⟩,
  ⟨21, 3, ⟨8397274, 24102, 27, 15, 8, 154, 340432993385367241373180458006165,
    4299857164317062704727134134337537, [8411847]⟩⟩]⟩
noncomputable def clears (p : Patch) (K : Nat := kappa) (w : Nat := 240) (d : Nat := 8) : Bool :=
  Erf.lanes w d 15 fun ok => p.clear ok 2 K tailBase 21
noncomputable def runs (p : Patch) : Bool := p.runs 2 kappa 21 hardWords tailF
def change (f : Erf.Piece → Erf.Piece) (p : Patch) : Patch := { p with pieces := p.pieces.map f }

theorem one_accepted : clears one = true ∧ runs one = true := by decide +kernel
/-- The listed inputs are really close to midpoints. -/
theorem needs_listed : clears (change (fun u => { u with band := { u.band with skip := [] } }) one) = false := by
  decide +kernel
/-- Eight times the distance is not true, and half of it is not enough. -/
theorem needs_distance : clears (change (fun u => { u with band := { u.band with D := 8*u.band.D } }) one) = false ∧
    clears (change (fun u => { u with band := { u.band with D := u.band.D/2 } }) one) = false := by decide +kernel
/-- Midpoints of the next binades are not midpoints here. -/
theorem needs_spacing : clears (change (fun u => { u with j := u.j+1 }) one) = false ∧
    clears (change (fun u => { u with j := u.j-1 }) one) = false := by decide +kernel
/-- The polynomial belongs to its point of the table. -/
theorem needs_point : clears { one with i := one.i+1 } = false ∧ clears { one with i := one.i-1 } = false := by decide +kernel
/-- The exponent of the bound for `x^2` is needed. -/
theorem needs_exponent : clears { one with e := one.e-1 } = false := by decide +kernel
/-- The constant factor in front of the tail is needed. -/
theorem needs_factor : clears one (kappa + kappa/2^20) = false ∧
    one.runs 2 (kappa + kappa/2^20) 21 hardWords tailF = false := by decide +kernel
/-- The lanes must hold the carries, and all coefficients must be there. -/
theorem needs_lanes : clears one kappa (240-60) = false ∧ clears one kappa 240 (8-1) = false := by decide +kernel
/-- A group without one of its patches is not covered. -/
theorem cover_needs_patches : covers (tailLast 23) (((tailGroups 23).flatMap tailPatches).drop 1) (tailFirst 23) = false ∧
    covers (tailLast 20) ((tailGroups 20).flatMap tailPatches).dropLast (tailFirst 20) = false := by decide +kernel
/-- The input before `goneFrom` is not known to be below the smallest midpoint. -/
theorem needs_gone : goneAt 2 kappa 1000 322 20 (goneFrom-1) = false := by decide +kernel

/-! ### Single inputs -/

/-- The result for a listed input, and its neighbours. -/
theorem neighbours_rejected :
    (forceWord (wordOf 21 8411847) fun a => tailF a fun y => hardAt 2 kappa 128 21 8411847 y) = true ∧
    (forceWord (wordOf 21 8411847) fun a => tailF a fun y => hardAt 2 kappa 128 21 8411847 (y+1#32)) = false ∧
    (forceWord (wordOf 21 8411847) fun a => tailF a fun y => hardAt 2 kappa 128 21 8411847 (y-1#32)) = false := by decide +kernel

/-- The arithmetic is wrong for five of the six inputs in the table of the function. The sixth, `0xb76c9f62`, is right without it. -/
theorem table_needed :
    ((segF false 1 0x3fac815a#32 fun y => exactOk false 23 0xac815a y) || (segF false 1 0x3faf0760#32 fun y => exactOk false 23 0xaf0760 y) ||
      (tailF 0x3fdf148b#32 fun y => exactOk false 23 0xdf148b y) || (tailF 0x40991821#32 fun y => hardAt 2 kappa 153 21 0x991821 y) ||
      (tailF 0x410ca417#32 fun y => hardAt 2 kappa 281 20 0x8ca417 y)) = false ∧
    (headF 0x376c9f62#32 0xb76c9f62#32 fun y => exactOk true 40 0xec9f62 y) = true := by decide +kernel
/-- The entries of the table have no other accepted value. -/
theorem table_exact : (exactOk false 23 0xac815a 0x3d68134a#32 || exactOk false 23 0xac815a 0x3d681348#32 ||
    hardAt 2 kappa 281 20 0x8ca417 0x05bc9702#32 || hardAt 2 kappa 281 20 0x8ca417 0x05bc9700#32) = false := by decide +kernel

end AsIf.Erfc
