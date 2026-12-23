import AsIf.MathCore.Y1Cells1
import AsIf.MathCore.Y1Far

/-!
The checks behind `y1f` reject wrong facts. Each case is one of the real computations with one thing changed, next to the unchanged one.
-/

namespace AsIf.Y1
open MathCore EFT.Lane Alg Erf BesselI BesselJ BesselY

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-! ### The tables -/

/-- The coefficient `i` of a table with another last bit in its high word. -/
def nudge (T : List DF) (i : Nat) : List DF :=
  T.set i ⟨(T.getD i ⟨0#32, 0#32⟩).hi ^^^ 1#32, (T.getD i ⟨0#32, 0#32⟩).lo⟩

/-- One unit in the last place of a high word is too much, in each of the first five coefficients. -/
theorem table_needs_words : ∀ i < 5, (!lowa.ok 1 (nudge TJ i) TR && !lowa.ok 1 TJ (nudge TR i) &&
    !zeroTab (nudge T1 i) 1567932444063341106511141122904197255235895296 p54.C.loc 10 (311) 513 255987215625069134577957292865) = true := fun i hi => match i, hi with
  | 0, _ => by decide +kernel
  | 1, _ => by decide +kernel
  | 2, _ => by decide +kernel
  | 3, _ => by decide +kernel
  | 4, _ => by decide +kernel
/-- The other order has other tables. -/
theorem table_needs_order : lowa.ok 0 TJ TR = false ∧ zeroTab T1 1567932444063341106511141122904197255235895296 { p54.C with n := 0 }.loc 10 (311) 513 255987215625069134577957292865 = false := by decide +kernel
/-- A zero that is `2^-59` away is no zero. -/
theorem table_needs_zero : zeroTab T1 (1567932444063341106511141122904197255235895296+2^90) p54.C.loc 10 (311) 513 255987215625069134577957292865 = false := by decide +kernel
/-- The cell next to it has another polynomial. -/
theorem table_needs_cell : zeroTab T1 1567932444063341106511141122904197255235895296 { p54.C with s := p54.C.s+1 }.loc 10 (311) 513 255987215625069134577957292865 = false := by decide +kernel

/-! ### The zones -/

theorem piece_accepted : sliceOk p0.C.loc p0.S ⟨49, 8388608, 12582912, 0, true, 0⟩ (l0.take 1) = true := by decide +kernel
/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : sliceOk p0.C.loc p0.S ⟨49, 8388608, 12582912, 0, true, 0⟩ ((l0.take 1).map fun p => { p with band := { p.band with skip := [] } }) = false := by decide +kernel
/-- The distance is not `2^10` times as large. -/
theorem needs_distance : sliceOk p0.C.loc p0.S ⟨49, 8388608, 12582912, 0, true, 0⟩ ((l0.take 1).map fun p => { p with band := { p.band with D := 2^10*p.band.D } }) = false := by
  decide +kernel
/-- Midpoints of the next binade are not midpoints here. -/
theorem needs_spacing : sliceOk p0.C.loc p0.S ⟨49, 8388608, 12582912, 0, true, 0⟩ ((l0.take 1).map fun p => { p with j := p.j+1 }) = false := by decide +kernel
/-- An error that is `2^12` times as large does not fit. -/
theorem needs_errors : sliceOk p0.C.loc ⟨p0.S.z, 2^12*p0.S.a, 2^12*p0.S.b⟩ ⟨49, 8388608, 12582912, 0, true, 0⟩ (l0.take 1) = false := by decide +kernel
/-- A range without its first zone is not covered, and a zone may not go one input beyond its cell. -/
theorem cover_needs_zones : zonesOk [847249408, 0x41000000] (zones.drop 1) 847249408 0x41000000 = false ∧
    ((zs1.take 1).any fun z => shapeOk p0.C.loc { z with hi := z.hi+1 }) = false := by decide +kernel

/-! ### Single inputs -/

/-- Only the right word is accepted: for the exact value, and for the pair of the code. -/
theorem neighbours_rejected : (∀ k < 4, (((ties.zip tieCells).drop (8*k)).take 8).all (fun p =>
      !entriesOk 1 [[p.1.getD 0 0, p.1.getD 1 0 + 1#32]] [p.2] && !entriesOk 1 [[p.1.getD 0 0, p.1.getD 1 0 - 1#32]] [p.2]) = true) ∧
    (∀ k < 4, ((ties.drop (8*k)).take 8).all (fun l => !tiesOk run parts [[l.getD 0 0, l.getD 1 0 + 1#32]] && !tiesOk run parts [[l.getD 0 0, l.getD 1 0 - 1#32]]) = true) :=
  ⟨fun k hk => match k, hk with | 0, _ => by decide +kernel | 1, _ => by decide +kernel | 2, _ => by decide +kernel | 3, _ => by decide +kernel,
    fun k hk => match k, hk with | 0, _ => by decide +kernel | 1, _ => by decide +kernel | 2, _ => by decide +kernel | 3, _ => by decide +kernel⟩
/-- The value at 8 belongs to the order 1, and it is known to about `2^-110`. -/
theorem needs_start : at8 ⟨0, 0, 7, 36, 0, 43⟩ y1at8 = false ∧ at8 ⟨1, 0, 7, 36, 0, 43⟩ (y1at8+4) = false := by decide +kernel

/-! ### From 8 on -/

/-- The slab of the first exact tie passes, and it does not pass without the list of the ties. -/
theorem needs_ties : slab true (cut 1 ds1) (share 1 0 deepFar) 1 [6] = true ∧ slab true (cut 1 ds1) (share 1 0 deep) 1 [6] = false :=
  ⟨by decide +kernel, by decide +kernel⟩
/-- Some inputs of this slab need the full check, and the code of this order is far from the values of the other. -/
theorem needs_full : slab true (cut 1 ds1) (fun _ _ => false) 1 [6] = false ∧ slab true (cut 1 ds1) (Run.deepR true true Run.CP1 Run.CQ1 0x3ec00000#32 Run.exact0) 1 [6] = false :=
  ⟨by decide +kernel, by decide +kernel⟩
/-- The exact values do not round to the neighbours of the results. -/
theorem far_neighbours_rejected : (farTies.all fun l => !Run.hardR true true Run.exact1 ((l.getD 0 0).toNat/2^23-130) (2^23+(l.getD 0 0).toNat%2^23) (l.getD 1 0 + 1#32) &&
    !Run.hardR true true Run.exact1 ((l.getD 0 0).toNat/2^23-130) (2^23+(l.getD 0 0).toNat%2^23) (l.getD 1 0 - 1#32)) = true := by decide +kernel

end AsIf.Y1
