import AsIf.MathCore.SoftsignPoints

/-!
The checks behind softsign reject wrong facts. Each case is one of the real computations with one
thing changed, next to the unchanged one.
-/

namespace AsIf.Softsign
open Packed Alg Grid EFT EFT.Lane MathCore
open Sweep (forceNat forceNat_eq forceMoments)

set_option Elab.async false

/-! The sweep needs each exception, and the right one. This run starts at `x = 1/2`. -/

def shortRun (skip : List Nat) : Run := ⟨126, 26, 12, 0, 40, 1987848020747, skip⟩
noncomputable def shortClear (skip : List Nat) : Bool :=
  forceMoments (moments 100 12) fun s => (shortRun skip).clear s

theorem sweep_accepts : shortClear [8524892] = true := by decide +kernel
theorem sweep_needs_exception : shortClear [] = false := by decide +kernel
theorem sweep_needs_right_exception : shortClear [8524893] = false := by decide +kernel

/-! The margin, the unit of the midpoints and the cover are checked too. -/

theorem room_accepts : (shortRun []).room = true := by decide +kernel
theorem room_needs_distance : { shortRun [] with D := 1900000000000 }.room = false := by
  decide +kernel
theorem holds_accepts : (shortRun []).holds (2^23) (2^23 + 40*2^12) = true := by decide +kernel
theorem holds_needs_blocks : (shortRun []).holds (2^23) (2^23 + 40*2^12 + 1) = false := by
  decide +kernel
theorem holds_needs_unit : { shortRun [] with h := 25 }.holds (2^23) (2^23 + 40*2^12) = false := by
  decide +kernel
theorem cover_needs_both_runs :
    covered ((runs.filter fun u => Nat.beq u.b 124).take 1) = false ∧
    covered (runs.filter fun u => Nat.beq u.b 124) = true := by decide +kernel

/-! The direct evaluation finds the inputs on which the arithmetic alone is wrong. -/

noncomputable def pointWith (f : W → W) (x : W) : Bool :=
  let b := x.toNat % 2^31 / 2^23
  let P := (2^23 + x.toNat % 2^23)*unitOf b
  forceWord (f x) fun w => between (Nat.ble (2^31) x.toNat) P (baseOf b + P) w

noncomputable def plain (x : W) : W :=
  forceWord (x &&& 0x7fffffff#32) fun a => twoSumF 0x3f800000#32 a fun d =>
    dfDivF ⟨x, 0#32⟩ d fun r => addF r.hi r.lo fun w => w

theorem table_accepts : hardWords.all (pointWith as_if_softsignf_cr) = true := by decide +kernel
theorem table_is_needed : hardWords.any (fun x => !pointWith plain x) = true := by decide +kernel
theorem table_rejects : hardWords.all (fun x =>
    !pointWith (fun x => as_if_softsignf_cr x + 1#32) x &&
    !pointWith (fun x => as_if_softsignf_cr x - 1#32) x) = true := by decide +kernel
theorem point_needs_sign :
    pointWith (fun x => as_if_softsignf_cr x ^^^ 0x80000000#32) 0x3f000000#32 = false := by
  decide +kernel

/-- One division without the correction steps is wrong on a listed input. -/
theorem point_needs_corrections : pointWith plain 0x3f02149c#32 = true ∧
    ((runs.filter fun u => Nat.beq u.b 126).all fun u => u.skip.all fun X =>
      pointWith (fun x => fdiv x (fadd 0x3f800000#32 x)) (wordOf false u.b X)) = false := by
  decide +kernel

end AsIf.Softsign
