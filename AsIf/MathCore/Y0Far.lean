import AsIf.MathCore.Y0Main
import AsIf.MathCore.Y0Slab

/-!
`y0f` from 8 on, at the inputs where the pair of the code lies exactly between two binary32 numbers. The last addition rounds to even there,
and the test of the sweeps, which asks for strict inequalities, cannot clear them.
At 0x554a89ba, no tie, the kernel form of the code (`farR`) gives up. The code itself is evaluated there, and it is right.
-/

namespace AsIf.Y0
open MathCore EFT.Lane BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- These inputs, with the results. -/
def farTies : List (List W) := [
  [0x42395bc2#32, 0x3df009d2#32], [0x46b00a27#32, 0x3b770532#32], [0x47963f28#32, 0x3ab1400e#32],
  [0x4a82651a#32, 0x395cefe6#32], [0x4e8a147a#32, 0x37bcc934#32], [0x554a89ba#32, 0xb1b4575e#32],
  [0x585453ed#32, 0xb2e0486a#32], [0x58657133#32, 0x32cd8f4e#32], [0x61386bc6#32, 0xae08b072#32],
  [0x631357f1#32, 0x2d396be2#32], [0x680d4428#32, 0x2a88d0e4#32], [0x689fcd96#32, 0xaab1c3a4#32],
  [0x68be5fcd#32, 0xaa8e5ec0#32], [0x6b6c782d#32, 0x289334f2#32], [0x6c69cb7d#32, 0x2896ed22#32],
  [0x6cfc4821#32, 0xa81c4d14#32], [0x6f21a672#32, 0xa7808236#32], [0x71e30402#32, 0xa611d4b6#32],
  [0x74129e9a#32, 0x24c70d82#32], [0x7be01539#32, 0x20ef5c60#32], [0x7d941c4c#32, 0x1fedb412#32]]

/-- The code returns these results. -/
theorem code_0 : ((farTies.drop 0).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_1 : ((farTies.drop 2).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_2 : ((farTies.drop 4).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_3 : ((farTies.drop 6).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_4 : ((farTies.drop 8).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_5 : ((farTies.drop 10).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_6 : ((farTies.drop 12).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_7 : ((farTies.drop 14).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_8 : ((farTies.drop 16).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_9 : ((farTies.drop 18).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_10 : ((farTies.drop 20).take 2).all (fun l => decide (farN true 0 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem farTies_code : ∀ l ∈ farTies, farN true 0 (l.getD 0 0) = l.getD 1 0 := by
  have h : farTies = (farTies.drop 0).take 2 ++ ((farTies.drop 2).take 2 ++ ((farTies.drop 4).take 2 ++ ((farTies.drop 6).take 2 ++ ((farTies.drop 8).take 2 ++ ((farTies.drop 10).take 2 ++ ((farTies.drop 12).take 2 ++ ((farTies.drop 14).take 2 ++ ((farTies.drop 16).take 2 ++ ((farTies.drop 18).take 2 ++ ((farTies.drop 20).take 2)))))))))) := by decide +kernel
  intro l hl
  rw [h] at hl
  simp only [List.mem_append] at hl
  rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
  · exact of_decide_eq_true (List.all_eq_true.mp code_0 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_1 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_2 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_3 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_4 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_5 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_6 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_7 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_8 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_9 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_10 l hl)
/-- The exact values round to them. -/
theorem farTies_exact : Run.hardOk true false Run.exact0 farTies := by unfold Run.hardOk; decide +kernel

/-- The inputs that the sweeps leave out. -/
def hardsFar : List (List W) := farTies ++ ASIF_HARD_Y0

/-- The check of a single input in the sweeps. -/
noncomputable abbrev deepFar : Nat → Nat → Bool := Run.deepN true 0 hardsFar

end AsIf.Y0
