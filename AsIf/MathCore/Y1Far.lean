import AsIf.MathCore.Y1Main
import AsIf.MathCore.Y0Slab

/-!
`y1f` from 8 on, at the inputs where the pair of the code lies exactly between two binary32 numbers. The last addition rounds to even there,
and the test of the sweeps, which asks for strict inequalities, cannot clear them.
-/

namespace AsIf.Y1
open MathCore EFT.Lane BesselJ

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

/-- These inputs, with the results. -/
def farTies : List (List W) := [
  [0x419be346#32, 0xbe379f68#32], [0x41d3cb7b#32, 0xbe05b0c8#32], [0x4556728e#32, 0xbc5884b0#32],
  [0x45774f97#32, 0x3bfa80b2#32], [0x48f7691b#32, 0xb9f266b6#32], [0x4b893408#32, 0x3932e30a#32],
  [0x4da02438#32, 0xb828c6ac#32], [0x4dcdd559#32, 0xb8197be8#32], [0x4fe2ae50#32, 0xb5fc4122#32],
  [0x515315d8#32, 0xb4ff954c#32], [0x53b2dba5#32, 0x34f9276e#32], [0x555cc615#32, 0x3383729e#32],
  [0x57210239#32, 0xb33925da#32], [0x5d14182a#32, 0x2f864326#32], [0x5d2e0a62#32, 0xb045e752#32],
  [0x5d4bafc1#32, 0xafab966a#32], [0x5f97191d#32, 0x2ee2d464#32], [0x60646f74#32, 0x2dee3898#32],
  [0x666b2751#32, 0xab8b4d2a#32], [0x6b90f07e#32, 0xa92db9ee#32], [0x6caf5b18#32, 0xa7fd68c4#32],
  [0x6e6abe8c#32, 0xa6ca383e#32], [0x6ff5ad1f#32, 0x26ed40c4#32], [0x70cb4276#32, 0x2686ff1c#32],
  [0x714b698a#32, 0x23140da8#32], [0x72f1510a#32, 0xa48a47e6#32], [0x74c88c16#32, 0x220eefd2#32],
  [0x7546f801#32, 0x24582fe6#32], [0x7679269c#32, 0xa2f4018e#32], [0x7911c337#32, 0xa1b3bea0#32],
  [0x7dddfe05#32, 0x1f392136#32], [0x7f141a40#32, 0x1eda14de#32]]

/-- The code returns these results. -/
theorem code_0 : ((farTies.drop 0).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_1 : ((farTies.drop 2).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_2 : ((farTies.drop 4).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_3 : ((farTies.drop 6).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_4 : ((farTies.drop 8).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_5 : ((farTies.drop 10).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_6 : ((farTies.drop 12).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_7 : ((farTies.drop 14).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_8 : ((farTies.drop 16).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_9 : ((farTies.drop 18).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_10 : ((farTies.drop 20).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_11 : ((farTies.drop 22).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_12 : ((farTies.drop 24).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_13 : ((farTies.drop 26).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_14 : ((farTies.drop 28).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem code_15 : ((farTies.drop 30).take 2).all (fun l => decide (farN true 1 (l.getD 0 0) = l.getD 1 0)) = true := by decide +kernel
theorem farTies_code : ∀ l ∈ farTies, farN true 1 (l.getD 0 0) = l.getD 1 0 := by
  have h : farTies = (farTies.drop 0).take 2 ++ ((farTies.drop 2).take 2 ++ ((farTies.drop 4).take 2 ++ ((farTies.drop 6).take 2 ++ ((farTies.drop 8).take 2 ++ ((farTies.drop 10).take 2 ++ ((farTies.drop 12).take 2 ++ ((farTies.drop 14).take 2 ++ ((farTies.drop 16).take 2 ++ ((farTies.drop 18).take 2 ++ ((farTies.drop 20).take 2 ++ ((farTies.drop 22).take 2 ++ ((farTies.drop 24).take 2 ++ ((farTies.drop 26).take 2 ++ ((farTies.drop 28).take 2 ++ ((farTies.drop 30).take 2))))))))))))))) := by decide +kernel
  intro l hl
  rw [h] at hl
  simp only [List.mem_append] at hl
  rcases hl with hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl | hl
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
  · exact of_decide_eq_true (List.all_eq_true.mp code_11 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_12 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_13 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_14 l hl)
  · exact of_decide_eq_true (List.all_eq_true.mp code_15 l hl)
/-- The exact values round to them. -/
theorem farTies_exact : Run.hardOk true true Run.exact1 farTies := by unfold Run.hardOk; decide +kernel

/-- The inputs that the sweeps leave out. -/
def hardsFar : List (List W) := farTies ++ ASIF_HARD_Y1

/-- The check of a single input in the sweeps. -/
noncomputable abbrev deepFar : Nat → Nat → Bool := Run.deepN true 1 hardsFar

end AsIf.Y1
