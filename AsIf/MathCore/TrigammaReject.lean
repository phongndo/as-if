import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-!
The checks behind `trigammaf` reject wrong facts. Each case is one of the real computations with one thing changed, next to the
unchanged one. A script wrote this file.
-/

namespace AsIf.Trigamma
open AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Sweep AsIf.BesselJ.Run
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

/-! A sweep needs each listed input, and the list belongs to the margin. -/

theorem right_accepts : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 9) 5 (unitN 64) (unitS 64) (2^23) 19 14 14 [(0, 14)] []
  [([], [(28692, 1070694653, 30), (77093, 1070580248, 27), (91967, 1070545445, 26), (160251, 1070387757, 22)])] 0 1 = true :=
  by decide +kernel

theorem right_needs_its_inputs : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 48⟩ (above 90 14 9) 5 (unitN 64) (unitS 64) (2^23) 19 14 14 [(0,
  14)] [] [([], [])] 0 1 = false :=
  by decide +kernel

/-- The list belongs to the margin. -/
theorem right_needs_its_margin : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 354, byValue 4000⟩ (above 90 14 9) 5 (unitN 64) (unitS 64) (2^23) 19 14 14
  [(0, 14)] [] [([], [(28692, 1070694653, 30), (77093, 1070580248, 27), (91967, 1070545445, 26), (160251, 1070387757, 22)])] 0 1 = false :=
  by decide +kernel

theorem strip_accepts : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 382, byValue 190⟩ (below 90 14 10) 5 (unitN 50) (unitS 50) (2^23) 19 14 14 [(0, 13),
  (0, 14)] [] [([(10, .cols .cell .cell)], [(14946, 1300174616, 31), (102621, 1299831168, 25), (130164, 1299725457, 24), (219575, 1299389260, 18),
  (273010, 1299193288, 15), (300373, 1299094332, 13), (334660, 1298971648, 11), (347740, 1298925226, 10), (367574, 1298855230, 9), (373578,
  1298834136, 9), (375942, 1298825841, 9), (402249, 1298733996, 7), (403015, 1298731333, 7), (435183, 1298620168, 5), (435985, 1298617412, 5),
  (461987, 1298528464, 3)])] 0 1 = true :=
  by decide +kernel

theorem strip_needs_its_inputs : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 382, byValue 190⟩ (below 90 14 10) 5 (unitN 50) (unitS 50) (2^23) 19 14 14
  [(0, 13), (0, 14)] [] [([(10, .cols .cell .cell)], [])] 0 1 = false :=
  by decide +kernel

/-- The list belongs to the margin. -/
theorem strip_needs_its_margin : Lgamma.strip ⟨90, 252, 142, 82, 5, 23, 382, byValue 4000⟩ (below 90 14 10) 5 (unitN 50) (unitS 50) (2^23) 19 14 14
  [(0, 13), (0, 14)] [] [([(10, .cols .cell .cell)], [(14946, 1300174616, 31), (102621, 1299831168, 25), (130164, 1299725457, 24), (219575,
  1299389260, 18), (273010, 1299193288, 15), (300373, 1299094332, 13), (334660, 1298971648, 11), (347740, 1298925226, 10), (367574, 1298855230, 9),
  (373578, 1298834136, 9), (375942, 1298825841, 9), (402249, 1298733996, 7), (403015, 1298731333, 7), (435183, 1298620168, 5), (435985, 1298617412,
  5), (461987, 1298528464, 3)])] 0 1 = false :=
  by decide +kernel

theorem slice_accepts : slices ⟨90, 198, 297, 159, 8, 3, 328, byLoss 113⟩ (poles 90 7) (bulk 90 22 10) (slow 90 11 0) 8 0 7 8 524280 16 1048576 1 2 4
  [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0)] [(0, 3)] [] [([(1,
  .rows (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell .cell)) (.rows
  (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) .cell) .cell)) .cell) .cell)
  .cell))) .cell) .cell)], [(3770395, 1094255074, 0), (3770403, 1094255074, 0), (3770411, 1094255074, 0), (3770419, 1094255074, 0), (3770427,
  1094255074, 0), (3770435, 1094255074, 0), (3770443, 1094255074, 0), (3770451, 1094255074, 0), (3770459, 1094255074, 0), (3770467, 1094255074, 0),
  (3770475, 1094255075, 0), (3770483, 1094255075, 0), (3770491, 1094255075, 0), (3770499, 1094255075, 0), (3770507, 1094255075, 0), (3770515,
  1094255075, 0), (3770523, 1094255075, 0), (3770531, 1094255075, 0), (3770539, 1094255075, 0), (3770547, 1094255075, 0), (3770555, 1094255075, 0)])]
  7 8 = true :=
  by decide +kernel

theorem slice_needs_its_inputs : slices ⟨90, 198, 297, 159, 8, 3, 328, byLoss 113⟩ (poles 90 7) (bulk 90 22 10) (slow 90 11 0) 8 0 7 8 524280 16
  1048576 1 2 4 [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0)] [(0,
  3)] [] [([(1, .rows (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell
  .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) .cell) .cell)) .cell)
  .cell) .cell))) .cell) .cell)], [])] 7 8 = false :=
  by decide +kernel

/-- The list belongs to the margin. -/
theorem slice_needs_its_margin : slices ⟨90, 198, 297, 159, 8, 3, 328, byLoss 4000⟩ (poles 90 7) (bulk 90 22 10) (slow 90 11 0) 8 0 7 8 524280 16
  1048576 1 2 4 [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0)] [(0,
  3)] [] [([(1, .rows (.rows (.rows .cell (.rows .cell (.rows (.rows (.rows (.rows .cell (.rows (.rows (.rows (.rows (.rows (.rows .cell (.rows .cell
  .cell)) (.rows (.rows .cell .cell) (.rows .cell .cell))) (.rows (.rows (.rows .cell .cell) (.rows .cell .cell)) .cell)) .cell) .cell) .cell)) .cell)
  .cell) .cell))) .cell) .cell)], [(3770395, 1094255074, 0), (3770403, 1094255074, 0), (3770411, 1094255074, 0), (3770419, 1094255074, 0), (3770427,
  1094255074, 0), (3770435, 1094255074, 0), (3770443, 1094255074, 0), (3770451, 1094255074, 0), (3770459, 1094255074, 0), (3770467, 1094255074, 0),
  (3770475, 1094255075, 0), (3770483, 1094255075, 0), (3770491, 1094255075, 0), (3770499, 1094255075, 0), (3770507, 1094255075, 0), (3770515,
  1094255075, 0), (3770523, 1094255075, 0), (3770531, 1094255075, 0), (3770539, 1094255075, 0), (3770547, 1094255075, 0), (3770555, 1094255075, 0)])]
  7 8 = false :=
  by decide +kernel

/-! The result of a listed input: the neighbours are rejected. -/

theorem codes_are_exact0 : ((List.range 5).map fun d => codesOn false 64 0 0 1 [([], [(160251, 1070387757 - 2 + d, 0)])]) = [false, false, true,
  false, false] :=
  by decide +kernel

theorem codes_are_exact1 : ((List.range 5).map fun d => codesOn true 50 0 0 1 [([], [(461987, 1298528464 - 2 + d, 0)])]) = [false, false, true, false,
  false] :=
  by decide +kernel

theorem codes_are_exact2 : ((List.range 5).map fun d => codesOn true 84 0 0 1 [([], [(3770555, 1094255075 - 2 + d, 0)])]) = [false, false, true,
  false, false] :=
  by decide +kernel

/-! The table: no entry may be off by one, and the arithmetic alone is wrong on every entry. -/

theorem table_is_exact : (ASIF_HARD_TRIGAMMA.all fun l => forceWord (at1 l 0#32) fun x => [at1 l 1#32 + 1#32, at1 l 1#32 - 1#32].all fun y =>
    wordK y fun p _ => !cond (decide (val x < 0)) (negTest x p) (posTest x p)) = true := by decide +kernel

theorem table_is_needed : ((hardWords.filter fun x => Nat.ble 0x34800000 (x.toNat % 2^31) && runK (decide (2^31 ≤ x.toNat)) x (codeIs (as_if_trigammaf_cr x).toNat)).length,
    (hardWords.filter fun x => Nat.ble 0x34800000 (x.toNat % 2^31)).length) = (0, 55) := by decide +kernel

/-- A pole has no value. -/
theorem pole_is_rejected : (leftK 0xc0000000#32 (negTest 0xc0000000#32)) = false := by decide +kernel

end AsIf.Trigamma
