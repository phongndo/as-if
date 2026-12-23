import AsIf.MathCore.TgammaRingN
import AsIf.MathCore.TgammaSpots

/-! The checks behind `tgammaf` reject wrong facts. Each case is a real computation with one thing changed. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 3000

namespace AsIf.Tgamma
open MathCore EFT EFT.Lane Sweep Alg BesselJ.Run

/-! ### One unit, `20 ≤ x < 21` -/

def tried : Plain := ⟨164, 11, 7, 94, false, 4, 10, 3, 12, 0, 0,
    [(192335, []), (192335, []), (192335, []), (192335, [[], [], [(0, [1957])]]), (192335, []), (192335, []), (192335, []), (192335, []), (192335, [[], [], [], [], [], [(0, [255])]]), (192335, []), (192335, [[], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [419])]]), (192335, []), (192335, []), (192335, []), (192335, []), (192335, [])]⟩

theorem tried_accepted : highOk 18 tried = true := by decide +kernel

/-- The listed inputs are really close to a midpoint. -/
theorem needs_listed : highRun (steps.take 18) 19 { tried with S := tried.S.map fun p => (p.1, []) } = false := by decide +kernel

/-- A place next to a listed one. -/
theorem needs_place : highRun (steps.take 18) 19 { tried with S := tried.S.map fun p => (p.1, p.2.map (·.map fun q => (q.1, q.2.map (· + 1)))) } = false := by
  decide +kernel

/-- A hundred times the error of the code. -/
theorem needs_margin : highRun (steps.take 18) 19 { tried with S := tried.S.map fun p => (100*p.1, p.2) } = false := by decide +kernel

/-- The values of the next unit. -/
theorem needs_unit : highRun (steps.take 19) 19 tried = false := by decide +kernel

/-- One part of 16 is missing. -/
theorem needs_parts : chain 0 [{ tried with S := tried.S.tail }] (2^19) = false := by decide +kernel

/-- The bound of one unit is not enough for the next. -/
theorem needs_error : (tried.S.all fun p => enough (leftMilli 21) p.1) = false := by decide +kernel

/-! ### The sides of a pole -/

def triedSide : Side := ⟨false, 30, 19,
  ⟨151, 10, 7, 87, true, 3, 12, 3, 8, 66, 0,
    [(1495682, [[], [], [], [], [], [], [], [], [], [], [], [], [(0, [266])]]), (593784, []), (398077, []), (353185, []), (341307, [[], [], [], [], [], [], [], [], [], [], [], [], [], [(0, [371])]]), (337088, []), (334999, []), (333893, [])]⟩,
  ⟨155, 9, 8, 89, true, 3, 12, 3, 5, 68, 0,
    [(370724, []), (371953, []), (373837, []), (376991, []), (382562, []), (392802, []), (412340, []), (450023, [])]⟩⟩

def triedMid : Side := ⟨true, 10, 20,
  ⟨161, 11, 7, 91, true, 3, 12, 3, 1, 0, 0,
    [(1339879, [[], [], [(0, [2037])], [], [], [], [], [], [(0, [780])], [], [], [], [], [], [(0, [241])]]), (437981, []), (242274, []), (197382, []), (185503, []), (181284, []), (179195, []), (178089, [])]⟩,
  ⟨136, 9, 7, 79, true, 4, 10, 3, 14, 0, 0,
    [(214921, []), (214921, []), (216149, []), (216149, []), (218034, []), (218034, []), (221188, []), (221188, []), (226758, []), (226758, []), (236998, []), (236998, []), (256536, [[], [], [], [], [(0, [357])]]), (256536, []), (294219, []), (294219, [])]⟩⟩

theorem sides_accepted : (farOk triedSide && midOk triedMid) = true := by decide +kernel

/-- `h` with other lists for the outer half. -/
def withFar (h : Side) (f : Nat × List Skips → Nat × List Skips) : Side := { h with far := { h.far with S := h.far.S.map f } }
def withMid (h : Side) (f : Nat × List Skips → Nat × List Skips) : Side := { h with mid := { h.mid with S := h.mid.S.map f } }

theorem far_needs_listed : (withFar triedSide fun p => (p.1, [])).runFar = false := by decide +kernel
theorem mid_needs_listed : (withMid triedMid fun p => (p.1, [])).runMid = false := by decide +kernel
theorem far_needs_place : (withFar triedSide fun p => (p.1, p.2.map (·.map fun q => (q.1, q.2.map (· + 1))))).runFar = false := by decide +kernel
theorem mid_needs_place : (withMid triedMid fun p => (p.1, p.2.map (·.map fun q => (q.1, q.2.map (· + 1))))).runMid = false := by decide +kernel

/-- The other side of the pole. -/
theorem far_needs_side : Side.runFar { triedSide with neg := true } = false := by decide +kernel

/-- A thousand times the error of the code. -/
theorem far_needs_margin : (withFar triedSide fun p => (1000*p.1, p.2)).runFar = false := by decide +kernel

/-! ### The rings -/

theorem ring_needs_listed : ringsRun true (ringSides true 41) 16 [{ ringN.getD 4 noRing with S := [] }] = false := by decide +kernel

/-- `2^T/M` with a smaller error than it has. -/
theorem ring_needs_error : ringsRun true (ringSides true 41) 16 [{ ringN.getD 4 noRing with E := 170 }] = false := by decide +kernel

/-- The list of the next ring. -/
theorem ring_needs_place : ringsRun true (ringSides true 41) 16 [{ ringN.getD 4 noRing with S := (ringN.getD 3 noRing).S }] = false := by decide +kernel

/-! ### Small arguments -/

theorem polar_needs_listed : polar 10 9664726019 3 (binades 7 5) 16 0 [] = false := by decide +kernel

/-- The list of another block. -/
theorem polar_needs_block : polar 10 9664726019 3 (binades 7 5) 16 16 [[], [], [(5, [38805]), (7, [55371])], [], [(1, [56871])], [(5, [3194]), (6, [60259]), (7, [37248]), (9, [2850, 12812])], [], [(1, [58146]), (2, [25114])], [], [(2, [37902])], [(6, [23403])], [], [(4, [58244]), (7, [27275])], [(9, [21804])], [(4, [23227]), (6, [39471])]] = false := by decide +kernel

/-! ### The table -/

/-- `pointOk` without the table. -/
noncomputable def bareOk (s : Spot) : Bool :=
  s.fits && forceWord s.word fun x => wordK x fun v ve =>
      cond (Nat.blt (x.toNat % 2^31) 0x32800000) (smallF x fun y => wordK y fun w _ => pairOk s w 0)
      (cond (Nat.blt x.toNat (2^31)) (cond (Nat.blt x.toNat 0x3f000000) (nearPlusK v ve fun h l _ => pairOk s (h+l) 0)
          (posK v 0 ve fun h l _ m => scaledOk s h l (-(64*m : Nat))))
        (cond (Nat.blt x.toNat 0xbf000000) (nearMinusK v ve fun h l _ => pairOk s (h+l) 0)
          (forceInt (v + (s.k:Int)*2^149) fun m => minusK v ve s.k m fun h l _ m => scaledOk s h l (64*m : Nat))))

/-- Thirty of the 32 inputs of the table need it, all but numbers 4 and 26. -/
theorem table_needed : (hardSpots.map fun s => bareOk s) = (List.range 32).map fun i => Nat.beq i 4 || Nat.beq i 26 := by decide +kernel

/-- The test itself is not the reason: it passes on the numbers `-k - 1/2`. -/
theorem bare_accepts : (List.range 42).all (fun k => bareOk ⟨0, true, k, 1, 1⟩) = true := by decide +kernel

/-- A result of the table one unit in the last place off. -/
theorem table_needs_word : (hardSpots.all fun s => pairOk s (val (as_if_tgammaf_cr s.word)) 0 && !pairOk s (val (as_if_tgammaf_cr s.word + 1#32)) 0 &&
    !pairOk s (val (as_if_tgammaf_cr s.word - 1#32)) 0) = true := by decide +kernel

end AsIf.Tgamma
