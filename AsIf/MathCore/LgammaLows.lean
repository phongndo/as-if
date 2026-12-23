import AsIf.MathCore.LgammaWalks

/-! The listed inputs below `2^-125`, one run each. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (withLog)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

theorem low_run0 : (forceWord (at1 (lows.getD 0 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 0 []) 1#32) = true := by decide +kernel
theorem low_run1 : (forceWord (at1 (lows.getD 1 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 1 []) 1#32) = true := by decide +kernel
theorem low_run2 : (forceWord (at1 (lows.getD 2 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 2 []) 1#32) = true := by decide +kernel
theorem low_run3 : (forceWord (at1 (lows.getD 3 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 3 []) 1#32) = true := by decide +kernel
theorem low_run4 : (forceWord (at1 (lows.getD 4 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 4 []) 1#32) = true := by decide +kernel
theorem low_run5 : (forceWord (at1 (lows.getD 5 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 5 []) 1#32) = true := by decide +kernel
theorem low_run6 : (forceWord (at1 (lows.getD 6 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 6 []) 1#32) = true := by decide +kernel
theorem low_run7 : (forceWord (at1 (lows.getD 7 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 7 []) 1#32) = true := by decide +kernel
theorem low_run8 : (forceWord (at1 (lows.getD 8 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 8 []) 1#32) = true := by decide +kernel
theorem low_run9 : (forceWord (at1 (lows.getD 9 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 9 []) 1#32) = true := by decide +kernel
theorem low_run10 : (forceWord (at1 (lows.getD 10 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 10 []) 1#32) = true := by decide +kernel
theorem low_run11 : (forceWord (at1 (lows.getD 11 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 11 []) 1#32) = true := by decide +kernel
theorem low_run12 : (forceWord (at1 (lows.getD 12 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 12 []) 1#32) = true := by decide +kernel
theorem low_run13 : (forceWord (at1 (lows.getD 13 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 13 []) 1#32) = true := by decide +kernel
theorem low_run14 : (forceWord (at1 (lows.getD 14 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 14 []) 1#32) = true := by decide +kernel
theorem low_run15 : (forceWord (at1 (lows.getD 15 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 15 []) 1#32) = true := by decide +kernel
theorem low_run16 : (forceWord (at1 (lows.getD 16 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 16 []) 1#32) = true := by decide +kernel
theorem low_run17 : (forceWord (at1 (lows.getD 17 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 17 []) 1#32) = true := by decide +kernel
theorem low_run18 : (forceWord (at1 (lows.getD 18 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 18 []) 1#32) = true := by decide +kernel
theorem low_run19 : (forceWord (at1 (lows.getD 19 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 19 []) 1#32) = true := by decide +kernel
theorem low_run20 : (forceWord (at1 (lows.getD 20 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 20 []) 1#32) = true := by decide +kernel
theorem low_run21 : (forceWord (at1 (lows.getD 21 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 21 []) 1#32) = true := by decide +kernel
theorem low_run22 : (forceWord (at1 (lows.getD 22 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 22 []) 1#32) = true := by decide +kernel
theorem low_run23 : (forceWord (at1 (lows.getD 23 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 23 []) 1#32) = true := by decide +kernel
theorem low_run24 : (forceWord (at1 (lows.getD 24 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 24 []) 1#32) = true := by decide +kernel
theorem low_run25 : (forceWord (at1 (lows.getD 25 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 25 []) 1#32) = true := by decide +kernel
theorem low_run26 : (forceWord (at1 (lows.getD 26 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 26 []) 1#32) = true := by decide +kernel
theorem low_run27 : (forceWord (at1 (lows.getD 27 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 27 []) 1#32) = true := by decide +kernel
theorem low_run28 : (forceWord (at1 (lows.getD 28 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 28 []) 1#32) = true := by decide +kernel
theorem low_run29 : (forceWord (at1 (lows.getD 29 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 29 []) 1#32) = true := by decide +kernel
theorem low_run30 : (forceWord (at1 (lows.getD 30 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 30 []) 1#32) = true := by decide +kernel
theorem low_run31 : (forceWord (at1 (lows.getD 31 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 31 []) 1#32) = true := by decide +kernel
theorem low_run32 : (forceWord (at1 (lows.getD 32 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 32 []) 1#32) = true := by decide +kernel
theorem low_run33 : (forceWord (at1 (lows.getD 33 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 33 []) 1#32) = true := by decide +kernel
theorem low_run34 : (forceWord (at1 (lows.getD 34 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 34 []) 1#32) = true := by decide +kernel
theorem low_run35 : (forceWord (at1 (lows.getD 35 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 35 []) 1#32) = true := by decide +kernel
theorem low_run36 : (forceWord (at1 (lows.getD 36 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 36 []) 1#32) = true := by decide +kernel
theorem low_run37 : (forceWord (at1 (lows.getD 37 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 37 []) 1#32) = true := by decide +kernel
theorem low_run38 : (forceWord (at1 (lows.getD 38 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 38 []) 1#32) = true := by decide +kernel
theorem low_run39 : (forceWord (at1 (lows.getD 39 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 39 []) 1#32) = true := by decide +kernel
theorem low_run40 : (forceWord (at1 (lows.getD 40 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 40 []) 1#32) = true := by decide +kernel
theorem low_run41 : (forceWord (at1 (lows.getD 41 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 41 []) 1#32) = true := by decide +kernel
theorem low_run42 : (forceWord (at1 (lows.getD 42 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 42 []) 1#32) = true := by decide +kernel
theorem low_run43 : (forceWord (at1 (lows.getD 43 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 43 []) 1#32) = true := by decide +kernel
theorem low_run44 : (forceWord (at1 (lows.getD 44 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 44 []) 1#32) = true := by decide +kernel
theorem low_run45 : (forceWord (at1 (lows.getD 45 []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD 45 []) 1#32) = true := by decide +kernel

theorem low_run : ∀ i < 46, (forceWord (at1 (lows.getD i []) 0#32) fun x => as_if_lgammaf_cr x == at1 (lows.getD i []) 1#32) = true
  | 0, _ => low_run0
  | 1, _ => low_run1
  | 2, _ => low_run2
  | 3, _ => low_run3
  | 4, _ => low_run4
  | 5, _ => low_run5
  | 6, _ => low_run6
  | 7, _ => low_run7
  | 8, _ => low_run8
  | 9, _ => low_run9
  | 10, _ => low_run10
  | 11, _ => low_run11
  | 12, _ => low_run12
  | 13, _ => low_run13
  | 14, _ => low_run14
  | 15, _ => low_run15
  | 16, _ => low_run16
  | 17, _ => low_run17
  | 18, _ => low_run18
  | 19, _ => low_run19
  | 20, _ => low_run20
  | 21, _ => low_run21
  | 22, _ => low_run22
  | 23, _ => low_run23
  | 24, _ => low_run24
  | 25, _ => low_run25
  | 26, _ => low_run26
  | 27, _ => low_run27
  | 28, _ => low_run28
  | 29, _ => low_run29
  | 30, _ => low_run30
  | 31, _ => low_run31
  | 32, _ => low_run32
  | 33, _ => low_run33
  | 34, _ => low_run34
  | 35, _ => low_run35
  | 36, _ => low_run36
  | 37, _ => low_run37
  | 38, _ => low_run38
  | 39, _ => low_run39
  | 40, _ => low_run40
  | 41, _ => low_run41
  | 42, _ => low_run42
  | 43, _ => low_run43
  | 44, _ => low_run44
  | 45, _ => low_run45
  | _+46, h => absurd h (by omega)

theorem low_value : (withLog 120 fun L => lows.all fun l => forceWord (at1 l 0#32) fun x => forceInt (val (at1 l 1#32)) fun p =>
    smallTest 120 L (decide (val x < 0)) x p) = true := by decide +kernel

end AsIf.Lgamma
