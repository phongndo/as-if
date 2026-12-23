import AsIf.MathCore.LgammaPoint

/-! The entries of the table of `lgammaf` against the constant model. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling
open AsIf.Digamma (withLog)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The entries from `3*i` to `3*i + 2` are right. 12 steps of the recurrence suffice. -/
noncomputable def entries (i : Nat) : Bool := withLog 120 fun L => ((ASIF_HARD_LGAMMA.drop (3*i)).take 3).all fun l =>
  forceWord (at1 l 0#32) fun x => forceWord (at1 l 1#32) fun y => forceInt (val y) fun p =>
  cond (decide (val x < 0)) (negTest 120 L 12 x p) (posTest 120 L 12 x p)

theorem entries0 : entries 0 = true := by decide +kernel
theorem entries1 : entries 1 = true := by decide +kernel
theorem entries2 : entries 2 = true := by decide +kernel
theorem entries3 : entries 3 = true := by decide +kernel
theorem entries4 : entries 4 = true := by decide +kernel
theorem entries5 : entries 5 = true := by decide +kernel
theorem entries6 : entries 6 = true := by decide +kernel
theorem entries7 : entries 7 = true := by decide +kernel
theorem entries8 : entries 8 = true := by decide +kernel
theorem entries9 : entries 9 = true := by decide +kernel
theorem entries10 : entries 10 = true := by decide +kernel
theorem entries11 : entries 11 = true := by decide +kernel
theorem entries12 : entries 12 = true := by decide +kernel
theorem entries13 : entries 13 = true := by decide +kernel
theorem entries14 : entries 14 = true := by decide +kernel
theorem entries15 : entries 15 = true := by decide +kernel
theorem entries16 : entries 16 = true := by decide +kernel
theorem entries17 : entries 17 = true := by decide +kernel
theorem entries18 : entries 18 = true := by decide +kernel
theorem entries19 : entries 19 = true := by decide +kernel
theorem entries20 : entries 20 = true := by decide +kernel
theorem entries21 : entries 21 = true := by decide +kernel
theorem entries22 : entries 22 = true := by decide +kernel
theorem entries23 : entries 23 = true := by decide +kernel
theorem entries24 : entries 24 = true := by decide +kernel
theorem entries25 : entries 25 = true := by decide +kernel
theorem entries26 : entries 26 = true := by decide +kernel
theorem entries27 : entries 27 = true := by decide +kernel
theorem entries28 : entries 28 = true := by decide +kernel
theorem entries29 : entries 29 = true := by decide +kernel
theorem entries30 : entries 30 = true := by decide +kernel
theorem entries31 : entries 31 = true := by decide +kernel
theorem entries32 : entries 32 = true := by decide +kernel
theorem entries33 : entries 33 = true := by decide +kernel
theorem entries34 : entries 34 = true := by decide +kernel

theorem table_right : ∀ i < 35, entries i = true
  | 0, _ => entries0
  | 1, _ => entries1
  | 2, _ => entries2
  | 3, _ => entries3
  | 4, _ => entries4
  | 5, _ => entries5
  | 6, _ => entries6
  | 7, _ => entries7
  | 8, _ => entries8
  | 9, _ => entries9
  | 10, _ => entries10
  | 11, _ => entries11
  | 12, _ => entries12
  | 13, _ => entries13
  | 14, _ => entries14
  | 15, _ => entries15
  | 16, _ => entries16
  | 17, _ => entries17
  | 18, _ => entries18
  | 19, _ => entries19
  | 20, _ => entries20
  | 21, _ => entries21
  | 22, _ => entries22
  | 23, _ => entries23
  | 24, _ => entries24
  | 25, _ => entries25
  | 26, _ => entries26
  | 27, _ => entries27
  | 28, _ => entries28
  | 29, _ => entries29
  | 30, _ => entries30
  | 31, _ => entries31
  | 32, _ => entries32
  | 33, _ => entries33
  | 34, _ => entries34
  | _+35, h => absurd h (by omega)

end AsIf.Lgamma
