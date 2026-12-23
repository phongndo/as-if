import AsIf.MathCore.CloglogTable

/-! Each range of the inputs of `cloglogf` is needed: without it the ranges do not cover the domain. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Grid Sigmoid1

set_option maxRecDepth 100000
set_option Elab.async false

/-- Without any of the ranges `a`, ..., `a+n-1` the others leave a gap. -/
def needed (a n : Nat) : Bool := (List.range n).all fun i => !coverOk (spansOf (directs.eraseIdx (a+i)) closes) false 0x3e800000 0x3f800000

theorem needed_join {a n m : Nat} (h : needed a n = true) (k : needed (a+n) m = true) : needed a (n+m) = true := by
  unfold needed at *
  rw [List.all_eq_true] at *
  intro i hi
  by_cases c : i < n
  · exact h i (List.mem_range.mpr c)
  · have := k (i-n) (List.mem_range.mpr (by have := List.mem_range.mp hi; omega))
    rwa [show a+n+(i-n) = a+i by omega] at this

theorem needed_0 : needed 0 40 = true := by decide +kernel
theorem needed_1 : needed 40 40 = true := by decide +kernel
theorem needed_2 : needed 80 40 = true := by decide +kernel
theorem needed_3 : needed 120 40 = true := by decide +kernel
theorem needed_4 : needed 160 40 = true := by decide +kernel
theorem needed_5 : needed 200 18 = true := by decide +kernel
theorem needed_01 : needed 0 80 = true := needed_join (n := 40) (m := 40) needed_0 needed_1
theorem needed_02 : needed 0 120 = true := needed_join (n := 80) (m := 40) needed_01 needed_2
theorem needed_03 : needed 0 160 = true := needed_join (n := 120) (m := 40) needed_02 needed_3
theorem needed_04 : needed 0 200 = true := needed_join (n := 160) (m := 40) needed_03 needed_4
theorem needed_05 : needed 0 218 = true := needed_join (n := 200) (m := 18) needed_04 needed_5
theorem range_count : directs.length = 218 := by decide +kernel

/-- No range may be missing. -/
theorem every_range_is_needed : needed 0 directs.length = true := by rw [range_count]; exact needed_05

end AsIf.Cloglog
