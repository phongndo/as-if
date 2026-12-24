import Lean

/-!
The simp sets for statements about machine code, and an option of `machine_goal`. They are in a file
of their own because a simp set can be used only in files that import its declaration.
-/

/-- Rewrites from the idioms of machine code to those of `AsIf.Math64.Source`. -/
register_simp_attr machine_simp

/-- Rewrites from words of 128 bits to pairs of words of 64 bits, for the side of the C source. -/
register_simp_attr machine_wide

/-- A normal form for the signs and the order of operands of floating-point operations. -/
register_simp_attr machine_float

/-- The order of the operands of `+`, `*`, `&&&`, `|||` and `^^^`. -/
register_simp_attr machine_ac

/-- `machine_goal` gives each step to the kernel on its own, to find one that fails. -/
register_option machine.steps : Bool := {
  defValue := false
  descr := "check each step of machine_goal on its own"
}

/-- `machine_goal` names no shift by a variable amount and no amount, so that the rules for shifts of
128 bits see all their parts. -/
register_option machine.pairs : Bool := {
  defValue := false
  descr := "keep the parts of shifts of 128 bits together in machine_goal"
}
