import AsIf.Machine.Math32.Cases

/-!
`a - (b - c)` and `a + (c - b)` are the same number if `a` is not `-0`. Clang writes the second for
the first where it knows this. `notMinus?` of Float.lean sees it from the form of `a`. The rules
here also take the values that `a` can have on this path: `x * x / 2` is above 0 if `x` is not
small.
-/

namespace AsIf.Machine.Signs

open AsIf.MathCore

/-! ### Two signs that cancel at an operand. AArch64 has instructions with either sign. -/

section
variable (a b x y : W)
theorem see32_fneg_fnmul : see32 (fneg (fnmul a b)) = see32 (fmul a b) := by
  rw [see32_neg, show see32 (fnmul a b) = _ from see32_fmul_fneg a b, ← see32_neg, fneg_fneg]
theorem fmaf_signs : fmaf x y (fneg (fnmul a b)) = fmaf x y (fmul a b) :=
  (fmaf_see32 x y (see32_fneg_fnmul a b)).2.2
theorem fnmaf_signs : fnmaf x y (fneg (fnmul a b)) = fnmaf x y (fmul a b) :=
  (fmaf_see32 (fneg x) y (see32_fneg_fnmul a b)).2.2
theorem fsub_signs : fsub x (fnmul a b) = fadd x (fmul a b) :=
  (fadd_see32 x (see32_fneg_fnmul a b)).2
end

/-- x86-64 writes a condition to the low byte of a register that had another condition. -/
theorem bit_upper (p : Bool) : bit64 p &&& 0xffffffffffffff00#64 = 0#64 := by cases p <;> rfl

/-- The sign of a word that has none, with a subtraction. -/
theorem sign_or {s : W} (h : Span.Is s [(0, 0x7fffffff)]) :
    s - 0x80000000#32 = s ||| 0x80000000#32 := by
  have b := (Word32.within_iff.mp h).2
  have o : (s ||| 0x80000000#32).toNat = 2^31 * 1 + s.toNat := by
    rw [BitVec.or_comm, BitVec.toNat_or]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 31) (by omega) 1).symm
  apply BitVec.eq_of_toNat_eq
  rw [o, BitVec.toNat_sub, show (0x80000000#32).toNat = 2^31 from rfl]
  omega

open Lean Meta Simproc Cases

theorem ne_of_test {a b : W} (h : (a == b) = false) : a ≠ b := beq_eq_false_iff_ne.mp h

theorem minus_constant (a b : W) (h : fneg b ≠ 0x80000000#32) : fsub a b ≠ 0x80000000#32 :=
  not_minus_right a (fneg b) h

/-- A proof of `e ≠ -0`, from the form of `e` or from its values on this path. -/
partial def notMinus (e : Expr) : MetaM (Option Expr) := do
  if let some h ← notMinus? e then return some h
  match e.getAppFnArgs with
  | (``MathCore.fadd, #[a, b]) => do
    if let some h ← notMinus a then return some (mkApp3 (mkConst ``not_minus_left) a b h)
    let some h ← notMinus b | return none
    return some (mkApp3 (mkConst ``not_minus_right) a b h)
  | (``MathCore.fsub, #[a, b]) => do
    if let some h ← notMinus a then return some (mkApp3 (mkConst ``not_minus_sub) a b h)
    let some n := lit? b | return none
    if n = 0 then return none
    let h ← mkDecideProof (← mkAppM ``Ne #[mkApp (mkConst ``MathCore.fneg) b, toExpr
      (0x80000000#32)])
    return some (mkApp3 (mkConst ``minus_constant) a b h)
  | _ =>
    if e.hasLooseBVars || (lit? e).isSome then return none
    let some (false, h) ← ask (← mkAppM ``BEq.beq #[e, toExpr (0x80000000#32)]) | return none
    return some (← mkAppM ``ne_of_test #[h])

/-- As `flipFadd`. -/
simproc_decl flipAdd (fadd _ _) := fun e => do
  let #[x, y] := e.getAppArgs | return .continue
  let try' (thm : Name) (a t : Expr) : SimpM Simp.Step := do
    let (``MathCore.fsub, #[b, c]) := t.getAppFnArgs | return .continue
    let some n ← notMinus a | return .continue
    let h := mkAppN (mkConst thm) #[a, b, c, n]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  let first := try' ``fadd_fsub x y
  let second := try' ``fadd_fsub_left y x
  let (first, second) := if ← after32 x y then (second, first) else (first, second)
  match ← first with
  | .continue _ => second
  | r => return r

def sub (a b : Expr) : Expr := mkApp2 (mkConst ``MathCore.fsub) a b

/-- `c - d` in the form that the rules give it in the end, for `c` and `d` that have their form. -/
partial def normal (c d : Expr) : MetaM Expr := do
  let (``MathCore.fsub, #[p, q]) := c.getAppFnArgs | return sub c d
  if let some n := lit? d then
    return sub (toExpr (BitVec.ofNat 32 ((n + 2^31) % 2^32))) (← normal q p)
  let (``MathCore.fsub, #[s, r]) := d.getAppFnArgs | return sub c d
  let z ← normal r s
  if (← after32 c z) && (← notMinus c).isSome && (← notMinus (sub r s)).isSome then
    return sub z (← normal q p)
  return sub c d

/-- `(a - b) - (d - c)` or `(c - d) - (b - a)`, whichever comes first in the end. An order of the
raw terms would lead back to the first one. -/
simproc_decl flipSub (fsub _ _) := fun e => do
  let #[x, y] := e.getAppArgs | return .continue
  let (``MathCore.fsub, #[a, b]) := x.getAppFnArgs | return .continue
  let (``MathCore.fsub, #[d, c]) := y.getAppFnArgs | return .continue
  unless ← after32 x (← normal c d) do return .continue
  let some n ← notMinus x | return .continue
  let some m ← notMinus (sub c d) | return .continue
  let h := mkAppN (mkConst ``fsub_fsub_swap) #[a, b, c, d, n, m]
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .visit { expr := r, proof? := h }

end AsIf.Machine.Signs
