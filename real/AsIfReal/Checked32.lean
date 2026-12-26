import AsIf.MathCore.C

/-!
The value and the preconditions of a small, pure C fragment.

Every expression has an erased value, including on paths C leaves undefined.
`ok` is a separate observation. A use of an invalid expression is never a
certificate for its erased value. A binding checks its initializer even when
the variable is dead. A branch checks just the selected alternative.

Require representable unsigned-to-signed conversions and nonnegative operands
of signed right shifts, avoiding implementation-defined choices. For floating
point use the operations of `AsIf.MathCore`, including their NaN convention.
We additionally ask for a nonzero divisor. This is a stronger condition
than the arithmetic would need under C Annex F.
-/

namespace AsIfReal.Checked32

open AsIf.MathCore

inductive Ty where
  | i | u | f | test
  | pair (left right : Ty)

abbrev Ty.value : Ty → Type
  | .i | .u | .f => W
  | .test => Bool
  | .pair a b => a.value × b.value

structure Expr (t : Ty) where
  val : t.value
  ok : Bool

abbrev I := Expr .i
abbrev U := Expr .u
abbrev F := Expr .f
abbrev Test := Expr .test

def int (x : W) : I := ⟨x, true⟩
def uint (x : W) : U := ⟨x, true⟩
def fp (x : W) : F := ⟨x, true⟩

variable {a b : Ty}

/-- Charge a computation once, even if no subsequent read uses it. -/
def bind (x : Expr a) (next : Expr a → Expr b) : Expr b :=
  let y := next ⟨x.val, true⟩
  ⟨y.val, x.ok && y.ok⟩

def branch (c : Test) (yes no : Expr a) : Expr a :=
  ⟨cond c.val yes.val no.val, c.ok && cond c.val yes.ok no.ok⟩

def pair (x : Expr a) (y : Expr b) : Expr (.pair a b) :=
  ⟨(x.val, y.val), x.ok && y.ok⟩
def first (p : Expr (.pair a b)) : Expr a := ⟨p.val.1, p.ok⟩
def second (p : Expr (.pair a b)) : Expr b := ⟨p.val.2, p.ok⟩

def bits (x : F) : U := ⟨x.val, x.ok⟩
def fromBits (x : U) : F := ⟨x.val, x.ok⟩
def toU (x : I) : U := ⟨x.val, x.ok⟩
def toI (x : U) : I := ⟨x.val, x.ok && decide (x.val.toNat < 2^31)⟩

def eqU (x y : U) : Test := ⟨x.val == y.val, x.ok && y.ok⟩
def eqI (x y : I) : Test := ⟨x.val == y.val, x.ok && y.ok⟩
def ltU (x y : U) : Test := ⟨BitVec.ult x.val y.val, x.ok && y.ok⟩
def leU (x y : U) : Test := ⟨BitVec.ule x.val y.val, x.ok && y.ok⟩
def leI (x y : I) : Test := ⟨BitVec.sle x.val y.val, x.ok && y.ok⟩

def fits (z : Int) : Bool := decide (-(2^31) ≤ z ∧ z < 2^31)
def negI (x : I) : I := ⟨-x.val, x.ok && fits (-x.val.toInt)⟩
def addI (x y : I) : I := ⟨x.val + y.val, x.ok && y.ok && fits (x.val.toInt + y.val.toInt)⟩
def subI (x y : I) : I := ⟨x.val - y.val, x.ok && y.ok && fits (x.val.toInt - y.val.toInt)⟩
def mulI (x y : I) : I := ⟨x.val * y.val, x.ok && y.ok && fits (x.val.toInt * y.val.toInt)⟩

def addU (x y : U) : U := ⟨x.val + y.val, x.ok && y.ok⟩
def subU (x y : U) : U := ⟨x.val - y.val, x.ok && y.ok⟩
def andU (x y : U) : U := ⟨x.val &&& y.val, x.ok && y.ok⟩
def orU (x y : U) : U := ⟨x.val ||| y.val, x.ok && y.ok⟩
def zeros (x : U) : I := ⟨clz x.val, x.ok && (x.val != 0#32)⟩

/-- A negative signed count has an unsigned representation above 31. -/
def count (n : I) : Bool := n.ok && decide (n.val.toNat < 32)
def shlU (x : U) (n : I) : U := ⟨x.val <<< n.val.toNat, x.ok && count n⟩
def shrU (x : U) (n : I) : U := ⟨x.val >>> n.val.toNat, x.ok && count n⟩
def shrI (x n : I) : I :=
  ⟨x.val.sshiftRight n.val.toNat, x.ok && count n && decide (0 ≤ x.val.toInt)⟩

/-- Test the mathematical product before reducing it to a word. Bounding
the exponent keeps this test small even on a malformed shift count. -/
def shlI (x n : I) : I :=
  ⟨x.val <<< n.val.toNat, x.ok && count n &&
    decide (0 ≤ x.val.toInt ∧ x.val.toInt * 2^(min n.val.toNat 31) < 2^31)⟩

def negF (x : F) : F := ⟨fneg x.val, x.ok⟩
def addF (x y : F) : F := ⟨fadd x.val y.val, x.ok && y.ok⟩
def subF (x y : F) : F := ⟨fsub x.val y.val, x.ok && y.ok⟩
def mulF (x y : F) : F := ⟨fmul x.val y.val, x.ok && y.ok⟩
def divF (x y : F) : F :=
  ⟨fdiv x.val y.val, x.ok && y.ok && decide (y.val.toNat % 2^31 ≠ 0)⟩
def fused (x y z : F) : F := ⟨fmaf x.val y.val z.val, x.ok && y.ok && z.ok⟩

/-- A certificate can report a word only when the checks succeeded. -/
def report (x : F) : Option W := if x.ok then some x.val else none

theorem count_iff (n : I) :
    count n = true ↔ n.ok = true ∧ 0 ≤ n.val.toInt ∧ n.val.toInt < 32 := by
  simp only [count, Bool.and_eq_true, decide_eq_true_eq]
  have h := n.val.isLt
  apply and_congr_right
  intro _
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem signed_left (x n : I) :
    (shlI x n).ok = true ↔
    x.ok = true ∧ n.ok = true ∧ 0 ≤ n.val.toInt ∧ n.val.toInt < 32 ∧
      0 ≤ x.val.toInt ∧ x.val.toInt * 2^n.val.toNat < 2^31 := by
  simp only [shlI, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : count n = true
  · obtain ⟨hn, lo, hi⟩ := (count_iff n).mp h
    have small : n.val.toNat ≤ 31 := by
      simp only [count, Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    simp only [h, hn, lo, hi, Nat.min_eq_left small, and_true, true_and]
  · constructor
    · exact fun hx => False.elim (h hx.1.2)
    · rw [count_iff] at h
      exact fun hx => False.elim (h ⟨hx.2.1, hx.2.2.1, hx.2.2.2.1⟩)

end AsIfReal.Checked32
