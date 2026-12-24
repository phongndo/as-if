import AsIf.Machine.Fuel
import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.LimbCalls
import AsIf.Math64.DefinedHyperSide

/-!
The contracts of the functions behind `asif_m64_hyper_above`: `ln_two_sum`, `ln_two`, `ln_split`,
`exp_limbs` and `hyper_side`, in the form of `LimbCalls.lean`. Each frees all that it allocates, so
it changes only the array that it writes, and `hyper_side` changes nothing.

`0 < n` and `n < 2^57` are the conditions of `AsIf.Math64.Defined`: the theorems `NAME.defined` at
the end say that C defines the function for these arguments. `asif_m64_more` stops the program
before the size gets there.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- The sizes for which C defines the functions of `hyper_side.h`. -/
abbrev HyperSize (n : W64) : Prop := 0 < n.toNat ∧ n.toNat < 2^57

/-- `asif_m64_ln_two_sum(p, n)` -/
def LnTwoSum.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [p, n] => h.Array 8 p.toNat n.toNat true ∧ HyperSize n
  | _ => False

def LnTwoSum.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [p, n] => vs = [] ∧ h' = h.fill 8 p.toNat
      (asif_m64_ln_two_sum (h.words 8 p.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_ln_two(p, n)` -/
def LnTwo.pre (args : List W64) (h : Heap) : Prop := LnTwoSum.pre args h

def LnTwo.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [p, n] => vs = [] ∧ h' = h.fill 8 p.toNat
      (asif_m64_ln_two (h.words 8 p.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_ln_split(r, n)`. The result is the multiple of `ln 2`. -/
def LnSplit.pre (args : List W64) (h : Heap) : Prop := LnTwoSum.pre args h

def LnSplit.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, n] =>
    let (k, l) := asif_m64_ln_split (h.words 8 r.toNat n.toNat) n.toNat
    vs = [up k] ∧ h' = h.fill 8 r.toNat l
  | _ => False

/-- `asif_m64_exp_limbs(w, r, minus, n)`. The upper half of `minus` is free. -/
def ExpLimbs.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [w, r, _, n] => h.Array 8 w.toNat n.toNat true ∧ h.Array 8 r.toNat n.toNat false ∧
      Apart w.toNat (8*n.toNat) r.toNat (8*n.toNat) ∧ HyperSize n
  | _ => False

def ExpLimbs.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [w, r, minus, n] => vs = [] ∧ h' = h.fill 8 w.toNat
      (asif_m64_exp_limbs (h.words 8 w.toNat n.toNat) (h.words 8 r.toNat n.toNat) (lo minus)
        n.toNat)
  | _ => False

/-- `asif_m64_hyper_side(kind, m, s, zm, ze, n)`: only a result. -/
def HyperSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, n] => HyperSize n
  | _ => False

def HyperSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [kind, m, s, zm, ze, n] =>
    vs = [up (asif_m64_hyper_side (lo kind) m (lo s) zm (lo ze) n.toNat)] ∧ h' = h
  | _ => False

/-! ## As callees -/

def LnTwoSum.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, LnTwoSum.pre, LnTwoSum.post⟩
def LnTwo.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, LnTwo.pre, LnTwo.post⟩
def LnSplit.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, LnSplit.pre, LnSplit.post⟩
def ExpLimbs.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, ExpLimbs.pre, ExpLimbs.post⟩
def HyperSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, HyperSide.pre, HyperSide.post⟩

/-! ## The conditions of C -/

section Defined

open Defined

variable {h : Heap} {p r w minus kind m s zm ze n : W64}

theorem LnTwoSum.defined (a : LnTwoSum.pre [p, n] h) :
    asif_m64_ln_two_sum_defined (h.words 8 p.toNat n.toNat) n.toNat = true :=
  ln_two_sum_defined (by simp) a.2.1 a.2.2

theorem LnTwo.defined (a : LnTwo.pre [p, n] h) :
    asif_m64_ln_two_defined (h.words 8 p.toNat n.toNat) n.toNat = true :=
  ln_two_defined (by simp) a.2.1 a.2.2

theorem LnSplit.defined (a : LnSplit.pre [r, n] h) :
    asif_m64_ln_split_defined (h.words 8 r.toNat n.toNat) n.toNat = true :=
  ln_split_defined (by simp) a.2.1 a.2.2

theorem ExpLimbs.defined (a : ExpLimbs.pre [w, r, minus, n] h) :
    asif_m64_exp_limbs_defined (h.words 8 w.toNat n.toNat) (h.words 8 r.toNat n.toNat) (lo minus)
      n.toNat = true :=
  exp_limbs_defined _ (by simp) (by simp) a.2.2.2.1 a.2.2.2.2

theorem HyperSide.defined (a : HyperSide.pre [kind, m, s, zm, ze, n] h) :
    asif_m64_hyper_side_defined (lo kind) m (lo s) zm (lo ze) n.toNat = true :=
  hyper_side_defined _ _ _ _ _ a.1 a.2

end Defined

end AsIf.Machine
