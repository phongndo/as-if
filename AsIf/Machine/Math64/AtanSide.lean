import AsIf.Machine.Math64.Doubling
import AsIf.Machine.Math64.SeriesBlocks
import AsIf.Machine.Math64.Shared
import AsIf.Math64.AtanSide
import AsIf.Math64.DefinedAtanSide

/-!
The contracts of `atan2_side` and `atanpi_side`, the comparisons behind `asif_m64_atan2_above` and
`asif_m64_atanpi_above`, in the form of `LimbCalls.lean`. Each frees all that it allocates, so the
heap stays as it was. The contracts of the two searches are in `Shared.lean`.

The bound of `n` is the condition of `AsIf.Math64.Defined`: the theorems `NAME.defined` say that C
defines the function for these arguments.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- `asif_m64_atan2_side(b, kb, a, ka, left, ym, yk, n)`. It has only arrays of its own. The upper
halves of `kb`, `ka`, `left` and `yk` are free. -/
def Atan2Side.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^56
  | _ => False

def Atan2Side.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [b, kb, a, ka, i, ym, yk, n] =>
    vs = [up (asif_m64_atan2_side b (lo kb) a (lo ka) (lo i) ym (lo yk) n.toNat)] ∧ h' = h
  | _ => False

/-- `asif_m64_atanpi_side(b, kb, a, ka, ym, yk, n)`. It has only arrays of its own. -/
def AtanpiSide.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_, _, _, _, _, _, n] => 0 < n.toNat ∧ n.toNat < 2^56
  | _ => False

def AtanpiSide.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [b, kb, a, ka, ym, yk, n] =>
    vs = [up (asif_m64_atanpi_side b (lo kb) a (lo ka) ym (lo yk) n.toNat)] ∧ h' = h
  | _ => False

def Atan2Side.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, Atan2Side.pre, Atan2Side.post⟩
def AtanpiSide.callee (c : Sym.Call) : HCallee :=
  ⟨{ c with heap := true }, AtanpiSide.pre, AtanpiSide.post⟩

/-- The function reads the array at the place `j` or the one at `k`. -/
theorem Blocks.source_if {h K : Heap} {bs : List Block} {p q : W64} {l m : List W64} {u w : Bool}
    {n i : Nat} (v : Blocks h bs K) (z : Bool) (j k : Nat)
    (gj : bs[j]? = Option.some ⟨p.toNat, l, u⟩)
    (gk : bs[k]? = Option.some ⟨q.toNat, m, w⟩) (nj : i ≠ j) (nk : i ≠ k) (ej : l.length = n)
    (ek : m.length = n) : Source K bs i (cond z p q).toNat n (cond z l m) := by
  cases z
  · exact v.source k gk nk ek
  · exact v.source j gj nj ej

/-! ## The conditions of C -/

section Defined

open Defined

variable {h : Heap} {b kb a ka i ym yk n : W64}

theorem Atan2Side.defined (p : Atan2Side.pre [b, kb, a, ka, i, ym, yk, n] h) :
    asif_m64_atan2_side_defined b (lo kb) a (lo ka) (lo i) ym (lo yk) n.toNat = true :=
  atan2_side_defined _ _ _ _ _ _ _ p.1 p.2

theorem AtanpiSide.defined (p : AtanpiSide.pre [b, kb, a, ka, ym, yk, n] h) :
    asif_m64_atanpi_side_defined b (lo kb) a (lo ka) ym (lo yk) n.toNat = true :=
  atanpi_side_defined _ _ _ _ _ _ p.1 p.2

end Defined

end AsIf.Machine
