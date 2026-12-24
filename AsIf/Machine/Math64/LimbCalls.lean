import AsIf.Machine.Math64.Add
import AsIf.Machine.Math64.HeapCalls
import AsIf.Math64.DefinedTrigSide

/-!
The contracts of the functions on arrays of limbs: `copy`, `mul_limb`, `div_limb`, `sub`, `shr`,
`mul`, `part`, `whole`, the memory functions `limbs`, `free` and `more`, and `order`, which compares
two arrays. The contract of `add` is in `AsIf.Machine.Math64.Add`. Both architectures have the same
contracts.

`pre args h` is what a function needs of its arguments and of the heap `h`, and
`post args h vs h'` says which results `vs` and which heap `h'` it makes. A function that writes an
array `r` leaves the heap `h.fill 8 r l`, where `l` is the list that the source definition makes of
the old contents. So it changes nothing outside of `r`. An array that is only read needs no
permission to write, and it does not meet `r`. Arrays that are only read may be the same.

Each `pre` implies that C defines the function for these arguments: the theorems `NAME.defined` at
the end say it with the conditions of `AsIf.Math64.Defined`. An array that the heap has ends at
2^64 or before, so there are at most 2^61 limbs.

`NAME.callee c` is the contract with the call `c` of an architecture, as in
`X64.HFn E Ab (Copy.callee Calls64.asif_m64_copy)`.
-/

namespace AsIf.Machine

open AsIf.Math64

/-- `asif_m64_copy(r, a, n)` -/
def Copy.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, a, n] => h.Array 8 r.toNat n.toNat true ∧ h.Array 8 a.toNat n.toNat false ∧
      Apart r.toNat (8*n.toNat) a.toNat (8*n.toNat)
  | _ => False

def Copy.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_copy (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_mul_limb(r, n, c)`. The result is the carry. -/
def MulLimb.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, n, _] => h.Array 8 r.toNat n.toNat true
  | _ => False

def MulLimb.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, n, c] =>
    let (carry, l) := asif_m64_mul_limb (h.words 8 r.toNat n.toNat) n.toNat c
    vs = [carry] ∧ h' = h.fill 8 r.toNat l
  | _ => False

/-- `asif_m64_div_limb(r, n, d)`. The result is the remainder. -/
def DivLimb.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, n, d] => h.Array 8 r.toNat n.toNat true ∧ d ≠ 0#64
  | _ => False

def DivLimb.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, n, d] =>
    let (rest, l) := asif_m64_div_limb (h.words 8 r.toNat n.toNat) n.toNat d
    vs = [rest] ∧ h' = h.fill 8 r.toNat l
  | _ => False

/-- `asif_m64_sub(r, a, n)`. The result is the borrow. -/
def Sub.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, a, n] => h.Array 8 r.toNat n.toNat true ∧ h.Array 8 a.toNat n.toNat false ∧
      Apart r.toNat (8*n.toNat) a.toNat (8*n.toNat)
  | _ => False

def Sub.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, n] =>
    let (borrow, l) := asif_m64_sub (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat
    vs = [borrow] ∧ h' = h.fill 8 r.toNat l
  | _ => False

/-- `asif_m64_shr(r, n, s)`, for every `s`. The upper half of the third argument is free. -/
def Shr.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, n, _] => h.Array 8 r.toNat n.toNat true
  | _ => False

def Shr.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, n, s] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_shr (h.words 8 r.toNat n.toNat) n.toNat (lo s))
  | _ => False

/-- `asif_m64_mul(r, a, b, n)`. The result has `2n` limbs. `a` and `b` may be the same. -/
def Mul.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, a, b, n] => h.Array 8 r.toNat (2*n.toNat) true ∧ h.Array 8 a.toNat n.toNat false ∧
      h.Array 8 b.toNat n.toNat false ∧ Apart r.toNat (8*(2*n.toNat)) a.toNat (8*n.toNat) ∧
      Apart r.toNat (8*(2*n.toNat)) b.toNat (8*n.toNat)
  | _ => False

def Mul.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, b, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_mul (h.words 8 r.toNat (2*n.toNat)) (h.words 8 a.toNat n.toNat)
        (h.words 8 b.toNat n.toNat) n.toNat)
  | _ => False

/-- `asif_m64_part(r, a, low, n)`. The array `a` has `low + n` limbs. -/
def Part.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, a, low, n] => h.Array 8 r.toNat n.toNat true ∧
      h.Array 8 a.toNat (low.toNat + n.toNat) false ∧
      Apart r.toNat (8*n.toNat) a.toNat (8*(low.toNat + n.toNat))
  | _ => False

def Part.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, a, low, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_part (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat (low.toNat + n.toNat))
        low.toNat n.toNat)
  | _ => False

/-- `asif_m64_whole(r, c, n)`. It always writes limb `n-1`. -/
def Whole.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [r, _, n] => h.Array 8 r.toNat n.toNat true ∧ 0 < n.toNat
  | _ => False

def Whole.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [r, c, n] => vs = [] ∧ h' = h.fill 8 r.toNat
      (asif_m64_whole (h.words 8 r.toNat n.toNat) c n.toNat)
  | _ => False

/-- `asif_m64_limbs(n)`: a new block of `n` zero limbs. Without memory the program aborts, also if
`8n` bytes do not fit in the address space. -/
def Limbs.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_] => True
  | _ => False

def Limbs.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [n] => ∃ p : W64, p ≠ 0#64 ∧ vs = [p] ∧ p.toNat + 8*n.toNat ≤ 2^64 ∧
      h.Fresh p.toNat (8*n.toNat) ∧ h' = h.alloc p.toNat (8*n.toNat)
  | _ => False

/-- `asif_m64_free(p)` for a block that the heap has, with all its bytes. `free` does nothing for
the address 0, so that is not the address of a block here. -/
def Free.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [p] => p ≠ 0#64 ∧ ∃ m, h.live p.toNat = some m ∧
      ∀ a, span p.toNat m a = true → h.rd a = true
  | _ => False

/-- The size is the one that the heap has for this block. -/
def Free.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [p] => vs = [] ∧ ∀ m, h.live p.toNat = some m → h' = h.free p.toNat m
  | _ => False

/-- `asif_m64_more(n)`: twice the size. From 2^54 on the program aborts. -/
def More.pre (args : List W64) (_ : Heap) : Prop :=
  match args with
  | [_] => True
  | _ => False

def More.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [n] => vs = [n + n] ∧ n.toNat < 2^54 ∧ h' = h
  | _ => False

/-- `asif_m64_order(a, b, n)`. The function has an array of its own, and gives back the heap. The
result is in the lower half of the register. -/
def Order.pre (args : List W64) (h : Heap) : Prop :=
  match args with
  | [a, b, n] => h.Array 8 a.toNat n.toNat false ∧ h.Array 8 b.toNat n.toNat false ∧ 0 < n.toNat
  | _ => False

def Order.post (args : List W64) (h : Heap) (vs : List W64) (h' : Heap) : Prop :=
  match args with
  | [a, b, n] => vs = [up (asif_m64_order (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat)
      n.toNat)] ∧ h' = h
  | _ => False

/-! ## The contracts with their calls -/

def Copy.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Copy.pre, Copy.post⟩
def MulLimb.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, MulLimb.pre, MulLimb.post⟩
def DivLimb.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, DivLimb.pre, DivLimb.post⟩
def Add.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Add.pre, Add.post⟩
def Sub.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Sub.pre, Sub.post⟩
def Shr.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Shr.pre, Shr.post⟩
def Mul.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Mul.pre, Mul.post⟩
def Part.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Part.pre, Part.post⟩
def Whole.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Whole.pre, Whole.post⟩
def Limbs.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Limbs.pre, Limbs.post⟩
def Free.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Free.pre, Free.post⟩
def More.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, More.pre, More.post⟩
def Order.callee (c : Sym.Call) : HCallee := ⟨{ c with heap := true }, Order.pre, Order.post⟩

/-! ## The conditions of C

A contract is only about arguments for which C defines every operation of the function. -/

section Defined

open Defined

variable {h : Heap} {r a b n c d s low : W64}

theorem limbs_le {p n : Nat} {w : Bool} (a : h.Array 8 p n w) : n ≤ 2^61 := by
  have := a.room
  omega

theorem Copy.defined (_ : Copy.pre [r, a, n] h) : asif_m64_copy_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat = true :=
  copy_defined (by simp) (by simp)

theorem Add.defined (_ : Add.pre [r, a, n] h) : asif_m64_add_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat = true :=
  add_defined (by simp) (by simp)

theorem Sub.defined (_ : Sub.pre [r, a, n] h) : asif_m64_sub_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat n.toNat) n.toNat = true :=
  sub_defined (by simp) (by simp)

theorem MulLimb.defined (_ : MulLimb.pre [r, n, c] h) : asif_m64_mul_limb_defined
    (h.words 8 r.toNat n.toNat) n.toNat c = true :=
  mul_limb_defined c (by simp)

theorem DivLimb.defined (p : DivLimb.pre [r, n, d] h) : asif_m64_div_limb_defined
    (h.words 8 r.toNat n.toNat) n.toNat d = true :=
  div_limb_defined (by simp) p.2

theorem Shr.defined (p : Shr.pre [r, n, s] h) : asif_m64_shr_defined
    (h.words 8 r.toNat n.toNat) n.toNat (lo s) = true :=
  shr_defined _ (by simp) (by have := limbs_le p; omega)

theorem Mul.defined (p : Mul.pre [r, a, b, n] h) : asif_m64_mul_defined
    (h.words 8 r.toNat (2*n.toNat)) (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat)
      n.toNat = true :=
  mul_defined (by simp) (by simp) (by simp) (by have := limbs_le p.1; omega)

theorem Part.defined (p : Part.pre [r, a, low, n] h) : asif_m64_part_defined
    (h.words 8 r.toNat n.toNat) (h.words 8 a.toNat (low.toNat + n.toNat)) low.toNat n.toNat
      = true :=
  part_defined (by simp) (by simp) (by have := limbs_le p.2.1; omega)

theorem Whole.defined (p : Whole.pre [r, c, n] h) : asif_m64_whole_defined
    (h.words 8 r.toNat n.toNat) c n.toNat = true :=
  whole_defined c (by simp) p.2

theorem Order.defined (_ : Order.pre [a, b, n] h) : asif_m64_order_defined
    (h.words 8 a.toNat n.toNat) (h.words 8 b.toNat n.toNat) n.toNat = true :=
  order_defined (by simp) (by simp)

end Defined

end AsIf.Machine
