import AsIf.GPU.PTX64.Text
import AsIf.Machine.Basic

/-!
The PTX instructions that Clang writes for the math functions, as micro-operations of
`AsIf.Machine`.

The micro-operations are the semantics, so this file is trusted. It follows the manual "Parallel
Thread Execution ISA", version 9.5 (https://docs.nvidia.com/cuda/parallel-thread-execution/). It
says nothing about the machine code that `ptxas` makes from the text. The sections are:

* 5.1.5 and 5.1.6: `.local` and `.param`. 6.4.1: addresses, and that they have to be aligned.
* 6.5: conversions. 9.3.1: comparisons, with and without NaN. 9.4.1: operands that are wider than
  the type of the instruction.
* 9.7.1: integers: `add sub mul mad rem abs neg min max clz popc bfe`. 9.7.2: `.cc` and carry.
* 9.7.3: numbers: `add sub mul fma div abs neg rcp sqrt copysign`. 9.7.7: `setp selp`.
* 9.7.9: `and or xor not shl shr shf`. 9.7.10: `mov ld st cvt cvta`.

Conventions.
* A register of 32 bits holds its value with a zero upper half, and a predicate holds 0 or 1. Where
  the upper half would count, an operand is read with `zx32`, which is the same value.
* All arithmetic on numbers has `.rn`, and there is no `.ftz`, `.sat` or `.approx`. Another modifier
  gives `none`, as does every form that is not listed.
* The bits of a NaN result are open. For arithmetic that is `Env.nan1`, `nan2` and `nan3`. `neg` and
  `abs` have a `blur`: the manual calls their result for a NaN unspecified, except for `abs.f64`,
  which passes it through. Any NaN is allowed there as well.
* A shift by the width of the operand or more gives 0, or the sign for `shr.s32` and `shr.s64`.
* `rem` by 0 is unspecified in PTX and a fault here. An address that is not a multiple of the size
  of the access is undefined in PTX and a fault here.
* An address in `.local` is written as the generic address of the same byte, so that `cvta.local`
  and `cvta.to.local` do nothing. A global address is a generic address.
* A parameter of 32 bits fills the low half of its register, and the upper half is unknown.
* A parameter whose address the function takes with `mov` is copied to its memory in `.local` at the
  start (5.1.6.4), and the address is that of the copy.

**What it does not see.** Some texts get a meaning here, and PTX leaves them undefined, refuses
them or gives them another one. These kinds are known, and that there are no others is not shown:
* a missing `cvta`, an address of another state space, and an offset above 32 bits;
* an access that leaves its variable in `.local` for the copy of a parameter, which lies behind it
  in Lean, or the other way round, and a store into such a copy;
* a pair of two equal registers that an instruction writes (6.4.3);
* a register that an inner block declares again (9.7.14.1): here it is the one of the function, and
  `tmp` is one register in all blocks;
* a guard on `bra.uni` (9.7.14.3), and a carry that a label or another instruction separates from
  its use (9.7.2);
* the declared alignment of a parameter, a parameter that is not declared, the wrong side of a call,
  and an instruction between a call and its `ld.param` (7.1);
* the declarations of the registers, and what the module has outside of its functions.
`tools/ptx_rules.py` has a rule for each kind in this list, and `tools/ptx64_text.py check` applies
the rules to the tracked texts. It is trusted for that, as for the comparison of the text.

**Beyond the manual.** `ld.param` through a register that has the address of such a copy reads the
parameter: `Names.selected`. This is an ASSUMPTION. By 5.1.6.4 the address is in `.local`, by 6.4.1
the state space of an instruction has to match its address, and by 9.7.10.8 `ld.param` in a function
needs the address of a parameter, so the manual leaves it undefined. LLVM's NVPTX back end writes it
for a choice between two parameters, as in `return c ? p : q;`. The three texts have it once, in
`asif_m64_ln_term` (kernels/ptx/math64/library.ptx, line 7666), so the assumption is behind each
theorem about a function that calls this one. The evidence is one test in `tests/isa/ptx_forms.py`
and the runs of the functions, all on one Tesla T4 with `ptxas` 13.0. Every other `ld.param` through
a register is a fault: another address than that of a copied parameter of the same function, an
offset, or another type than 64 bits.

`tests/isa/ptx_forms.py` compares this file with a GPU on edge values. It covers all forms of the
three texts in `kernels/ptx` that compute in registers, chains of `add.cc`, `addc.cc`, `sub.cc` and
`subc.cc`, and one function for each of: `ld` and `st` in `.local`, a struct as a parameter and as a
result, a pointer to memory of the caller, `ld.global.nc`, `ld.param` from a register, `ld.local`
from the address of a parameter, and branches. It does not cover `ld.param.v2.b32`,
`st.param.v2.b32`, `rem` by 0, misaligned addresses, `exit` and `trap`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine

/-! ## Expressions -/

abbrev R (r : Nat) : Exp := .reg r
abbrev K (n : Nat) : Exp := .const n

def zx32 (e : Exp) : Exp := .un (.zext 32) e
def sx32 (e : Exp) : Exp := .un (.sext 32) e
def sel (c a b : Exp) : Exp := .tr .sel c a b
def eqz (a b : Exp) : Exp := .bi .eq a b
def ult (a b : Exp) : Exp := .bi .ult a b
def both (a b : Exp) : Exp := .bi .and a b
def either (a b : Exp) : Exp := .bi .or a b
/-- Negation of 0 or 1. -/
def no (e : Exp) : Exp := .bi .xor e (K 1)

/-! ## Types -/

inductive Sort' where
  | b | s | u | f
  deriving DecidableEq, Repr

structure Ty where
  sort : Sort'
  w : Nat
  deriving DecidableEq, Repr

def Ty.isF (t : Ty) : Bool := match t.sort with | .f => true | _ => false
def Ty.isS (t : Ty) : Bool := match t.sort with | .s => true | _ => false
/-- An integer type, with or without a sign. -/
def Ty.isI (t : Ty) : Bool := match t.sort with | .s | .u => true | _ => false
def Ty.isB (t : Ty) : Bool := match t.sort with | .b => true | _ => false
def Ty.is64 (t : Ty) : Bool := Nat.beq t.w 64
def Ty.is32 (t : Ty) : Bool := Nat.beq t.w 32

def ty (t : Nat) : Option Ty :=
  cond (Nat.beq t (ptx% "f32")) (some ⟨.f, 32⟩) <| cond (Nat.beq t (ptx% "f64")) (some ⟨.f, 64⟩) <|
  cond (Nat.beq t (ptx% "b64")) (some ⟨.b, 64⟩) <| cond (Nat.beq t (ptx% "b32")) (some ⟨.b, 32⟩) <|
  cond (Nat.beq t (ptx% "s64")) (some ⟨.s, 64⟩) <| cond (Nat.beq t (ptx% "u64")) (some ⟨.u, 64⟩) <|
  cond (Nat.beq t (ptx% "s32")) (some ⟨.s, 32⟩) <| cond (Nat.beq t (ptx% "u32")) (some ⟨.u, 32⟩) <|
  cond (Nat.beq t (ptx% "pred")) (some ⟨.b, 1⟩) none

/-- The value of an operand of the type `t`. -/
def src (t : Ty) (a : Arg) : Option Exp :=
  match a with
  | .d r => cond t.is64 (some (R r)) none
  | .r r => cond t.is32 (some (cond (t.isI && !t.isS) (zx32 (R r)) (R r))) none
  | .p r => cond (Nat.beq t.w 1) (some (R r)) none
  | .int n => cond t.isF none <| cond (Nat.beq t.w 1) (some (K (cond (Nat.beq n 0) 0 1)))
      (some (K (n % 2^t.w)))
  | .f64 n => cond (t.is64 && !t.isI) (some (K n)) none
  | .f32 n => cond (t.is32 && !t.isI) (some (K n)) none
  | _ => none

/-- Write the low `t.w` bits of a value. -/
def put (t : Ty) (d : Arg) (e : Exp) : Option (List Micro) :=
  match d with
  | .d r => cond t.is64 (some [.set r e]) none
  | .r r => cond t.is32 (some [.set r (zx32 e)]) none
  | _ => none

/-- Write a value that has a zero upper part already. -/
def putAs (t : Ty) (d : Arg) (e : Exp) : Option (List Micro) :=
  match d with
  | .d r => cond t.is64 (some [.set r e]) none
  | .r r => cond t.is32 (some [.set r e]) none
  | .p r => cond (Nat.beq t.w 1) (some [.set r e]) none
  | _ => none

/-- A 32-bit value with its sign, or a 64-bit value. -/
def withSign (t : Ty) (e : Exp) : Exp := cond t.is32 (sx32 e) e

/-- Write a number. If it is a NaN, its bits are open. -/
def putSign (t : Ty) (d : Arg) (e : Exp) : Option (List Micro) :=
  match d with
  | .d r => cond t.is64 (some [.set r e, .blur .d r]) none
  | .r r => cond t.is32 (some [.set r e, .blur .s r]) none
  | _ => none

/-! ## Groups of instructions -/

/-- `op.T d, a, b` -/
def two (T : Nat) (a : List Arg) (f : Ty → Exp → Exp → Arg → Option (List Micro)) :
    Option (List Micro) :=
  match ty T, a with
  | some t, [d, x, y] => match src t x, src t y with
    | some x, some y => f t x y d
    | _, _ => none
  | _, _ => none

/-- `op.T d, a` -/
def one (T : Nat) (a : List Arg) (f : Ty → Exp → Arg → Option (List Micro)) :
    Option (List Micro) :=
  match ty T, a with
  | some t, [d, x] => match src t x with
    | some x => f t x d
    | none => none
  | _, _ => none

def float2 (T : Nat) (a : List Arg) (o p : Bi) : Option (List Micro) :=
  two T a fun t x y d => cond t.isF (putAs t d (.bi (cond t.is64 o p) x y)) none
def float1 (T : Nat) (a : List Arg) (o p : Un) : Option (List Micro) :=
  one T a fun t x d => cond t.isF (putAs t d (.un (cond t.is64 o p) x)) none
def int2 (T : Nat) (a : List Arg) (o : Bi) : Option (List Micro) :=
  two T a fun t x y d => cond t.isI (put t d (.bi o x y)) none

/-- `op.rn.T d, a, b` for a number, and `op.T d, a, b` for an integer. -/
def arith (m : List Nat) (a : List Arg) (i o p : Bi) : Option (List Micro) :=
  match m with
  | [T] => int2 T a i
  | [x, T] => cond (Nat.beq x (ptx% "rn")) (float2 T a o p) none
  | _ => none

/-- With a carry or a borrow. `c` is the one that comes in. -/
def withCarry (T : Nat) (a : List Arg) (o : Bi) (q : Tr) (c : Option Exp) : Option (List Micro) :=
  two T a fun t x y d => cond (t.isI && t.is64)
    (let v := match c with
        | none => .bi o x y
        | some c => .bi o (.bi o x y) c
     (put t d (R t1)).map fun l =>
       .set t1 v :: .set carryFlag (.tr q x y (c.getD (K 0))) :: l) none

/-- A comparison. The names that start with `u` in the manual accept a NaN. -/
def compare (o : Nat) (t : Ty) (x y : Exp) : Option Exp :=
  cond t.isF
    (let lt := cond t.is64 .dlt .slts
     let le := cond t.is64 .dle .sles
     let same := cond t.is64 .deq .seqs
     let un := cond t.is64 .duno .suno
     cond (Nat.beq o (ptx% "eq")) (some (.bi same x y)) <|
     cond (Nat.beq o (ptx% "lt")) (some (.bi lt x y)) <|
     cond (Nat.beq o (ptx% "le")) (some (.bi le x y)) <|
     cond (Nat.beq o (ptx% "gt")) (some (.bi lt y x)) <|
     cond (Nat.beq o (ptx% "ge")) (some (.bi le y x)) <|
     cond (Nat.beq o (ptx% "neu")) (some (no (.bi same x y))) <|
     cond (Nat.beq o (ptx% "geu")) (some (no (.bi lt x y))) <|
     cond (Nat.beq o (ptx% "gtu")) (some (no (.bi le x y))) <|
     cond (Nat.beq o (ptx% "leu")) (some (no (.bi lt y x))) <|
     cond (Nat.beq o (ptx% "ltu")) (some (no (.bi le y x))) <|
     cond (Nat.beq o (ptx% "equ")) (some (either (.bi same x y) (.bi un x y))) none) <|
  let same := eqz (cond t.is32 (zx32 x) x) (cond t.is32 (zx32 y) y)
  cond (Nat.beq o (ptx% "eq")) (some same) <|
  cond (Nat.beq o (ptx% "ne")) (some (no same)) <|
  cond t.isB none <|
    (let lt := cond t.isS .slt .ult
     let x := cond t.isS (withSign t x) x
     let y := cond t.isS (withSign t y) y
     cond (Nat.beq o (ptx% "lt")) (some (.bi lt x y)) <|
     cond (Nat.beq o (ptx% "gt")) (some (.bi lt y x)) <|
     cond (Nat.beq o (ptx% "le")) (some (no (.bi lt y x))) <|
     cond (Nat.beq o (ptx% "ge")) (some (no (.bi lt x y))) none)

/-- The smaller one if `c x y`, else the other one. -/
def choose (T : Nat) (a : List Arg) (swap : Bool) : Option (List Micro) :=
  two T a fun t x y d => cond t.isI
    (let lt := cond t.isS (.bi .slt (withSign t x) (withSign t y)) (ult x y)
     putAs t d (cond swap (sel lt y x) (sel lt x y))) none

/-- A shift of `x` with the width `w` by an operand of 32 bits. `over` is the value for a shift by
`w` or more, and `f` is the shift by less. -/
def shiftBy (w : Nat) (b : Arg) (f : Exp → Exp) (over : Exp) : Option Exp :=
  match b with
  | .int n => some (cond (Nat.blt (n % 2^32) w) (f (K (n % 2^32))) over)
  | .r r => some (sel (ult (R r) (K w)) (f (R r)) over)
  | _ => none

def shift (T : Nat) (a : List Arg) (left : Bool) : Option (List Micro) :=
  match ty T, a with
  | some t, [d, x, b] => match src t x with
    | none => none
    | some x => cond t.isF none <| cond left
      (cond t.isB ((shiftBy t.w b (fun n => .bi .shl x n) (K 0)).bind (put t d)) none) <|
      cond t.isS
        (let x := withSign t x
         (shiftBy t.w b (fun n => .bi .sar x n) (.bi .sar x (K 63))).bind (put t d))
        ((shiftBy t.w b (fun n => .bi .shr x n) (K 0)).bind (putAs t d))
  | _, _ => none

/-! ## Names -/

/-- What the names in a function stand for. The memory of a call in `.local` has `size` bytes. -/
structure Names where
  fn : Nat
  /-- The tables that the function uses. `Env.base` is the address of the first. -/
  tables : List Nat
  size : Nat := 0
  /-- The variable in `.local`, at the start of that memory. -/
  depot : Nat := 0
  /-- The parameters that have a copy in `.local`: number, bytes and offset of the copy. -/
  copies : List (Nat × Nat × Nat) := []

/-- The address of the byte `off` of the memory in `.local`. -/
def Names.byte (N : Names) (off : Nat) : Exp :=
  cond (Nat.beq off N.size) (R localEnd) (.bi .add (R localEnd) (K (2^64 - (N.size - off))))

def tableAddr (n : Nat) : Nat → List Nat → Option Exp
  | _, [] => none
  | k, m :: l => cond (Nat.beq n m) (some (cond (Nat.beq k 0) (.image 0) (R (tableAt k))))
      (tableAddr n (k+1) l)

def Names.copyAddr (N : Names) (n : Nat) : List (Nat × Nat × Nat) → Option Exp
  | [] => none
  | (i, _, off) :: l => cond (Nat.beq n (256^8 * N.fn + 256 * ptx% "_param_" + 48 + i))
      (some (N.byte off)) (N.copyAddr n l)

/-- The address that a name stands for. -/
def Names.addr (N : Names) (n : Nat) : Option Exp :=
  cond (Nat.beq n N.depot && !Nat.beq n 0) (some (N.byte 0)) <|
  match tableAddr n 0 N.tables with
  | some e => some e
  | none => N.copyAddr n N.copies

/-! ## Memory -/

/-- The registers of a variable in `.param`, by the offset in bytes. `f` is the function. -/
def place (f n : Nat) : Option (Nat → Nat) :=
  let (stem, i, k) := digits 3 n 1 0 0
  cond (Nat.beq k 1) (
    cond (Nat.beq stem (ptx% "param") && Nat.blt i 8) (some (outSlot i)) <|
    cond (Nat.beq stem (ptx% "retval") && Nat.beq i 0) (some gotSlot) <|
    cond (Nat.beq stem (ptx% "func_retval") && Nat.beq i 0) (some retSlot) <|
    cond (Nat.beq stem (256^7 * f + ptx% "_param_") && Nat.blt i 8) (some (inSlot i)) none) none

/-- The register of an access to `n` bytes. -/
def slot (f n : Nat) (a : Arg) (more : Nat) : Option (Nat → Nat) :=
  match a with
  | .mem (.name v) off =>
    cond (Nat.beq ((off+more) % n) 0 && Nat.blt (off+more) 32)
      ((place f v).map fun p o => p (off+more+o)) none
  | _ => none

/-- Put `n` bytes in a parameter. What overlaps them gets unknown bits. -/
def toSlot (n : Nat) (p : Nat → Nat) (odd : Bool) (below : Nat) (v : Exp) : List Micro :=
  cond (Nat.beq n 8) [.set (p 0) v, .junk (p 4)] <|
  cond odd [.junk t1, .low t1 (R below), .set below (R t1), .low (p 0) v] [.low (p 0) v]

def loadParam (f T : Nat) (d a : Arg) (more : Nat) : Option (List Micro) :=
  match ty T with
  | none => none
  | some t => cond t.isB ((slot f (t.w/8) a more).bind fun p => put t d (R (p 0))) none

/-- Whether `e` is the address of a copy in `l`, and the first word of that parameter. -/
def Names.chosen (N : Names) (e : Exp) : List (Nat × Nat × Nat) → Exp × Exp
  | [] => (K 0, K 0)
  | (i, _, off) :: l =>
    let (ok, v) := N.chosen e l
    (either (eqz e (N.byte off)) ok, sel (eqz e (N.byte off)) (R (inSlot i 0)) v)

/-- `ld.param.b64 %rdD, [%rdR]`. BEYOND THE MANUAL: see the top of this file. The address has to be
that of a parameter of this function whose address it takes, else there is a fault. -/
def Names.selected (N : Names) (d r : Nat) : List Micro :=
  let (ok, v) := N.chosen (R r) N.copies
  [.guard ok, .set d v]

/-- A source may be wider than the type. -/
def storeParam (f T : Nat) (a v : Arg) (more : Nat) : Option (List Micro) :=
  match ty T, a with
  | some t, .mem (.name n) off => cond t.isB
    (match slot f (t.w/8) a more, (match v with
        | .d r => some (R r)
        | v => src t v), place f n with
      | some p, some v, some q =>
        some (toSlot (t.w/8) p (Nat.beq ((off+more) % 8) 4) (q (off+more-4)) v)
      | _, _, _ => none) none
  | _, _ => none

/-- An address, and the check that it is a multiple of `n`. -/
def address (a : Arg) : Option Exp :=
  match a with
  | .mem (.d r) off => some (cond (Nat.beq off 0) (R r) (.bi .add (R r) (K off)))
  | _ => none

def aligned (n : Nat) (e : Exp) : Micro := .guard (eqz (both e (K (n-1))) (K 0))

/-- `e` with the offset `n` added. -/
def later (e : Exp) (n : Nat) : Exp :=
  match e with
  | .bi .add a (.const k) => .bi .add a (K ((k+n) % 2^64))
  | e => .bi .add e (K n)

def loadOne (T : Nat) (d a : Arg) : Option (List Micro) :=
  match ty T, address a, d with
  | some t, some e, .r r => cond (t.is32 && t.isB) (some [aligned 4 e, .load r 4 e]) none
  | some t, some e, .d r =>
    cond t.isB (some [aligned (t.w/8) e, .load r (t.w/8) e]) <|
    cond (t.isS && t.is32) (some [aligned 4 e, .load r 4 e, .set r (sx32 (R r))]) none
  | _, _, _ => none

def loadTwo (T : Nat) (d a : Arg) : Option (List Micro) :=
  match ty T, address a, d with
  | some t, some e, .two (.d x) (.d y) => cond (t.is64 && t.isB)
    (some [aligned 16 e, .load t1 8 e, .load t2 8 (later e 8), .set x (R t1), .set y (R t2)]) none
  | _, _, _ => none

def storeOne (T : Nat) (a v : Arg) : Option (List Micro) :=
  match ty T, address a with
  | some t, some e => cond t.isB
    ((match v with | .d r => some (R r) | v => src t v).map fun v =>
      [aligned (t.w/8) e, .store (t.w/8) e v]) none
  | _, _ => none

def storeTwo (T : Nat) (a v : Arg) : Option (List Micro) :=
  match ty T, address a, v with
  | some t, some e, .two x y => cond t.isB
    (match src t x, src t y with
      | some x, some y =>
        some [aligned (t.w/4) e, .store (t.w/8) e x, .store (t.w/8) (later e (t.w/8)) y]
      | _, _ => none) none
  | _, _, _ => none

/-- `ld` with the parts `m` after it. A load of a table may have `.nc`: the table does not change.
-/
def load (N : Names) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  let f := N.fn
  match a with
  | [d, a] => match m with
    | [T] => loadOne T d a
    | [s, T] =>
      cond (Nat.beq s (ptx% "param")) (match a, d, ty T with
        | .mem (.d r) 0, .d d, some t => cond (t.is64 && t.isB) (some (N.selected d r)) none
        | _, _, _ => loadParam f T d a 0) <|
      cond (Nat.beq s (ptx% "local")) (loadOne T d a) none
    | [s, x, T] =>
      cond (Nat.beq s (ptx% "global") && Nat.beq x (ptx% "nc")) (loadOne T d a) <|
      cond (Nat.beq x (ptx% "v2")) (
        cond (Nat.beq s (ptx% "local")) (loadTwo T d a) <|
        cond (Nat.beq s (ptx% "param")) (match d, ty T with
          | .two x y, some t => match loadParam f T x a 0, loadParam f T y a (t.w/8) with
            | some l, some r => some (l ++ r)
            | _, _ => none
          | _, _ => none) none) none
    | _ => none
  | _ => none

def store (f : Nat) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match a with
  | [a, v] => match m with
    | [T] => storeOne T a v
    | [s, T] =>
      cond (Nat.beq s (ptx% "param")) (storeParam f T a v 0) <|
      cond (Nat.beq s (ptx% "local")) (storeOne T a v) none
    | [s, x, T] => cond (Nat.beq x (ptx% "v2")) (
        cond (Nat.beq s (ptx% "local")) (storeTwo T a v) <|
        cond (Nat.beq s (ptx% "param")) (match v, ty T with
          | .two x y, some t => match storeParam f T a x 0, storeParam f T a y (t.w/8) with
            | some l, some r => some (l ++ r)
            | _, _ => none
          | _, _ => none) none) none
    | _ => none
  | _ => none

/-! ## Conversions and moves -/

/-- `cvt`. A conversion to an integer rounds toward zero and gives the nearest end of the range. A
NaN gives `2^(w-1)` if one of the types has 64 bits, else 0. -/
def convert (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match m, a with
  | [T, S], [d, x] => match ty T, ty S with
    | some t, some s => match src s x with
      | none => none
      | some x =>
        cond (t.isF && t.is64 && s.isF && s.is32) (put t d (.un .s2d x)) <|
        cond (t.isI && s.isI && s.is32 && t.is64)
          (put t d (cond s.isS (sx32 x) x)) <|
        cond (t.isI && s.isI && s.is64 && t.is32) (put t d x) none
    | _, _ => none
  | [o, T, S], [d, x] => match ty T, ty S with
    | some t, some s => match src s x with
      | none => none
      | some x => cond (Nat.beq o (ptx% "rn"))
        (cond (t.isF && s.isF) (cond (t.is32 && s.is64) (putAs t d (.un .d2s x)) none) <|
         cond (t.isF && s.isI)
          (putAs t d (.un (match t.is64, s.isS with
            | true, true => .i2d s.w | true, false => .u2d s.w
            | false, true => .i2s s.w | false, false => .u2s s.w) x)) none) <|
        cond (t.isF && s.isF && Nat.beq t.w s.w)
          (cond (Nat.beq o (ptx% "rni")) (putAs t d (.un (cond t.is64 .drint .srint) x)) <|
           cond (Nat.beq o (ptx% "rmi")) (putAs t d (.un (cond t.is64 .dfloor .sfloor) x)) <|
           cond (Nat.beq o (ptx% "rzi")) (putAs t d (.un (cond t.is64 .dtrunc .strunc) x)) none) <|
        cond (Nat.beq o (ptx% "rzi") && t.isS && s.isF)
          (cond s.is64
            (putAs t d (sel (.bi .duno x x) (K (2^(t.w-1))) (.un (.d2iA t.w) x)))
            (cond t.is64 (putAs t d (sel (.bi .suno x x) (K (2^63)) (.un (.s2iA 64) x)))
              (putAs t d (.un (.s2iA 32) x)))) none
    | _, _ => none
  | _, _ => none

def move (N : Names) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match m, a with
  | [T], [d, x] => match ty T with
    | none => none
    | some t => cond t.isB
      (match d, x with
        | .two (.r x) (.r y), .d r => cond t.is64
          (some [.set t1 (R r), .set x (zx32 (R t1)), .set y (.bi .shr (R t1) (K 32))]) none
        | d, .two (.r x) (.r y) => cond t.is64
          (put t d (either (R x) (.bi .shl (R y) (K 32)))) none
        | d, .name n => cond t.is64 ((N.addr n).bind (put t d)) none
        | d, x => (src t x).bind (putAs t d)) none
  | _, _ => none

/-! ## All instructions -/

def multiply (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match m with
  | [x, T] =>
    cond (Nat.beq x (ptx% "rn")) (float2 T a .dmul .smul) <|
    cond (Nat.beq x (ptx% "lo")) (int2 T a .mul) <|
    cond (Nat.beq x (ptx% "hi")) (two T a fun t x y d => cond (t.isI && !t.isS)
      (putAs t d (cond t.is64 (.bi .mulhu x y) (.bi .shr (.bi .mul x y) (K 32)))) none) <|
    cond (Nat.beq x (ptx% "wide")) (two T a fun t x y d => cond (t.isI && t.is32)
      (match d with
        | .d r => some [.set r (cond t.isS (.bi .mul (sx32 x) (sx32 y)) (.bi .mul x y))]
        | _ => none) none) none
  | _ => none

/-- `d = a*b + c`, of numbers with one rounding, or the low half for integers. -/
def multiplyAdd (whole : Bool) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match m, a with
  | [o, T], [d, x, y, z] => match ty T with
    | none => none
    | some t => match src t x, src t y, src t z with
      | some x, some y, some z => cond whole
        (cond (Nat.beq o (ptx% "lo") && t.isI) (put t d (.bi .add (.bi .mul x y) z)) none)
        (cond (Nat.beq o (ptx% "rn") && t.isF)
          (putAs t d (.tr (cond t.is64 .dfma .sfma) x y z)) none)
      | _, _, _ => none
  | _, _ => none

def logic (o : Bi) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  match m with
  | [T] => two T a fun t x y d => cond t.isB (putAs t d (.bi o x y)) none
  | _ => none

/-- The number 1 of a type. -/
def unit (t : Ty) : Exp := K (cond t.is64 0x3ff0000000000000 0x3f800000)

/-- How many of the low `w` bits are 1. -/
def ones : Nat → Exp → Exp
  | 0, _ => K 0
  | w+1, x => .bi .add (ones w x) (both (.bi .shr x (K w)) (K 1))

/-- An instruction with a result, by its name, the parts after the name, and its operands. -/
def instruction (N : Names) (o : Nat) (m : List Nat) (a : List Arg) : Option (List Micro) :=
  cond (Nat.beq o (ptx% "ld")) (load N m a) <|
  cond (Nat.beq o (ptx% "st")) (store N.fn m a) <|
  cond (Nat.beq o (ptx% "mov")) (move N m a) <|
  cond (Nat.beq o (ptx% "fma")) (multiplyAdd false m a) <|
  cond (Nat.beq o (ptx% "mul")) (multiply m a) <|
  cond (Nat.beq o (ptx% "add")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "cc")) (withCarry T a .add .carry none)
        (arith m a .add .dadd .sadd)
    | _ => arith m a .add .dadd .sadd) <|
  cond (Nat.beq o (ptx% "sub")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "cc")) (withCarry T a .sub .borrow none)
        (arith m a .sub .dsub .ssub)
    | _ => arith m a .sub .dsub .ssub) <|
  cond (Nat.beq o (ptx% "setp")) (match m, a with
    | [c, T], [.p d, x, y] => match ty T with
      | none => none
      | some t => match src t x, src t y with
        | some x, some y => (compare c t x y).map fun e => [.set d e]
        | _, _ => none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "selp")) (match m, a with
    | [T], [d, x, y, .p c] => match ty T with
      | none => none
      | some t => match src t x, src t y with
        | some x, some y => putAs t d (sel (R c) x y)
        | _, _ => none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "and")) (logic .and m a) <|
  cond (Nat.beq o (ptx% "or")) (logic .or m a) <|
  cond (Nat.beq o (ptx% "xor")) (logic .xor m a) <|
  cond (Nat.beq o (ptx% "shl")) (match m with | [T] => shift T a true | _ => none) <|
  cond (Nat.beq o (ptx% "shr")) (match m with | [T] => shift T a false | _ => none) <|
  cond (Nat.beq o (ptx% "cvt")) (convert m a) <|
  cond (Nat.beq o (ptx% "neg")) (match m with
    | [T] => one T a fun t x d => cond t.isF (putSign t d (.un (cond t.is64 .dneg .sneg) x)) <|
        cond t.isS (put t d (.bi .sub (K 0) x)) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "abs")) (match m with
    | [T] => one T a fun t x d => cond t.isF (putSign t d (.un (cond t.is64 .dabs .sabs) x)) <|
        cond t.isS (put t d (sel (.bi .slt (withSign t x) (K 0)) (.bi .sub (K 0) x) x)) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "not")) (match m with
    | [T] => one T a fun t x d => cond t.isB (putAs t d (.bi .xor x (K (2^t.w - 1)))) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "min")) (match m with | [T] => choose T a false | _ => none) <|
  cond (Nat.beq o (ptx% "max")) (match m with | [T] => choose T a true | _ => none) <|
  cond (Nat.beq o (ptx% "div")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "rn")) (float2 T a .ddiv .sdiv) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "rcp")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "rn")) (one T a fun t x d => cond t.isF
        (putAs t d (.bi (cond t.is64 .ddiv .sdiv) (unit t) x)) none) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "sqrt")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "rn")) (float1 T a .dsqrt .ssqrt) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "copysign")) (match m with
    -- the sign of the first operand and the rest of the second one
    | [T] => two T a fun t x y d => cond t.isF (putAs t d
        (either (both x (K (2^(t.w-1)))) (both y (K (2^(t.w-1) - 1))))) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "addc")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "cc")) (withCarry T a .add .carry (some (R carryFlag))) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "subc")) (match m with
    | [x, T] => cond (Nat.beq x (ptx% "cc")) (withCarry T a .sub .borrow (some (R carryFlag))) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "mad")) (multiplyAdd true m a) <|
  cond (Nat.beq o (ptx% "clz")) (match m, a with
    | [T], [.r d, x] => match ty T with
      | none => none
      | some t => cond t.isB ((src t x).map fun x => [.set d (.un (.clz t.w) x)]) none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "popc")) (match m, a with
    | [T], [.r d, x] => match ty T with
      | none => none
      | some t => cond t.isB ((src t x).map fun x => [.set d (ones t.w x)]) none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "bfe")) (match m, a with
    | [T], [d, x, .int p, .int n] => match ty T with
      | none => none
      | some t => cond (t.isI && !t.isS && Nat.ble (p+n) t.w) ((src t x).bind fun x =>
          putAs t d (both (.bi .shr x (K p)) (K (2^n - 1)))) none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "rem")) (match m with
    | [T] => two T a fun t x y d => cond (t.isI && !t.isS)
        ((putAs t d (.tr .rem (K 0) x y)).map (.guard y :: ·)) none
    | _ => none) <|
  cond (Nat.beq o (ptx% "shf")) (match m, a with
    -- the upper half of the 64 bits `y, x`, shifted to the left
    | [l, w, T], [d, x, y, c] => match ty T with
      | none => none
      | some t => cond (Nat.beq l (ptx% "l") && Nat.beq w (ptx% "wrap") && t.is32 && t.isB)
        (match src t x, src t y, src t c with
          | some x, some y, some c =>
            let n := match c with
              | .const n => K (n % 32)
              | c => both c (K 31)
            let r := match c with
              | .const n => K (32 - n % 32)
              | _ => .bi .sub (K 32) n
            put t d (either (.bi .shl y n) (.bi .shr x r))
          | _, _, _ => none) none
    | _, _ => none) <|
  cond (Nat.beq o (ptx% "cvta")) (match m, a with
    | [s, T], [.d d, .d x] => cond ((Nat.beq s (ptx% "global") || Nat.beq s (ptx% "local")) &&
        Nat.beq T (ptx% "u64")) (some [.set d (R x)]) none
    | [x, s, T], [.d d, .d a] => cond (Nat.beq x (ptx% "to") && Nat.beq s (ptx% "local") &&
        Nat.beq T (ptx% "u64")) (some [.set d (R a)]) none
    | _, _ => none) none

-- `.shared` and `.const` have windows of their own
example : ([ptx% "global", ptx% "local", ptx% "shared", ptx% "const"].map fun s =>
    (instruction { fn := 0, tables := [] } (ptx% "cvta") [s, ptx% "u64"] [.d 1, .d 2]).isSome) =
      [true, true, false, false] := by decide +kernel

-- `ld.param` through a register: only 64 bits without an offset, and in a function that takes no
-- address of a parameter it is a fault whatever the register holds
example : ([(ptx% "b64", 0, Arg.d 1), (ptx% "b64", 8, .d 1), (ptx% "b32", 0, .r 1)].map
    fun (T, off, d) => (instruction { fn := 0, tables := [] } (ptx% "ld") [ptx% "param", T]
      [d, .mem (.d 2) off]).isSome) = [true, false, false] := by decide +kernel
example (d r : Nat) : ({ fn := 0, tables := [] } : Names).selected d r =
    [.guard (K 0), .set d (K 0)] := rfl

end AsIf.GPU.PTX64
