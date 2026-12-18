import AsIf.Optimizations.DivideWide
import AsIf.X86.PackedMemory

/-!
The two-accumulator BF16 dot used by the pinned x86 row kernel when k
is a multiple of 64. The schedule is stated for arbitrary deterministic
operations on words. `x86` supplies specific integer-grid operations for
the hardware tests. No associativity, commutativity, exact cancellation
or floating-point identities are needed to compare schedules.
-/

namespace AsIf.X86.Dot
open Fused

structure Arithmetic where
  dp : DWord → DWord → DWord → DWord
  add : DWord → DWord → DWord
  ext : DWord → QWord
  addD : QWord → QWord → QWord
  trunc : QWord → DWord

abbrev Vec := Nat → DWord

def halfSum (op : DWord → DWord → DWord) (offset : Nat) (x : Vec) : Vec :=
  fun i => op (x i) (x (i+offset))

/-- This is the order observed in the binary of the row routine. -/
def reduce (op : DWord → DWord → DWord) (x : Vec) : DWord :=
  halfSum op 1 (halfSum op 2 (halfSum op 4 (halfSum op 8 x))) 0

def finish (f : Arithmetic) (x y : DWord) : DWord :=
  f.trunc (f.addD (f.addD (f.ext x) 0) (f.ext y))

/-- x,y index *pairs* of BF16 inputs. Each step processes 64 elements.
`p = 0` selects the even groups of 32 and `p = 1` the odd groups. -/
def chain (f : Arithmetic) (x y : Vec) (p : Nat) : Nat → Vec
  | 0 => fun _ => 0
  | n+1 => fun i =>
    let j := 32*n + 16*p + i
    f.dp (chain f x y p n i) (x j) (y j)

def row (f : Arithmetic) (x y : Vec) (steps : Nat) : DWord :=
  finish f (reduce f.add (chain f x y 0 steps)) (reduce f.add (chain f x y 1 steps))

/-- Select one sign and payload. If both operands are NaNs, prefer
the first. Invalid operations without a NaN return indefinite. -/
def payload (f : Format) (a b other : Nat) :=
  if f.inf < a % f.sign then a ||| (f.n / 2)
  else if f.inf < b % f.sign then b ||| (f.n / 2)
  else other

def indefinite (f : Format) := f.sign + f.inf + f.n / 2

def addRN (f : Format) (a b : Nat) :=
  let nan := payload f a b (indefinite f)
  let sum := (read f a).add .nearest (read f b)
  write f .nearest nan (sum.scale f.q)

/-- DAZ on inputs and FTZ on outputs, retaining the sign of zero.
This operation is internal to VDPBF16PS, independent of MXCSR. -/
def flush (a : DWord) : DWord :=
  if a.toNat % 0x80000000 < 0x800000 then a &&& 0x80000000 else a

private def fma32 (c a b : DWord) : DWord :=
  let f := Format.binary32
  let nan := payload f a.toNat b.toNat (payload f c.toNat 0 (indefinite f))
  let input (x : DWord) := read f (flush x).toNat
  flush (BitVec.ofNat 32 (fma f .nearest nan (input a) (input b) (input c)))

/-- Intel SDM 325383-093US vol 2C, VDPBF16PS, table 5-4 and operation.
The upper BF16 pair is fused and rounded first, then the lower pair.
The low inputs thus have first choice of NaN payload. -/
def dp (c a b : DWord) : DWord :=
  let hi (x : DWord) := x &&& 0xffff0000
  fma32 (fma32 c (hi a) (hi b)) (a <<< 16) (b <<< 16)

def ext (x : DWord) : QWord :=
  let mag := 0x7ff8000000000000 ||| ((x.toNat % 0x800000) * 2^29)
  let nan := Format.binary64.pack (decide (0x80000000 ≤ x.toNat)) mag
  BitVec.ofNat 64 (Odd.widen Division.single.toExtension nan x.toNat)

def trunc (x : QWord) : DWord :=
  let mag := 0x7fc00000 ||| ((x.toNat % 0x10000000000000) / 2^29)
  let nan := Format.binary32.pack (decide (0x8000000000000000 ≤ x.toNat)) mag
  BitVec.ofNat 32 (Odd.shrink Division.single.toExtension nan x.toNat)

def x86 : Arithmetic where
  dp := dp
  add a b := BitVec.ofNat 32 (addRN .binary32 a.toNat b.toNat)
  ext := ext
  addD a b := BitVec.ofNat 64 (addRN .binary64 a.toNat b.toNat)
  trunc := trunc

/-- The alternative, one-accumulator order, in groups of 32 inputs. -/
def singleChain (f : Arithmetic) (x y : Vec) : Nat → Vec
  | 0 => fun _ => 0
  | n+1 => fun i =>
    let j := 16*n + i
    f.dp (singleChain f x y n i) (x j) (y j)

def single (f : Arithmetic) (x y : Vec) (groups : Nat) : DWord :=
  reduce f.add (singleChain f x y groups)

def witnessA : Vec
  | 0 => 0x4580
  | 16 => 0x3f80
  | 32 => 0xc580
  | _ => 0

def witnessB : Vec
  | 0 | 32 => 0x4580
  | 16 => 0x3f80
  | _ => 0

/-- At k=128 only three products are nonzero: 2²⁴, 1, −2²⁴, in lane 0.
With one chain the second product is lost in a tie. -/
theorem different :
    row x86 witnessA witnessB 2 = 0x3f800000 ∧
    single x86 witnessA witnessB 4 = 0 := by decide +kernel

/-- The 6×4×64 dispatch counterexample. Products 2²⁴ and −2²⁴ occupy
different lanes of the first vector. Only the first lane of the second
vector contributes 1. The separate reduction cancels before the merge. -/
theorem short_difference :
    let x : Vec := fun i => match i with
      | 0 => 0x4580 | 1 => 0xc580 | 16 => 0x3f80 | _ => 0
    let y : Vec := fun i => match i with
      | 0 | 1 => 0x4580 | 16 => 0x3f80 | _ => 0
    row x86 x y 1 = 0x3f800000 ∧ single x86 x y 2 = 0 := by decide +kernel

end AsIf.X86.Dot
