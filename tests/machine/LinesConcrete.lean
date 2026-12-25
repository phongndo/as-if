import AsIf.X86.Lines.CorrelateGroup
import AsIf.X86.Lines.CorrelateLine
import AsIf.X86.Lines.UniformGroup
import AsIf.X86.Lines.UniformLine
import AsIf.X86.Lines.CorrLanes
import AsIf.X86.Lines.RmsRows
import AsIf.X86.Lines.UniformGroups
import AsIf.AArch64.Lines.CorrelateGroup
import AsIf.AArch64.Lines.CorrelateLine
import AsIf.AArch64.Lines.UniformGroup
import AsIf.AArch64.Lines.UniformLine
import AsIf.AArch64.Lines.CorrCross
import AsIf.AArch64.Lines.CorrLanes
import AsIf.AArch64.Lines.RmsRows
import AsIf.AArch64.Lines.UniformGroups
import Std.Data.HashMap

/-!
Runs of loops of two images in the machine model of the proofs, on concrete arrays:

  lake env lean --run tests/machine/LinesConcrete.lean [RUNS]

Each case is a change of one instruction at which Lean gives up in `lines.py`, so that nothing is
known about the proof. The function runs with the same arrays in the image as it is and in the
changed one. The arrays are as the contract asks, and all their numbers are finite. The theorem says
which numbers the function gives, so one run that ends in another way shows that the theorem is false
for the changed image. This does not show that the proof refuses the change.

The status is 0 only if every change is in the image and gives another result in one of the runs, and
the image as it is returns, keeps the registers of the caller, and gives the means that are known for
one small input. Its other results are not compared with the Lean definition.
-/

open AsIf.Machine AsIf.Machine.Sym
open AsIf.Math64 (W64)

def mix (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

def random (a b : Nat) : W64 :=
  (mix (UInt64.ofNat (a * 0x9e3779b97f4a7c15 + b + 1))).toBitVec

/-- A number from 1 to 2, or its negative. -/
def double (a b : Nat) : W64 := (random a b &&& 0x800fffffffffffff#64) ||| 0x3ff0000000000000#64

/-- The same for the two singles of a word. -/
def singles (a b : Nat) : W64 := (random a b &&& 0x807fffff807fffff#64) ||| 0x3f8000003f800000#64

structure Image where
  arm : Bool
  off : Nat
  text : ByteArray
  romOff : Nat
  rom : ByteArray

def bytesOf (c : Chunk) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut n := c.data
  for _ in [0:c.size] do
    out := out.push (UInt8.ofNat (n % 256))
    n := n / 256
  return out

def Image.at (i : Image) (off : Nat) : Option UInt8 :=
  if i.off ≤ off && off < i.off + i.text.size then some (i.text.get! (off - i.off))
  else if i.romOff ≤ off && off < i.romOff + i.rom.size then some (i.rom.get! (off - i.romOff))
  else none

def loopX86 : Image := ⟨false, AsIf.X86.Lines.text.off, bytesOf AsIf.X86.Lines.text,
  AsIf.X86.Lines.rodata.off, bytesOf AsIf.X86.Lines.rodata⟩
def loopArm : Image := ⟨true, AsIf.AArch64.Lines.text.off, bytesOf AsIf.AArch64.Lines.text,
  AsIf.AArch64.Lines.rodata.off, bytesOf AsIf.AArch64.Lines.rodata⟩
def ndimageX86 : Image := ⟨false, AsIf.X86.Ndimage.text.off, bytesOf AsIf.X86.Ndimage.text,
  AsIf.X86.Ndimage.rodata.off, bytesOf AsIf.X86.Ndimage.rodata⟩
def ndimageArm : Image := ⟨true, AsIf.AArch64.Ndimage.text.off, bytesOf AsIf.AArch64.Ndimage.text,
  AsIf.AArch64.Ndimage.rodata.off, bytesOf AsIf.AArch64.Ndimage.rodata⟩

/-- `old` becomes `new` at `off`. -/
def Image.change (i : Image) (off : Nat) (old new : List Nat) : Option Image := Id.run do
  let mut text := i.text
  for ((a, b), k) in (old.zip new).zipIdx do
    if (i.at (off + k)).map (·.toNat) != some a then return none
    text := text.set! (off - i.off + k) (UInt8.ofNat b)
  return if old.length == new.length then some { i with text } else none

def imageBase : Nat := 0x10000000
def low : Nat := 0x20000000
def room : Nat := 0x1200
def start (arm : Bool) : Nat := low + 0x1100 + if arm then 0 else 8
def back : W64 := 0x30000000#64

def env : Env where
  base := BitVec.ofNat 64 imageBase
  size := 0x20000
  mode := fun _ => true
  nan1 := fun _ o _ => if o.res = .d then 0x7ff8000000000000#64 else 0x7fc00000#64
  nan2 := fun _ o _ _ => if o.res = .d then 0x7ff8000000000000#64 else 0x7fc00000#64
  nan3 := fun _ o _ _ _ => if o.res = .d then 0x7ff8000000000000#64 else 0x7fc00000#64
  junk := fun k r => random (k + 77) r
  ext := fun _ _ _ => False

structure Out where
  regs : Array W64
  memory : ByteArray
  steps : Nat

def word (m : ByteArray) (at' : Nat) : W64 :=
  BitVec.ofNat 64 <| (List.range 8).foldr (fun k n => 256 * n + (m.get! (at' + k)).toNat) 0

def write (m : ByteArray) (at' : Nat) (v : W64) : ByteArray :=
  (List.range 8).foldl (fun m k => m.set! (at' + k) (UInt8.ofNat (v.toNat / 256^k % 256))) m

def execute (i : Image) (c : Call) (args : List W64) (memory : ByteArray) (seed fuel : Nat) :
    Except String Out := do
  let mut regs : Array W64 := (Array.range 160).map (random seed)
  regs := regs.set! (if i.arm then 31 else 4) (BitVec.ofNat 64 (start i.arm))
  for ((r, _), a) in c.args.zip args do regs := regs.set! r a
  let mut m := memory
  if i.arm then regs := regs.set! 30 back else m := write m (start i.arm - low) back
  let dec : Decoder := if i.arm then AsIf.AArch64.Micro.decode else AsIf.X86.Micro.decode
  let mut pc : W64 := BitVec.ofNat 64 (imageBase + c.id)
  let mut known : Std.HashMap Nat Insn := {}
  let rd (a : Nat) : Bool := (low ≤ a && a < low + room) ||
    (imageBase ≤ a && (i.at (a - imageBase)).isSome)
  let wr (a : Nat) : Bool := low ≤ a && a < low + room
  for tick in [0:fuel] do
    if pc == _root_.back then return ⟨regs, m, tick⟩
    let off := pc.toNat - imageBase
    if pc.toNat < imageBase || (i.at off).isNone then throw s!"it goes to {pc}"
    let insn ← match known[off]? with
      | some n => pure n
      | none => match dec (window fun k => ((i.at (off + k)).getD 0).toNat) off with
        | none => throw s!"no instruction at {off}"
        | some n => pure n
    known := known.insert off insn
    let now := regs
    let there := m
    let s : State := {
      reg := fun r => now.getD r 0#64
      mem := fun a => BitVec.ofNat 8 <| UInt8.toNat <|
        if low ≤ a && a < low + room then there.get! (a - low)
        else if imageBase ≤ a then (i.at (a - imageBase)).getD 0 else 0
      rd, wr, pc, ctl := 0#64, tick }
    match insn.exec env s with
    | none => throw s!"a fault at {off}"
    | some t =>
      regs := (Array.range 160).map t.reg
      if insn.body.any fun | .store .. => true | _ => false then
        m := ByteArray.mk <| (Array.range room).map fun k => UInt8.ofNat (t.mem (low + k)).toNat
      pc := t.pc
  throw "no return after so many steps"

/-! ## Arrays that a contract allows -/

def structAt : Nat := 0
def weightsAt : Nat := 0x40
def inputAt : Nat := 0x100
def outputAt : Nat := 0xa00

/-- The registers and the memory, and the number of doubles in the output. -/
def uniform (lines k : Nat) (number : Nat → W64) : List W64 × ByteArray × Nat := Id.run do
  let size := 2 + k % 4
  let length := 2 + k % 3
  let mut m : ByteArray := ByteArray.mk <| (Array.range room).map fun j =>
    UInt8.ofNat ((random (k + 5) j).toNat % 128)
  for j in [0:lines * (size + length - 1)] do m := write m (inputAt + 8*j) (number j)
  return ([low + inputAt, low + outputAt, length, size].map (BitVec.ofNat 64), m, lines * length)

def correlate (lines k : Nat) (number : Nat → W64) : List W64 × ByteArray × Nat := Id.run do
  let kind := k % 3
  let size1 := 1 + k / 3 % 2
  let size2 := if kind == 0 then 2 - k / 3 % 2 else size1
  let length := if k % 2 == 0 then 9 else 2
  let mut m : ByteArray := ByteArray.mk <| (Array.range room).map fun j =>
    UInt8.ofNat ((random (k + 5) j).toNat % 128)
  m := write m structAt (BitVec.ofNat 64 (low + weightsAt + 8*size1))
  m := write m (structAt + 8) (BitVec.ofNat 64 size1)
  m := write m (structAt + 16) (BitVec.ofNat 64 size2)
  m := write m (structAt + 24) (#[0#64, 1#64, 0xffffffff#64][kind]!)
  for j in [0:size1 + size2 + 1] do m := write m (weightsAt + 8*j) (number (1000 + j))
  for j in [0:lines * (size1 + length + size2)] do m := write m (inputAt + 8*j) (number j)
  return ([low + inputAt + 8*(lines*size1), low + outputAt, length, low + structAt].map
    (BitVec.ofNat 64), m, lines * length)

/-- Random bytes, and then words at places. -/
def fill (k : Nat) (at' : List (Nat × List W64)) : ByteArray := Id.run do
  let mut m : ByteArray := ByteArray.mk <| (Array.range room).map fun j =>
    UInt8.ofNat ((random (k + 5) j).toNat % 128)
  for (a, vs) in at' do
    for (v, j) in vs.zipIdx do m := write m (a + 8*j) v
  return m

/-- The products of a block of rows, `Corr.Cross.pre`. -/
def cross (k : Nat) (number : Nat → W64) : List W64 × ByteArray × Nat :=
  let n := 1 + k % 4
  let step := n + k % 2
  let rows := 1 + k % 7
  let (m, w) := (0x100, 0x500)
  let numbers (b size : Nat) := (List.range size).map fun j => number (b + j)
  ([low + outputAt, low + m, low + w, step, rows, n].map (BitVec.ofNat 64),
    fill k [(m, numbers 0 (rows*step)), (w, numbers 100 (rows*step)), (outputAt, numbers 200 n)], n)

/-- Pairs of columns side by side, `Corr.Lanes.pre`. A count is at most 7, and the table has 12
numbers. The first row has the one column, and a later one may miss it. -/
def lanes (k : Nat) (number : Nat → W64) : List W64 × ByteArray × Nat := Id.run do
  let n := 1 + k % 4
  let step := n + k % 2
  let rows := 1 + k % 3
  let size := rows * step
  let (x, xone, vy, ok, one, table, count) := (0x100, 0x200, 0x300, 0x400, 0x500, 0x600, 0xf80)
  let numbers (b size : Nat) := (List.range size).map fun j => number (b + j)
  let bit (b j : Nat) : Bool := (random (k + b) j).toNat % 4 != 0
  let mut at' : List (Nat × List W64) := [
    (structAt, [low + x, low + xone, low + vy, low + ok, low + one, step, low + table, rows, n].map
      (BitVec.ofNat 64)),
    (x, numbers 0 size),
    (xone, (List.range size).map fun j => if j == 0 || bit 40 j then 1#64 else 0#64),
    (vy, numbers 100 size),
    (ok, (List.range size).map fun j => if bit 50 j then 0x3ff0000000000000#64 else 0#64),
    (one, (List.range size).map fun j => if bit 50 j then 1#64 else 0#64),
    (table, numbers 200 12),
    (count, (List.range n).map fun j => BitVec.ofNat 64 ((random (k + 60) j).toNat % 5))]
  for c in [0:5] do at' := at' ++ [(outputAt + 256*c, numbers (300 + 10*c) n)]
  return ([low + structAt, low + outputAt, low + count].map (BitVec.ofNat 64), fill k at', n)

/-- One or two groups of 16 lines in the buffers of SciPy, `UniformGroups.pre`, and some lines more.
The structs are at `structAt` and `weightsAt`. -/
def groups (k : Nat) (number : Nat → W64) : List W64 × ByteArray × Nat :=
  let size := 2 + k % 4
  let length := 2 + k % 3
  let count := 1 + k % 2
  let input := size + length - 1
  ([low + structAt, low + weightsAt, 16*count + k % 16, length, size].map (BitVec.ofNat 64),
    fill k [
      (structAt, [low + inputAt, 16, length, 0, size/2, size - 1 - size/2].map (BitVec.ofNat 64)),
      (weightsAt, [low + outputAt, 16, length, 0, 0, 0].map (BitVec.ofNat 64)),
      (inputAt, (List.range (16*count*input)).map number)], 16*count*length)

/-- A row of `n` singles, for the two sums of their squares. -/
def squares (n : Nat → Nat) (k : Nat) (_ : Nat → W64) : List W64 × ByteArray × Nat :=
  ([low + inputAt, n k].map (BitVec.ofNat 64),
    fill k [(inputAt, (List.range ((n k + 1)/2)).map (singles (k + 11)))], 0)

/-- 32 singles whose squares have the sum 32 + 2^-18 + 2^-19 + 2^-46, without an error in any order.
The mean is a little above the middle between two singles, and the lower bound of the function is
below it. So the function has to add the squares again. `eps` is 0. -/
def middle (k : Nat) (_ : Nat → W64) : List W64 × ByteArray × Nat :=
  let row : List Nat := [0x40800000, 0x40800000] ++ List.replicate 6 0x3a800000 ++ [0x34000000] ++
    List.replicate 23 0
  let at' (j : Nat) : Nat := row.getD ((j + 5*k) % 32) 0
  ([low + inputAt, low + outputAt, 32, 0].map (BitVec.ofNat 64),
    fill k [(inputAt, (List.range 16).map fun j =>
      BitVec.ofNat 64 (at' (2*j) + 2^32 * at' (2*j + 1)))], 16)

def differs (arm : Bool) (c : Call) (seed doubles : Nat) (good bad : Out) : Option String :=
  Id.run do
  let top := start arm - low
  for j in [0:doubles] do
    let (x, v) := (word bad.memory (outputAt + 8*j), word good.memory (outputAt + 8*j))
    if isNaN64 v then return none
    if x != v then return s!"output {j} is {x} and not {v}"
  for (r, _, bits) in c.res do
    let (x, v) := (bad.regs[r]! <<< (64 - bits), good.regs[r]! <<< (64 - bits))
    if isNaN64 v then return none
    if x != v then return s!"register {r} is {bad.regs[r]!} and not {good.regs[r]!}"
  for r in c.keep do
    if bad.regs[r]! != random seed r then return s!"register {r} is not kept"
  for k in [0:room] do
    if (k < top - c.frame || top ≤ k) && bad.memory.get! k != good.memory.get! k then
      return s!"byte {k} of the memory is another one"
  return none

structure Case where
  image : Image
  name : String
  call : Call
  make : Nat → (Nat → W64) → List W64 × ByteArray × Nat
  off : Nat
  old : List Nat
  new : List Nat

def x86 (name : String) (d : HCallee) (make : Nat → (Nat → W64) → List W64 × ByteArray × Nat)
    (off : Nat) (old new : List Nat) :
    Case := ⟨loopX86, name, d.call, make, off, old, new⟩
def arm (name : String) (d : HCallee) (make : Nat → (Nat → W64) → List W64 × ByteArray × Nat)
    (off : Nat) (old new : List Nat) :
    Case := ⟨loopArm, name, d.call, make, off, old, new⟩

/-- Changes at which Lean gives up. Three of the RMS mean are not here, because no numbers are known
for which they give another result: 0x221c and 0x222c on x86-64, and 0x3e1c on AArch64. -/
def cases : List Case := [
  x86 "UniformLine" AsIf.X86.Lines.UniformLine.self (uniform 1) 0x1eb9
    [0xc5, 0xeb, 0x5c, 0x14, 0xcf] [0xc5, 0xeb, 0x58, 0x14, 0xcf],
  x86 "CorrelateLine" AsIf.X86.Lines.CorrelateLine.self (correlate 1) 0x1d80
    [0xc5, 0xf3, 0x58, 0x0b] [0xc5, 0xf3, 0x5c, 0x0b],
  x86 "CorrelateGroup" AsIf.X86.Lines.CorrelateGroup.self (correlate 16) 0x1749
    [0xc4, 0x41, 0x2b, 0x58, 0x55, 0x00] [0xc4, 0x41, 0x2b, 0x5c, 0x55, 0x00],
  arm "UniformLine" AsIf.AArch64.Lines.UniformLine.self (uniform 1) 0x3b48
    [0x42, 0x38, 0x63, 0x1e] [0x42, 0x28, 0x63, 0x1e],
  arm "UniformGroup" AsIf.AArch64.Lines.UniformGroup.self (uniform 16) 0x37cc
    [0x9b, 0x3b, 0x7b, 0x1e] [0x9b, 0x2b, 0x7b, 0x1e],
  arm "CorrelateLine" AsIf.AArch64.Lines.CorrelateLine.self (correlate 1) 0x39e0
    [0x21, 0x28, 0x62, 0x1e] [0x21, 0x38, 0x62, 0x1e],
  arm "CorrelateGroup" AsIf.AArch64.Lines.CorrelateGroup.self (correlate 16) 0x3420
    [0x23, 0x04, 0x03, 0x6d] [0x21, 0x0c, 0x03, 0x6d],
  x86 "CorrelateGroup" AsIf.X86.Lines.CorrelateGroup.self (correlate 16) 0x17c4
    [0xc4, 0x41, 0x33, 0x59, 0x5c, 0x24, 0xf8] [0xc4, 0x41, 0x33, 0x59, 0x5c, 0x24, 0xf0],
  x86 "CorrelateGroup" AsIf.X86.Lines.CorrelateGroup.self (correlate 16) 0x1891
    [0xc4, 0x41, 0x2b, 0x5c, 0x55, 0xf8] [0xc4, 0x41, 0x2b, 0x5c, 0x55, 0xf0],
  x86 "CorrLanes" AsIf.X86.Lines.CorrLanes.self lanes 0x2118
    [0x4a, 0x03, 0x2c, 0xea] [0x4a, 0x2b, 0x2c, 0xea],
  arm "CorrCross" AsIf.AArch64.Lines.CorrCross.self cross 0x3bf0
    [0x41, 0x28, 0x61, 0x1e] [0x41, 0x38, 0x61, 0x1e],
  arm "CorrLanes" AsIf.AArch64.Lines.CorrLanes.self lanes 0x3d54
    [0xc5, 0x00, 0x05, 0x8b] [0xc5, 0x00, 0x05, 0xcb],
  arm "CorrLanes" AsIf.AArch64.Lines.CorrLanes.self lanes 0x3d1c
    [0x03, 0xff, 0xff, 0xb4] [0x03, 0xff, 0xff, 0xb5],
  ⟨ndimageX86, "UniformGroups", AsIf.X86.Ndimage.UniformGroups.self.call, groups, 0x10c6,
    [0x66, 0x41, 0x0f, 0x58, 0xc9], [0x66, 0x41, 0x0f, 0x5c, 0xc9]⟩,
  ⟨ndimageX86, "UniformGroups", AsIf.X86.Ndimage.UniformGroups.self.call, groups, 0x1227,
    [0x66, 0x45, 0x0f, 0x5c, 0xca], [0x66, 0x45, 0x0f, 0x58, 0xca]⟩,
  ⟨ndimageArm, "UniformGroups", AsIf.AArch64.Ndimage.UniformGroups.self.call, groups, 0x3ea0,
    [0x21, 0xd4, 0x71, 0x4e], [0x21, 0xd4, 0xf1, 0x4e]⟩,
  ⟨ndimageArm, "UniformGroups", AsIf.AArch64.Ndimage.UniformGroups.self.call, groups, 0x3f50,
    [0x31, 0xd6, 0xf3, 0x4e], [0x31, 0xd6, 0x73, 0x4e]⟩,
  x86 "SerialSum" AsIf.X86.Lines.SerialSum.self (squares (2 + · % 7)) 0x101d
    [0x48, 0xff, 0xc1] [0x48, 0xff, 0xc9],
  x86 "Tree" AsIf.X86.Lines.Tree.self (squares (32 + · % 40)) 0x1109
    [0xc5, 0xfa, 0x10, 0x40, 0x84] [0xc5, 0xfa, 0x10, 0x40, 0x88],
  x86 "Tree" AsIf.X86.Lines.Tree.self (squares (32 + · % 40)) 0x112b
    [0xc5, 0xfa, 0x10, 0x40, 0x8c] [0xc5, 0xfa, 0x10, 0x40, 0x90],
  x86 "Tree" AsIf.X86.Lines.Tree.self (squares (32 + · % 40)) 0x1149
    [0xc5, 0xfa, 0x10, 0x48, 0x94] [0xc5, 0xfa, 0x10, 0x48, 0x98],
  x86 "RmsRows" AsIf.X86.Lines.RmsRows.self middle 0x225a [0x75, 0x08] [0x74, 0x08],
  arm "RmsRows" AsIf.AArch64.Lines.RmsRows.self middle 0x3e50
    [0x61, 0x00, 0x00, 0x54] [0x60, 0x00, 0x00, 0x54]]

/-- 1.0, 2.0, 3.0 and so on. -/
def small (j : Nat) : W64 := AsIf.Math64.u32d (BitVec.ofNat 32 (j + 1))

def main (args : List String) : IO UInt32 := do
  let tries := (args.head?.bind (·.toNat?)).getD 12
  let mut status : UInt32 := 0
  -- The image as it is: the means of 2 numbers next to each other in 1, 2, 3 are 1.5 and 2.5.
  for (i, c) in [(loopX86, AsIf.X86.Lines.UniformLine.self.call),
      (loopArm, AsIf.AArch64.Lines.UniformLine.self.call)] do
    let (a, m, _) := uniform 1 0 small
    match execute i c a m 3 100000 with
    | .ok o =>
      let r := [word o.memory outputAt, word o.memory (outputAt + 8)]
      let right := r == [0x3ff8000000000000#64, 0x4004000000000000#64]
      IO.println s!"arm={i.arm}: the means are {r}, right: {right}"
      if !right then status := 1
    | .error e => IO.println s!"arm={i.arm}: {e}"; status := 1
  for d in cases do
    let i := d.image
    let at' := String.ofList (Nat.toDigits 16 d.off)
    let what := s!"{if i.arm then "arm64" else "x86"} {d.name} {at'}"
    let some j := i.change d.off d.old d.new
      | IO.println s!"{what}: OTHER BYTES ARE THERE"; status := 1; continue
    let mut said := s!"no difference in {tries} runs: unknown"
    let mut seen := false
    for k in [0:tries] do
      let (a, m, size) := d.make k (double (k + 11))
      match execute i d.call a m (k + 3) 100000 with
      | .error e => said := s!"THE IMAGE AS IT IS: {e}"; status := 1; break
      | .ok good =>
        if let some e := differs i.arm d.call (k + 3) size good good then
          said := s!"THE IMAGE AS IT IS: {e}"; status := 1; break
        let bad := match execute j d.call a m (k + 3) 100000 with
          | .error e => some e
          | .ok bad => differs i.arm d.call (k + 3) size good bad
        if let some e := bad then
          said := s!"refuted by run {k}, {good.steps} steps: {e}"; seen := true; break
    if !seen then status := 1
    IO.println s!"{what}: {said}"
    (← IO.getStdout).flush
  return status
