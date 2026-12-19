import AsIf.X86.ISA.Semantics

open AsIf.X86 AsIf.X86.ISA

private def hexNib (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHexBytes (s : String) : Option (List Byte) := do
  let cs := s.toList
  guard (cs.length % 2 = 0)
  let rec go : List Char → Option (List Byte)
    | [] => some []
    | a :: b :: rest => do
      let hi ← hexNib a
      let lo ← hexNib b
      let more ← go rest
      return BitVec.ofNat 8 (16 * hi + lo) :: more
    | _ => none
  go cs

private def loadBytes (base : Nat) (bs : List Byte) (m : Memory) : Memory :=
  (List.zipIdx bs).foldl (fun mem (b, i) => writeByte mem (base + i) b) m

private def dumpBytes (m : Memory) (base n : Nat) : List Byte :=
  (List.range n).map fun i => m (base + i)

private def hexOfBytes (bs : List Byte) : String :=
  String.join (bs.map fun b =>
    let hi := b.toNat / 16
    let lo := b.toNat % 16
    let ch d := if d < 10 then Char.ofNat ('0'.toNat + d) else Char.ofNat ('a'.toNat + d - 10)
    String.ofList [ch hi, ch lo])

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut count := 0
  let mut totalBytes := 0
  repeat do
    let line ← stdin.getLine
    let line := line.trimAscii.toString
    if line.isEmpty then break
    let parts := line.splitOn " "
    if parts.length ≠ 8 then
      throw <| IO.userError s!"malformed line ({parts.length} fields): {line}"
    let name := parts[0]!
    let some outBytes := parts[1]!.toNat? | throw <| IO.userError s!"bad outBytes: {name}"
    let some maskBytes := parseHexBytes parts[2]! | throw <| IO.userError s!"bad mask: {name}"
    let maskVal := maskBytes.foldl (fun acc b => acc * 256 + b.toNat) 0
    let some code := parseHexBytes parts[3]! | throw <| IO.userError s!"bad code: {name}"
    let some inA := parseHexBytes parts[4]! | throw <| IO.userError s!"bad inA: {name}"
    let some inB := parseHexBytes parts[5]! | throw <| IO.userError s!"bad inB: {name}"
    let some inC := parseHexBytes parts[6]! | throw <| IO.userError s!"bad inC: {name}"
    let some expected := parseHexBytes parts[7]! | throw <| IO.userError s!"bad expected: {name}"
    let some (ops, term) := decodeAt code 0
      | throw <| IO.userError s!"decodeAt failed for {name}: {parts[3]!}"
    if term ≠ .ret then
      throw <| IO.userError s!"expected .ret for {name}, got {repr term}"
    let baseA := 0x10000
    let baseB := 0x20000
    let baseC := 0x30000
    let baseOut := 0x40000
    let baseSp := 0x50000
    let initMem : Memory :=
      let m0 : Memory := fun _ => BitVec.ofNat 8 0xaa
      let m1 := loadBytes baseA inA m0
      let m2 := loadBytes baseB inB m1
      let m3 := loadBytes baseC inC m2
      writeQ m3 baseSp (BitVec.ofNat 64 0xdeadbeefcafebabe)
    let initCore : Core := {
      reg := fun r =>
        if r = rdi then BitVec.ofNat 64 baseA
        else if r = rsi then BitVec.ofNat 64 baseB
        else if r = rdx then BitVec.ofNat 64 baseC
        else if r = rcx then BitVec.ofNat 64 baseOut
        else if r = ⟨8, by decide⟩ then BitVec.ofNat 64 maskVal
        else if r = rsp then BitVec.ofNat 64 baseSp
        else 0
      cf := false, zf := false, mem := initMem, rip := 0, mxcsr := BitVec.ofNat 32 0x1f80
    }
    let initState : Machine := {
      toCore := initCore, zmm := fun _ => ZVal.zero, k := fun _ => 0,
      sf := false, of := false, pf := false
    }
    let finalState := eval initState ops
    let actual := dumpBytes finalState.mem baseOut outBytes
    if actual ≠ expected then
      throw <| IO.userError
        s!"MISMATCH in {name} (mask={parts[2]!}):\n  hw  = {hexOfBytes expected}\n  isa = {hexOfBytes actual}"
    count := count + 1
    totalBytes := totalBytes + outBytes
  IO.println s!"x86-isa: {count} decoded AVX-512 kernels ({totalBytes} output bytes) matched Zen 5 hardware bit-for-bit"
