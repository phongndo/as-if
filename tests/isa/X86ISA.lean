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
  -- One lookup per buffer. Layering a closure per byte made each
  -- simulated vector read traverse almost the entire fixture.
  let a := bs.toArray
  fun i => if h : base ≤ i ∧ i - base < a.size then a[i-base]'h.2 else m i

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
  -- The pinned fields select the cases, never the prediction. In
  -- particular one repeated observation cannot stand in for a missing one.
  let inventory ← IO.FS.lines "tests/isa/zen5.vectors"
  unless inventory.size = 206 do throw <| IO.userError "wrong inventory size"
  for record in inventory do
    let raw ← stdin.getLine
    unless raw.endsWith "\n" do throw <| IO.userError s!"short stream at {count}"
    let line := (raw.dropEnd 1).toString
    let parts := line.splitOn " "
    unless parts.take 7 = (record.splitOn " ").take 7 do
      throw <| IO.userError s!"wrong instruction case at {count}"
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
    unless inA.length = 64 ∧ inB.length = 64 ∧ inC.length = 64 ∧
        maskBytes.length = 2 ∧ outBytes ∈ [2,32,64] ∧ expected.length = outBytes do
      throw <| IO.userError s!"wrong field width in {name}"
    unless code.getLast? = some 0xc3 ∧ (decodeAt code.dropLast 0).isNone do
      throw <| IO.userError s!"code must end at first ret for {name}"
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
      let m0 := writeQ (fun _ => BitVec.ofNat 8 0xaa) baseSp (BitVec.ofNat 64 0xdeadbeefcafebabe)
      let m1 := loadBytes baseA inA m0
      let m2 := loadBytes baseB inB m1
      loadBytes baseC inC m2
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
      toCore := initCore
      nearest := (by decide : BitVec.ofNat 32 0x1f80 &&& 0xe040 = 0)
      zmm := fun _ => ZVal.zero, k := fun _ => 0,
      sf := false, of := false, pf := false
    }
    let finalState := eval initState ops
    let actual := dumpBytes finalState.mem baseOut outBytes
    if actual ≠ expected then
      throw <| IO.userError
        s!"MISMATCH in {name} (mask={parts[2]!}):\n  hw  = {hexOfBytes expected}\n  isa = {hexOfBytes actual}"
    count := count + 1
    totalBytes := totalBytes + outBytes
  unless (← stdin.getLine).isEmpty do throw <| IO.userError "extra observations"
  unless count = 206 ∧ totalBytes = 9364 do throw <| IO.userError "wrong coverage"
  IO.println s!"x86-isa: {count} observations, {totalBytes} output bytes matched the model"
