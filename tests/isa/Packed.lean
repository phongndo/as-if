import AsIf.X86.BF16Row
import AsIf.X86.BF16MaskedCode

/-! Compare both byte decoders to calls of the linked assembly. The sets
of active accesses come from the decoder. They are checked independently
against the original input words, not observed as physical memory traffic. -/
open AsIf.X86 AsIf.X86.Packed

def base := 65

/-- Each bit names one element in the original input or output. Reject a
third read or second store instead of hiding duplicates in these sets. -/
structure Access where
  seen : Nat := 0
  twice : Nat := 0
  retry : Nat := 0
  written : Nat := 0
  deriving BEq, Repr

private def loadAt (n pc a : Nat) (x : Access) : Option Access := do
  guard (base ≤ a && a+4 ≤ base+4*n && (a-base)%4 == 0)
  let i := (a-base)/4
  let bit := 1 <<< i
  guard (!x.twice.testBit i)
  if pc == 0x140 then guard (x.seen.testBit i)
  return { x with
    seen := x.seen ||| bit
    twice := x.twice ||| (x.seen &&& bit)
    retry := if pc == 0x140 then x.retry ||| bit else x.retry }

private def checkedStep (n dst pc : Nat) (acc : State × Access) (op : Op) :
    Option (State × Access) := do
  let (s, before) := acc
  let mut x := before
  match op with
  | .load _ r d k =>
    for i in [:16] do
      if s.mask k i then x ← loadAt n pc (s.addr r d + 4*i) x
  | .cvtMem _ _ r d =>
    for i in [:16] do x ← loadAt n pc (s.addr r d + 4*i) x
  | .store _ r d k =>
    for i in [:32] do
      if s.mask k i then
        let a := s.addr r d + 2*i
        guard (dst ≤ a && a+2 ≤ dst+2*n && (a-dst)%2 == 0)
        let j := (a-dst)/2
        guard (!x.written.testBit j)
        x := { x with written := x.written ||| (1 <<< j) }
  | _ => pure ()
  return (step s op, x)

private def simulate (bytes : Code) (n dst : Nat) :
    Nat → Nat → State × Access → Option (State × Access)
  | 0, _, _ => none
  | fuel+1, pc, acc => do
    let (ops, last) ← decodeAt bytes pc
    let (t, x) ← ops.foldlM (checkedStep n dst pc) acc
    match last with
    | .ret =>
      guard (t.reg rsp == 0x20000)
      return ({ t with toCore := t.ret }, x)
    | .branch cc yes no =>
      simulate bytes n dst fuel (if taken t cc then yes else no) (t, x)

-- A full probe can produce signed zero exactly on exponent-zero inputs.
-- The old path reloads all of the first failing group then never probes
-- again. The masked path reloads just these positions in each full group.
private def expectedAccess (masked : Bool) (words : Array Nat) : Access := Id.run do
  let allBits := (1 <<< words.size) - 1
  let mut twice := 0
  for i in [:words.size/64*64] do
    if (words[i]! &&& 0x7f800000) == 0 then
      if masked then twice := twice ||| (1 <<< i)
      else if twice == 0 then twice := 0xffffffffffffffff <<< (i/64*64)
  return { seen := allBits, written := allBits, twice := twice
           retry := if masked then twice else 0 }

def initial (words : Array Nat) (seed mode dst : Nat) : State :=
  let v := fun (i : Nat) => BitVec.ofNat 64 (seed+i)
  { reg := fun r =>
      match r.val with
      | 0 | 3 => v 0
      | 2 => BitVec.ofNat 64 words.size
      | 4 => 0x20000
      | 5 => v 1
      | 6 => BitVec.ofNat 64 dst
      | 7 => BitVec.ofNat 64 base
      | 12 | 13 | 14 | 15 => v (r.val - 10)
      | _ => 0
    z := fun r i => BitVec.ofNat 16 ((v r.val).toNat >>> (16*(i%4)))
    k := fun r => (v r.val).toNat.testBit
    cf := seed.testBit 8, zf := seed.testBit 14
    mxcsr := BitVec.ofNat 32 mode, rip := 0
    mem := fun a =>
      if base ≤ a && a < base+4*words.size then
        let j := a - base
        BitVec.ofNat 8 (words[j/4]?.getD 0 >>> (8*(j%4)))
      else if a < 1728 then 0xa5 else 0 }

def snapshot (t : State) (n dst : Nat) : List Nat :=
  let gpr := [rax, rdi, rsi, rdx, rbx, rbp, 12, 13, 14, 15].map fun r =>
    (t.reg r).toNat
  let masks := [1, 2, 3, 4].map fun r =>
    (List.range 64).foldl (fun acc i => acc + ((t.k r i).toNat <<< i)) 0
  let vectors := [0, 1, 2, 3, 4, 5, 6].flatMap fun r =>
    (List.range 8).map fun i =>
      (List.range 4).foldl (fun acc j => acc + ((t.z r (4*i+j)).toNat <<< (16*j))) 0
  gpr ++ [t.cf.toNat, t.zf.toNat, t.mxcsr.toNat] ++ masks ++ vectors ++
    [(t.reg rsp - 0x20000).toNat, t.rip.toNat] ++
    (List.range n).map fun i => readLE t.mem (dst + 2*i) 2

-- Regenerate the complete matrix. A repeated input with the correct
-- length and number of records must not hide a missing lane or pattern.
private def fixture (sample seed i : Nat) : Nat :=
  if sample < 644 then
    let v := (seed+i*0x9e3779b9) % 2^32
    match sample%4 with
    | 0 => (v &&& 0x807fffff) ||| 0x40000000
    | 1 => if i < 64 then 0x7f800001 else if i%2 == 1 then 0 else 0x807fffff
    | 2 =>
      let j := v%393217
      let lows := #[0, 1, 0x7fff, 0x8000, 0x8001, 0xffff]
      if j == 393216 then 0x10000 else (j/6)*65536 + lows[j%6]!
    | _ => if i%3 == 1 then v &&& 0x807fffff else v
  else
    let ordinary := 0x3f000000 + i*7919
    let lane := (sample-644)%64
    match (sample-644)/64 with
    | 0 => if i == lane then (lane%2) <<< 31 else ordinary
    | 1 => if i == lane then 0 else if i == 127-lane then 0x80000000 else ordinary
    | 2 =>
      if i == 64+lane then 0x80010000
      else if i == 64+(lane ^^^ 32) then 0x10000 else ordinary
    | _ =>
      if sample == 852 then if i == 0 || i == 32 then 0 else ordinary
      else if i == 256 then 0x807fffff
      else if i%64 == 17*(i/64) && (sample-836).testBit (i/64) then 0x80010000
      else ordinary

private def mismatch (expected decoded : Access) (model cpu : List Nat) : Option String :=
  if expected != decoded then some "active accesses"
  else if model != cpu then some "machine state"
  else none

-- The final input puts +0 in lanes 0 and 32. In the original full loop,
-- change the first load to zero-masked k4 (seeded with 0xfffe), omitting
-- both rereads. In the retry block select k3 instead of k1, omitting lane
-- zero only. A missing zero comes back as zero. Require the same complete
-- final snapshot and rejection for the precise missing accesses.
private def controls (masked : Bool) (s : State) (dst : Nat) (expected : Access)
    (cpu other : List Nat) : IO Nat := do
  let mut rejected := 0
  let mutant := if masked then BF16Masked.bytes.set 0x15f 0xcb else BF16Row.bytes.set 0x97 0xcc
  let some (t, changed) := simulate mutant 64 dst 32 0 (s, {})
    | throw <| IO.userError "control did not decode and return"
  let finalState := snapshot t 64 dst
  let omitted := if masked then 1 else 1 + (1 <<< 32)
  let missing := { expected with twice := expected.twice - omitted
                                 retry := if masked then expected.retry - 1 else 0 }
  unless finalState == cpu && changed == missing &&
      mismatch expected changed finalState cpu == some "active accesses" do
    throw <| IO.userError s!"missing reread control failed, masked={masked}"
  rejected := rejected + 1
  if masked then
    -- Unmask the first retry load. It now reads all 16 dwords. Masked
    -- subtraction still merges only lane zero and later loads reuse
    -- the temporary, so even the final register file cannot expose it.
    let overread := BF16Masked.bytes.set 0x15f 0x48
    let some (u, excess) := simulate overread 64 dst 32 0 (s, {})
      | throw <| IO.userError "unmasked retry control did not return"
    let extra := { expected with twice := expected.twice ||| 0xfffe
                                 retry := expected.retry ||| 0xfffe }
    unless snapshot u 64 dst == cpu && excess == extra &&
        mismatch expected excess (snapshot u 64 dst) cpu == some "active accesses" do
      throw <| IO.userError "undetected 15-word overread"
    rejected := rejected + 1
  unless cpu.drop 75 == other.drop 75 &&
      mismatch expected expected cpu other == some "machine state" do
    throw <| IO.userError s!"alternate row control failed, masked={masked}"
  rejected := rejected + 1
  -- Challenge RAX, k1, ZMM5, stack delta, return address and output.
  for i in [0, 13, 57, 73, 74, 75] do
    let bad := cpu.set i (cpu[i]! ^^^ 1)
    unless mismatch expected expected cpu bad == some "machine state" do
      throw <| IO.userError s!"unrejected observation field {i}, masked={masked}"
    rejected := rejected + 1
  return rejected

def main : IO Unit := do
  let input ← IO.getStdin
  let layouts := #[1153, base, base-3]
  let mut cursor := 0xc001d00ddeadbeef
  let mut original := 0
  let mut maskedTotal := 0
  let mut wordsTotal := 0
  let mut rejected := 0
  for i in [:2559] do
    let l := (← input.getLine).trimAscii.toString
    if i == 0 && l == "skip" then
      unless (← input.getLine).isEmpty do throw <| IO.userError "data after skip"
      IO.println "packed ISA: skipped (requires AVX-512 F/BW/BF16, BMI2)"
      return
    let some (n :: seed :: mode :: dst :: raw) := (l.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    let sample := i/3
    if sample < 644 && i%3 == 0 then
      cursor := (cursor*6364136223846793005 + 1) % 2^64
    let length := if sample < 644 then sample/4 else if sample < 836 then 131
                  else if sample < 852 then 257 else 64
    let key := if sample < 644 then cursor else if sample < 852 then sample-644 else 0xfffa
    unless n == length && seed == key && mode == (0x1f80 ||| (seed &&& 0xe07f)) &&
        dst == layouts[i%3]! && raw.length == 150+3*n do
      throw <| IO.userError s!"malformed observation {i}"
    let words := (Array.range n).map (fixture sample seed)
    unless raw.take n == words.toList do throw <| IO.userError s!"changed input at {i}"
    wordsTotal := wordsTotal + n
    let s := initial words seed mode dst
    let row := (raw.drop n).take (75+n)
    let sparse := raw.drop (75+2*n)
    for masked in [false, true] do
      let bytes := if masked then BF16Masked.bytes else BF16Row.bytes
      let some (t, x) := simulate bytes n dst 32 0 (s, {})
        | throw <| IO.userError s!"unsafe access or no return at {i}, masked={masked}"
      for a in [:1728] do
        if (a < dst || dst+2*n ≤ a) && t.mem a != s.mem a then
          throw <| IO.userError s!"frame mismatch at {i}, byte {a}, masked={masked}"
      let expected := expectedAccess masked words
      let want := snapshot t n dst
      let got := if masked then sparse else row
      if let some reason := mismatch expected x want got then
        throw <| IO.userError s!"{reason} at {i}, masked={masked}\nexpected {repr expected}, decoded {repr x}\nmodel {want}\nCPU {got}"
      let count := ((List.range n).filter (x.twice.testBit ·)).length
      if masked then maskedTotal := maskedTotal + count else original := original + count
      if sample == 852 then
        let other := if masked then row else sparse
        rejected := rejected + (← controls masked s dst expected got other)
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  unless wordsTotal == 242544 && original == 70272 && maskedTotal == 15837 && rejected == 51 do
    throw <| IO.userError "incomplete packed corpus or controls"
  IO.println s!"x86: 2559 calls per BF16 row matched state, frame and return, {original} original and {maskedTotal} masked decoded rereads, {rejected} mutations rejected"
