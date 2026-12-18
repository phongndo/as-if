import AsIf.X86.BF16Row

/-! Execute the byte decoder on the actual test inputs. The oracle for
these observations is a separate call to the linked assembly function. -/
open AsIf.X86 AsIf.X86.Packed

def simulate : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let (ops, last) ← decodeAt BF16Row.bytes pc
    let t := eval s ops
    match last with
    | .ret => return { t with toCore := t.ret }
    | .branch cc yes no => simulate fuel (if taken t cc then yes else no) t

def initial (words : Array Nat) (seed mode : Nat) : State :=
  let v := fun (i : Nat) => BitVec.ofNat 64 (seed+i)
  { reg := fun r =>
      match r.val with
      | 0 | 3 => v 0
      | 2 => BitVec.ofNat 64 words.size
      | 4 => 0x20000
      | 5 => v 1
      | 6 => 0x10000
      | 12 | 13 | 14 | 15 => v (r.val - 10)
      | _ => 0
    z := fun r i => BitVec.ofNat 16 ((v r.val).toNat >>> (16*(i%4)))
    k := fun r => (v r.val).toNat.testBit
    cf := seed.testBit 8, zf := seed.testBit 14
    mxcsr := BitVec.ofNat 32 mode, rip := 0
    mem := fun a => BitVec.ofNat 8 (words[a/4]?.getD 0 >>> (8*(a%4))) }

def snapshot (t : State) (n : Nat) : List Nat :=
  let gpr := [rax, rdi, rsi, rdx, rbx, rbp, 12, 13, 14, 15].map fun r =>
    (t.reg r).toNat - (if r = rsi then 0x10000 else 0)
  let masks := [1, 2, 3, 4].map fun r =>
    (List.range 64).foldl (fun acc i => acc + ((t.k r i).toNat <<< i)) 0
  let vectors := [0, 1, 2, 3, 4].flatMap fun r =>
    (List.range 8).map fun i =>
      (List.range 4).foldl (fun acc j => acc + ((t.z r (4*i+j)).toNat <<< (16*j))) 0
  gpr ++ [t.cf.toNat, t.zf.toNat, t.mxcsr.toNat] ++ masks ++ vectors ++
    (List.range n).map fun i => readLE t.mem (0x10000 + 2*i) 2

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:644] do
    let l := (← input.getLine).trimAscii.toString
    if i == 0 && l == "skip" then
      IO.println "packed ISA: skipped (requires AVX-512 F/BW/BF16, BMI2)"
      return
    let some (n :: seed :: mode :: raw) := (l.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless n == i/4 && raw.length == 57+2*n do
      throw <| IO.userError s!"malformed observation {i}"
    let s := initial (raw.take n).toArray seed mode
    let some t := simulate 32 0 s | throw <| IO.userError s!"no return at {i}"
    let want := snapshot t n
    let got := raw.drop n
    unless want == got do
      throw <| IO.userError s!"observation {i} n={n} seed={seed}\nmodel {want}\nCPU {got}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "x86: 644 decoded calls matched GPR deltas, CF/ZF, MXCSR, k1..4, ZMM0..4 and output"
