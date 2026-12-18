import AsIf.X86.BF16Row

/-! Execute the byte decoder on the actual test inputs. The oracle for
these observations is a separate call to the linked assembly function. -/
open AsIf.X86 AsIf.X86.Packed

def base := 65

def checkedStep (n dst : Nat) (s : State) (op : Op) : Option State := do
  let read (a len : Nat) := base ≤ a && a+len ≤ base+4*n
  match op with
  | .load _ r d k =>
    for i in [:16] do
      if s.mask k i then guard (read (s.addr r d + 4*i) 4)
  | .store _ r d k =>
    for i in [:32] do
      if s.mask k i then
        let a := s.addr r d + 2*i
        guard (dst ≤ a && a+2 ≤ dst+2*n)
  | .cvtMem _ _ r d => guard (read (s.addr r d) 64)
  | _ => pure ()
  return step s op

def simulate (n dst : Nat) : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let (ops, last) ← decodeAt BF16Row.bytes pc
    let t ← ops.foldlM (checkedStep n dst) s
    match last with
    | .ret =>
      guard (t.reg rsp == 0x20000)
      return { t with toCore := t.ret }
    | .branch cc yes no => simulate n dst fuel (if taken t cc then yes else no) t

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
      else if a < 1152 then 0xa5 else 0 }

def snapshot (t : State) (n dst : Nat) : List Nat :=
  let gpr := [rax, rdi, rsi, rdx, rbx, rbp, 12, 13, 14, 15].map fun r =>
    (t.reg r).toNat
  let masks := [1, 2, 3, 4].map fun r =>
    (List.range 64).foldl (fun acc i => acc + ((t.k r i).toNat <<< i)) 0
  let vectors := [0, 1, 2, 3, 4].flatMap fun r =>
    (List.range 8).map fun i =>
      (List.range 4).foldl (fun acc j => acc + ((t.z r (4*i+j)).toNat <<< (16*j))) 0
  gpr ++ [t.cf.toNat, t.zf.toNat, t.mxcsr.toNat] ++ masks ++ vectors ++
    [(t.reg rsp - 0x20000).toNat, t.rip.toNat] ++
    (List.range n).map fun i => readLE t.mem (dst + 2*i) 2

def main : IO Unit := do
  let input ← IO.getStdin
  let layouts := #[769, base, base-3]
  for i in [:1932] do
    let l := (← input.getLine).trimAscii.toString
    if i == 0 && l == "skip" then
      IO.println "packed ISA: skipped (requires AVX-512 F/BW/BF16, BMI2)"
      return
    let some (n :: seed :: mode :: dst :: raw) := (l.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless n == i/12 && dst == layouts[i%3]?.getD 0 && raw.length == 59+2*n do
      throw <| IO.userError s!"malformed observation {i}"
    let s := initial (raw.take n).toArray seed mode dst
    let some t := simulate n dst 32 0 s | throw <| IO.userError s!"unsafe or no return at {i}"
    for a in [:1152] do
      if (a < dst || dst+2*n ≤ a) && t.mem a != s.mem a then
        throw <| IO.userError s!"frame mismatch at {i}, byte {a}"
    let want := snapshot t n dst
    let got := raw.drop n
    unless want == got do
      throw <| IO.userError s!"observation {i} n={n} seed={seed}\nmodel {want}\nCPU {got}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "x86: 1932 decoded calls matched GPR deltas, CF/ZF, MXCSR, k1..4, ZMM0..4, frame and return"
