import AsIf.X86.DotTile

open AsIf.X86 AsIf.X86.Dot

/-! Keep the register just written in an array, to avoid re-evaluating
the full chain of FMAs each time a qword is split into dwords. -/
def materialize (s : State) (r : Nat) : State :=
  let v := (Array.range 16).map (s.z r)
  s.put r (fun i => v[i]?.getD 0)

def runOp (s : State) (op : Op) : State :=
  let t := step x86 s op
  match op with
  | .load r .. | .dot r .. | .shuf4 r .. | .shuf r .. | .plus r .. | .extract r ..
  | .widen r .. | .plusD r .. | .narrow r .. => materialize t r
  | _ => t

def simulate : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let (ops, e) ← decodeAt bytes pc
    let t := ops.foldl runOp s
    match e with
    | .ret => return { t with toCore := t.ret }
    | .jnz target next => simulate fuel (if t.zf then next else target) t

def initial (data : Array Nat) (k seed mode : Nat) : State :=
  let v := fun (i : Nat) => BitVec.ofNat 64 (seed+i)
  { reg := fun r =>
      match r.val with
      | 2 => BitVec.ofNat 64 k
      | 3 | 8 => v 0
      | 4 => 0x20000
      | 5 => v 1
      | 6 => BitVec.ofNat 64 (8*k)
      | 12 | 13 | 14 | 15 => v (r.val - 10)
      | _ => 0
    z := fun _ i => BitVec.ofNat 32 (seed >>> (32*(i%2)))
    cf := false, zf := false, mxcsr := BitVec.ofNat 32 mode, rip := 0
    mem := fun a => BitVec.ofNat 8 (data[a/2]?.getD 0 >>> (8*(a%2))) }

def snapshot (t : State) : List Nat :=
  let regs := [rax, rcx, rdx, rbx, rbp, rsi, rdi, 8, 9, 10, 12, 13, 14, 15]
  let vectors := (List.range 22).flatMap fun r =>
    (List.range 8).map fun i => (toDouble (t.z r) i).toNat
  regs.map (fun r => (t.reg r).toNat) ++ [t.cf.toNat, t.zf.toNat, t.mxcsr.toNat] ++ vectors ++
    [(t.reg rsp - 0x20000).toNat, t.rip.toNat]

def main : IO Unit := do
  let input ← IO.getStdin
  let lens := #[64, 128, 192, 576, 1536, 64]
  for i in [:21] do
    let line := (← input.getLine).trimAscii.toString
    if i == 0 && line == "skip" then
      IO.println "tile: skipped (requires AVX-512 F/DQ/BF16)"
      return
    let some (k :: seed :: mode :: raw) := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless k == lens[i/4]?.getD 0 && raw.length == 6*k+195 do
      throw <| IO.userError s!"malformed observation {i}"
    let s := initial (raw.take (6*k)).toArray k seed mode
    let some t := simulate (k/64 + 2) 0 s | throw <| IO.userError s!"no return at {i}"
    if i == 20 then
      for lane in [:8] do
        unless t.z 0 lane == (if lane%4 == 3 then 0x42800000 else 0) do
          throw <| IO.userError "last row isolation"
    let got := raw.drop (6*k)
    let want := snapshot t
    unless got == want do
      throw <| IO.userError s!"{i} k={k} model {want}\nCPU {got}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "tile: 21 decoded calls matched GPRs, CF/ZF, MXCSR, ZMM0..21, stack and return slot"
