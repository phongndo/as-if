import AsIf.X86.LibraryRow

open AsIf.X86 AsIf.X86.Library

/-! Bounded differential observation of the loaded library symbol. Cache
updated vectors, avoiding repeated evaluation of the FMA chains. -/
def advance (s : State) (op : Op) : State :=
  let t := step Dot.x86 s op
  match op with
  | .load r .. | .pair r .. | .extract r .. | .plus r .. | .shufD r ..
  | .odds r .. | .addS r .. | .widenS r .. | .addD r .. | .narrowS r .. =>
    let v := (Array.range 16).map (t.z r)
    t.put r (fun i => v[i]?.getD 0)
  | _ => t

def simulate (bytes : Code) : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let (ops, e) ← decodeAt bytes pc
    let t := ops.foldl advance s
    match e with
    | .ret => return { t with toCore := t.ret }
    | .branch test yes no =>
      simulate bytes fuel (if taken t test then yes else no) (compare32 t test)

def initial (data : Array Nat) (k seed mode : Nat) : State :=
  let v := fun (i : Nat) => BitVec.ofNat 64 (seed+i)
  { reg := fun r =>
      match r.val with
      | 3 | 10 => v 0
      | 4 => 0x20000
      | 5 => v 1
      | 6 => 0x10000
      | 7 => BitVec.ofNat 64 ((seed / 2^32) * 2^32 + k)
      | 9 => BitVec.ofNat 64 (2*k)
      | 12 | 13 | 14 | 15 => v (r.val - 10)
      | _ => 0
    z := fun _ i => BitVec.ofNat 32 (seed >>> (32*(i%2)))
    cf := false, zf := false, mxcsr := BitVec.ofNat 32 mode, rip := 0
    mem := fun a => BitVec.ofNat 8 (data[a/2]?.getD 0 >>> (8*(a%2))) }

def snapshot (t : State) : List Nat :=
  let regs := [rax, rcx, rdx, rbx, rbp, rsi, rdi, 8, 9, 10, 12, 13, 14, 15]
  let vectors := (List.range 18).flatMap fun r =>
    (List.range 8).map fun i => (Dot.toDouble (t.z r) i).toNat
  regs.map (fun r => (t.reg r).toNat) ++
    [t.cf.toNat, t.zf.toNat, (project t.toCore).mxcsr.toNat] ++ vectors ++
    [readLE t.mem 0x1fff8 8, readLE t.mem 0x10000 4, (t.reg rsp - 0x20000).toNat, t.rip.toNat]

def main : IO Unit := do
  let binary ← IO.FS.readBinFile "build/ggml_vec_dot_bf16.text"
  unless binary.size == 613 do throw <| IO.userError "ggml symbol length"
  let bytes := binary.data.toList.map UInt8.toBitVec
  let input ← IO.getStdin
  let lens := #[64, 128, 192, 576, 1536]
  for i in [:40] do
    let line := (← input.getLine).trimAscii.toString
    if i == 0 && line == "skip" then
      IO.println "library: skipped (requires AVX-512 F/DQ/BF16)"
      return
    let some (k :: seed :: mode :: raw) := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless k == lens[i/8]?.getD 0 && raw.length == 2*k+165 do
      throw <| IO.userError s!"malformed observation {i}"
    let s := initial (raw.take (2*k)).toArray k seed mode
    let some t := simulate bytes (k/64 + 4) 0 s | throw <| IO.userError s!"no return at {i}"
    let got := raw.drop (2*k)
    let want := snapshot t
    unless got.length == want.length do throw <| IO.userError "snapshot length"
    for x in got, y in want, j in [:got.length] do
      unless x == y do throw <| IO.userError s!"{i} k={k} slot={j} model {y} CPU {x}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "library: 40 decoded calls matched GPRs, CF/ZF, MXCSR controls, ZMM0..17, stores and return"
