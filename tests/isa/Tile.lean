import AsIf.X86.DotNarrow

open AsIf.X86 AsIf.X86.Dot

-- Break the high-half selector, SAE/rounding control, second addend,
-- low-half selector, or RET. Each must lose its decode certificate.
example : [0x26e, 0x278, 0x280, 0x287, 0x288].all (fun i =>
    let code := Narrow.bytes.set i (Narrow.bytes[i]! ^^^ (if i = 0x278 then 0x50 else 1))
    decide (decodeAt code 0x13c ≠ some (tree ++ Narrow.suffix, .ret))) = true := by
  decide +kernel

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

def simulate (code : Code) : Nat → Nat → State → Option State
  | 0, _, _ => none
  | fuel+1, pc, s => do
    let (ops, e) ← decodeAt code pc
    let t := ops.foldl runOp s
    match e with
    | .ret => return { t with toCore := t.ret }
    | .jnz target next => simulate code fuel (if t.zf then next else target) t

def initial (data : Array Nat) (k seed mode : Nat) (m := 4) (fixed := false) : State :=
  let v := fun (i : Nat) => BitVec.ofNat 64 (seed+i)
  { reg := fun r =>
      match r.val with
      | 1 | 9 | 10 => if fixed then v 0 else 0
      | 2 => BitVec.ofNat 64 k
      | 3 | 8 => v 0
      | 4 => 0x20000
      | 5 => v 1
      | 6 => BitVec.ofNat 64 (2*m*k)
      | 12 | 13 | 14 | 15 => v (r.val - 10)
      | _ => 0
    z := fun _ i => BitVec.ofNat 32 (seed >>> (32*(i%2)))
    cf := false, zf := false, mxcsr := BitVec.ofNat 32 mode, rip := 0
    mem := fun a => BitVec.ofNat 8 (data[a/2]?.getD 0 >>> (8*(a%2))) }

def snapshot (t : State) (count := 22) : List Nat :=
  let regs := [rax, rcx, rdx, rbx, rbp, rsi, rdi, 8, 9, 10, 12, 13, 14, 15]
  let vectors := (List.range count).flatMap fun r =>
    (List.range 8).map fun i => (toDouble (t.z r) i).toNat
  regs.map (fun r => (t.reg r).toNat) ++ [t.cf.toNat, t.zf.toNat, t.mxcsr.toNat] ++ vectors ++
    [(t.reg rsp - 0x20000).toNat, t.rip.toNat]

def fixedTiles : IO Unit := do
  let input ← IO.getStdin
  let mut calls := 0
  for (m, n) in [(4, 2), (4, 3), (6, 2), (8, 1), (12, 1)] do
    for k in [64, 576, 1536] do
      let name := s!"as_if_bf16_{m}x{n}_{k}"
      let code := (← IO.FS.readBinFile s!"build/{name}.text").data.toList.map UInt8.toBitVec
      for p in [:8] do
        let line := (← input.getLine).trimAscii.toString
        if calls == 0 && line == "skip" then
          IO.println "fixed: skipped (requires AVX-512 F/DQ/BF16)"
          return
        let some (rows :: cols :: len :: pattern :: seed :: mode :: raw) :=
            (line.splitOn " ").mapM String.toNat?
          | throw <| IO.userError s!"missing observation {name}/{p}"
        let count := (m+n)*k
        unless rows == m && cols == n && len == k && pattern == p &&
            mode == (0x1f80 ||| ((p%4) <<< 13) ||| (seed &&& 63)) && raw.length == count+275 do
          throw <| IO.userError s!"malformed observation {name}/{p}"
        let s := initial (raw.take count).toArray k seed mode m true
        let some t := simulate code (k/64+2) 0 s | throw <| IO.userError s!"no return {name}/{p}"
        if p ≥ 4 then
          for i in [:m*n] do
            let expected : DWord := match p with
              | 4 => BitVec.ofNat 32 (0x3f800000 + 0x800000*(i%m+12*(i/m)))
              | 5 => 0
              | 6 => 0xffc10000
              | _ => 0x3f800000
            unless t.z 0 i == expected do throw <| IO.userError s!"witness {name}/{p}, lane {i}"
        let got := raw.drop count
        let want := snapshot t 32
        unless got == want do
          throw <| IO.userError s!"{name}/{p} model {want}\nCPU {got}"
        calls := calls + 1
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println s!"fixed: {calls} decoded calls matched GPRs, CF/ZF, MXCSR, ZMM0..31, stack and return slot"

def main (args : List String) : IO Unit := do
  if args == ["fixed"] then return ← fixedTiles
  unless args.isEmpty do throw <| IO.userError "unexpected argument"
  let input ← IO.getStdin
  let lens := #[64, 128, 192, 576, 1536, 64]
  for i in [:24] do
    let line := (← input.getLine).trimAscii.toString
    if i == 0 && line == "skip" then
      IO.println "tile: skipped (requires AVX-512 F/DQ/BF16)"
      return
    let some (k :: seed :: mode :: raw) := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless k == (if i == 23 then 128 else lens[i/4]?.getD 0) && raw.length == 6*k+390 do
      throw <| IO.userError s!"malformed observation {i}"
    let s := initial (raw.take (6*k)).toArray k seed mode
    for (label, code, offset) in [("wide", bytes, 0), ("narrow", Narrow.bytes, 195)] do
      let some t := simulate code (k/64 + 2) 0 s | throw <| IO.userError s!"no return at {i}"
      if i ≥ 20 then
        for lane in [:8] do
          let expected : DWord := match i with
            | 20 => if lane%4 == 3 then 0x42800000 else 0
            | 21 => 0
            | 22 => 0xffc10000
            | _ => 0x3f800000
          unless t.z 0 lane == expected do
            throw <| IO.userError s!"{label}: witness {i}, lane {lane}"
      let got := (raw.drop (6*k+offset)).take 195
      let want := snapshot t
      unless got == want do
        throw <| IO.userError s!"{label} {i} k={k} model {want}\nCPU {got}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "tiles: 2 × 24 decoded calls matched GPRs, CF/ZF, MXCSR, ZMM0..21, stack and return slot"
