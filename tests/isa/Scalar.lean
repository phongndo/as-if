import AsIf.X86.Scalar

/-! Differential test of the executable model. Never imported by proofs. -/
open AsIf.X86 AsIf.X86.Scalar

def cases : List Op :=
  [.mov rdx rcx, .shr rdx 16, .shr rdx 32, .orImm rdx 64, .orImm rdx 0xffffff80,
   .bt rdx 16, .adc rdx 32767, .andImm rdx 0x7fffffff, .cmp rdx 0x7f800000,
   .cmovbe rdx rcx]

def check (a b flags : Nat) (results : List Nat) : IO Unit := do
  let s : Core := {
    reg := fun r => BitVec.ofNat 64 (if r = rdx then a else if r = rcx then b else 0)
    cf := flags.testBit 0, zf := flags.testBit 6, mem := fun _ => 0
    mxcsr := 0x1f80, rip := 0
  }
  let predicted := cases.flatMap fun op =>
    let t := step s op
    [(t.reg rdx).toNat, t.cf.toNat, t.zf.toNat]
  if predicted != results then
    throw <| IO.userError s!"input {a} {b} {flags}\nmodel {predicted}\nCPU {results}"

def main : IO Unit := do
  let input ← IO.getStdin
  for _ in [:1024] do
    let line ← input.getLine
    let some (a :: b :: flags :: out) := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw <| IO.userError "missing scalar observations"
    check a b flags out
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println s!"x86: {1024 * cases.length} register/CF/ZF observations matched"
