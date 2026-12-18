import AsIf.Optimizations.BFOne.Packed

/-! Hardware differential test. The separately exposed wide FMA and the
compiled rows may each choose their own permitted quiet NaN. -/

open AsIf AsIf.Fused AsIf.BFOne AsIf.X86

local instance (f : Format) (a b c n : Nat) : Decidable (allowed f a b c n) := by
  unfold allowed propagate
  infer_instance

local instance (a b c : Word) (n : DWord) : Decidable (permitted a b c n) := by
  unfold permitted
  infer_instance

private def agrees (a b c want got : Nat) : Bool :=
  if want % 32768 ≤ 0x7f80 then got == want
  else decide (0x7fc0 ≤ got % 32768) && decide (allowed .bfloat16 a b c got)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut nanCount := 0
  let mut corrected := 0
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    let some (a::b::c::r::oracle::rows) := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"expected observation {i}"
    unless rows.length == 10 && (a :: b :: c :: oracle :: rows).all (· < 65536) && r < 2^32 do
      throw <| IO.userError s!"malformed observation {i}"
    let aw := BitVec.ofNat 16 a
    let bw := BitVec.ofNat 16 b
    let cw := BitVec.ofNat 16 c
    let n : DWord := if 0x7f800000 < r % 0x80000000 then BitVec.ofNat 32 r else 0x7fc00000
    let expected := fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 a)
      (read .bfloat16 b) (read .bfloat16 c)
    unless decide (permitted aw bw cw n) && n.toNat % 0x80000000 ≥ 0x7fc00000 &&
        (rn n aw bw cw).toNat == r && oracle == expected &&
        ((ir n aw bw cw).toNat :: (Packed.lane true n aw bw cw).toNat ::
         (Packed.lane (r%65536 == 32768) n aw bw cw).toNat ::
         rows).all (agrees a b c expected) do
      throw <| IO.userError s!"observation {i}: {line}, exact {expected}, wide {rn n aw bw cw}"
    if expected % 32768 > 0x7f80 then nanCount := nanCount + 1
    else if BF16.spec (BitVec.ofNat 32 r) != expected then corrected := corrected + 1
  unless (← input.getLine).isEmpty && 0 < nanCount && 0 < corrected do
    throw <| IO.userError "coverage or stream length"
  IO.println s!"bfone: 16384 binary32 FMAs, integer oracle and ten compiled rows matched, \
    {nanCount} NaNs, {corrected} corrections"
