import AsIf.X86.Pins

/-- Evaluation is only a bridge from the ELF checker to the two input
lists of the independently kernel-checked theorem. -/
def main : IO Unit := do
  for p in [0x79, 0x69] do
    IO.println (String.intercalate " " ((AsIf.X86.Pins.bytes p).map fun b => toString b.toNat))
