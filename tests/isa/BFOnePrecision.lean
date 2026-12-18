import AsIf.Optimizations.BFOne.Threshold

/-! Runtime differential check of the entire curve against the native
product scan. The symbolic `Census.errorsAt` theorem is independent of
this executable and its input stream. -/

open AsIf.BFOne.Census

def main : IO Unit := do
  let input ← IO.getStdin
  for p in [24:262] do
    let observed := (← input.getLine).trimAscii.toString
    let want := s!"{p} {count (p-24)}"
    unless observed == want do throw <| IO.userError s!"expected {want}, got {observed}"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra counts"
  IO.println "bfone: 238 intermediate precisions (24–261), entire error curve matched"
