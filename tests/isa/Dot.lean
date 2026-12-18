import AsIf.X86.DotMerge

open AsIf.X86 AsIf.X86.Dot

def main : IO Unit := do
  let input ← IO.getStdin
  for i in [:16384] do
    let line := (← input.getLine).trimAscii.toString
    if i = 0 && line == "skip" then
      IO.println "dot: skipped (requires AVX-512 BF16)"
      return
    let some [c, a, b, d, s, w, t, r, n] := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"missing observation {i}"
    unless [c, a, b, d, s, r, n].all (· < 2^32) && [w, t].all (· < 2^64) do
      throw <| IO.userError s!"malformed observation {i}"
    let x := BitVec.ofNat 32 a
    let y := BitVec.ofNat 32 b
    let z := BitVec.ofNat 32 c
    let wide := x86.addD (x86.addD (x86.ext x) 0) (x86.ext y)
    let want := [(x86.dp z x y).toNat, (x86.add x y).toNat, (x86.ext x).toNat,
      wide.toNat, (x86.trunc wide).toNat, (x86.add (x86.add x 0) y).toNat]
    unless want == [d, s, w, t, r, n] && r == n do
      throw <| IO.userError s!"{i} c={c} a={a} b={b} predicted {want} observed {[d,s,w,t,r,n]}"
    if a == 0x80000000 && b == 0x80000000 && !(s == 0x80000000 && n == 0) then
      throw <| IO.userError "missing signed-zero witness"
  unless (← input.getLine).isEmpty do throw <| IO.userError "extra observations"
  IO.println "dot: 16384 hardware triples matched BF16 pairs, single add, widening and both merges"
