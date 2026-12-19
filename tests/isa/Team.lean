import AsIf.X86.FixedWorkers

open AsIf.X86.Dot AsIf.X86.Dot.Panel AsIf.X86.Dot.Fixed.Product.Workers

private def get (b : ByteArray) (off : Nat) : Nat :=
  b[off]!.toNat + 256*(b[off+1]!.toNat + 256*(b[off+2]!.toNat + 256*b[off+3]!.toNat))

private def check (b : ByteArray) (off want : Nat) : IO Unit := do
  unless off+4 ≤ b.size do throw <| IO.userError s!"truncated at {off}"
  let actual := get b off
  unless actual == want do throw <| IO.userError s!"byte {off}: saw {actual}, expected {want}"

private def shapes : List (Nat × Shape) :=
  let small := [1,9,24].flatMap fun steps =>
    (List.range' 1 8).flatMap fun teamSize =>
      (List.range' 1 10).flatMap fun tiles =>
        (List.range' 1 9).map fun n =>
          (teamSize, Shape.mk (tiles * if n = 1 then 8 else 4) n steps 0)
  let large := [2,4,8].flatMap fun teamSize =>
    [Shape.mk 49152 1 9 0, ⟨576,64,9,0⟩, ⟨192,65,9,0⟩, ⟨1536,11,9,0⟩,
      ⟨576,32,24,0⟩].map (teamSize, ·)
  small ++ large

private def observe (b : ByteArray) (atByte nth : Nat) (d : Shape) : IO (Nat × Nat × Nat) := do
  let a : Fixed.Layout := ⟨if d.n = 1 then 8 else 4, min d.n 3, 64*d.steps⟩
  let p := if a.k ≤ 1024 then 4 else 2
  let mut atByte := atByte
  for value in [nth, d.m, d.n, a.k] do
    check b atByte value
    atByte := atByte+4
  let mut count := 0
  let mut empty := 0
  for j in [:nth] do
    let fromRow := cut d a nth j * a.m
    let toRow := cut d a nth (j+1) * a.m
    let mut expected := Array.replicate (d.m*d.n+2) 0xa5a5a5a5
    let mut tag := 0x3f000000
    if fromRow == toRow then empty := empty+1
    for t in job d a p nth j do
      count := count+1
      let sym := a.m*2^24+a.n*2^16+a.k
      for value in [2*a.k*Fixed.Product.rowBase a t,2*a.k*Fixed.Product.colBase d a t,a.k,sym] do
        check b atByte value
        atByte := atByte+4
      for l in Fixed.Product.lanes d a t do
        let idx := Fixed.Product.slot d a t l / 4
        unless fromRow ≤ idx%d.m && idx%d.m < toRow && expected[idx+1]! == 0xa5a5a5a5 do
          throw <| IO.userError "wrong ownership"
        expected := expected.set! (idx+1) (tag+l+1)
      tag := tag+16
    for value in [j, fromRow, toRow, 0] do
      check b atByte value
      atByte := atByte+4
    for value in expected do
      check b atByte value
      atByte := atByte+4
  return (atByte, count, empty)

private def mutations (b : ByteArray) (d : Shape) : IO Nat := do
  -- Three workers, four tile rows. First worker owns rows [0,4),
  -- including only one column in its second tile. Presence of
  -- foreign tags in this worker's private output must be observable.
  let output := 16+2*16+16
  let whereBad := [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,
                   output,output+4,output+4+4*4,output+4+4*d.m,output+4+4*d.m*3,b.size-1]
  for i in whereBad do
    let bad := b.set! i (b[i]! ^^^ 1)
    let ok ← try
      discard <| observe bad 0 3 d
      pure true
    catch _ => pure false
    if ok then throw <| IO.userError s!"unrejected mutation at {i}"
  return whereBad.length

def main : IO Unit := do
  let b ← (← IO.getStdin).readBinToEnd
  let mut off := 0
  let mut count := 0
  let mut workers := 0
  let mut empty := 0
  let mut stores := 0
  let mut rejected := 0
  for (n,d) in shapes do
    let (stop,c,e) ← observe b off n d
    if n == 3 && d.m == 16 && d.n == 4 then
      rejected := rejected + (← mutations (b.extract off stop) d)
    off := stop
    count := count+c
    workers := workers+n
    empty := empty+e
    stores := stores+d.m*d.n
  unless off == b.size && shapes.length == 2175 && rejected == 66 do
    throw <| IO.userError "wrong team stream"
  IO.println s!"teams: {shapes.length} shapes, {workers} workers ({empty} idle), {count} calls, {stores} output tags, {rejected} mutations rejected, {off} bytes"
