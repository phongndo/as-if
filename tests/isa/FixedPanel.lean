import AsIf.X86.FixedProduct

-- Compare the call sequence, symbol selection, and each surviving lane
-- with the source schedule. No actual BF16 computation in this observer.
open AsIf.X86 AsIf.X86.Dot AsIf.X86.Dot.Panel

private def get (b : ByteArray) (off : Nat) : Nat :=
  b[off]!.toNat + 256*(b[off+1]!.toNat + 256*(b[off+2]!.toNat + 256*b[off+3]!.toNat))

private def check (bytes : ByteArray) (off : Nat) (want : Nat) : IO Unit := do
  unless off+4 ≤ bytes.size do throw <| IO.userError s!"truncated at byte {off}"
  let got := get bytes off
  unless got == want do throw <| IO.userError s!"byte {off}: observed {got}, expected {want}"

private def paths : List (Char × Nat × Nat × Nat) :=
  [('B',4,2,10), ('C',4,3,10), ('D',6,2,10), ('E',8,1,1), ('F',12,1,1),
   ('L',4,3,10), ('M',4,3,10), ('N',12,1,10), ('U',8,1,10), ('O',1,1,1)]

private def shapes (r lo hi : Nat) : List Shape :=
  let small := [1,9,24].flatMap fun steps =>
    (List.range' 1 9).flatMap fun t =>
      (List.range' lo (hi-lo+1)).map fun n => Shape.mk (r*t) n steps 0
  let narrow := if lo = 1 then [⟨49152,1,9,0⟩,⟨576,1,24,0⟩] else []
  let wide := if hi > 1 then [⟨576,64,9,0⟩,⟨192,64,9,0⟩,⟨1536,64,9,0⟩,⟨576,64,24,0⟩] else []
  small ++ narrow ++ wide

private def layout (mode : Char) (d : Shape) : Fixed.Layout :=
  let k := 64*d.steps
  match mode with
  | 'B' => ⟨4,2,k⟩
  | 'D' => ⟨6,2,k⟩
  | 'E' => ⟨8,1,k⟩
  | 'F' => ⟨12,1,k⟩
  | 'N' | 'U' =>
    if d.n = 1 then ⟨if mode = 'N' then 12 else 8,1,k⟩
    else if d.n = 2 then ⟨4,2,k⟩ else ⟨4,3,k⟩
  | 'O' => ⟨1,1,k⟩
  | _ => ⟨4,3,k⟩

private def observe (b : ByteArray) (off : Nat) (mode : Char) (d : Shape) : IO (Nat × Nat) := do
  let a := layout mode d
  let direct := mode == 'O'
  let panel := if mode = 'L' then 1 else if mode = 'M' then d.m/4 else if a.k ≤ 1024 then 4 else 2
  let mut pos := off
  for x in [mode.toNat,d.m,d.n,a.k] do
    check b pos x
    pos := pos+4
  let calls := d.m/a.m * ((d.n+a.n-1)/a.n)
  let dst := pos + 16*calls
  check b dst 0xa5a5a5a5
  check b (dst+4+4*d.m*d.n) 0xa5a5a5a5
  let mut tag := 0x3f000000
  if direct then
    for (i,j) in grid d do
      let slot := address d i j
      for x in [2*a.k*i,2*a.k*j,a.k,slot] do
        check b pos x
        pos := pos+4
      tag := tag+1
      check b (dst+4+slot) tag
  else
    for t in Fixed.Product.schedule d a panel do
      let sym := a.m*2^24+a.n*2^16+a.k
      for x in [2*a.k*Fixed.Product.rowBase a t,2*a.k*Fixed.Product.colBase d a t,a.k,sym] do
        check b pos x
        pos := pos+4
      for l in Fixed.Product.lanes d a t do
        check b (dst+4+Fixed.Product.slot d a t l) (tag+l+1)
      tag := tag+16
  unless pos == dst do throw <| IO.userError "wrong number of calls"
  return (dst+4*(d.m*d.n+2), calls)

private def mutations (b : ByteArray) (mode : Char) (d : Shape) : IO Nat := do
  let reject (name : String) (bad : ByteArray) : IO Unit := do
    try
      discard <| observe bad 0 mode d
    catch _ => return
    throw <| IO.userError s!"fixed panel mutation accepted: {name}"
  let (stop, _) ← observe b 0 mode d
  unless b.size == stop do throw <| IO.userError "malformed control"
  let out := stop - 4 - 4*d.m*d.n
  reject "row offset" (b.set! 16 2)
  reject "column offset" (b.set! 20 2)
  reject "pitch argument" (b.set! 24 128)
  reject "tile symbol or direct destination" (b.set! 28 1)
  reject "call omitted" (b.extract 0 16 ++ b.extract 32 b.size)
  reject "start canary" (b.set! (out-1) 0)
  reject "end canary" (b.set! (b.size-1) 0)
  reject "wrong lane" (b.set! out 16)
  if d.n == 1 then return 8
  -- Two calls, a single tile row, and a final group owning one column.
  -- Rewrite each discarded prefix column separately with its second-call tag.
  let a := layout mode d
  unless d.m == a.m && d.n == a.n+1 do throw <| IO.userError "tail control shape"
  for j in [:a.n-1] do
    let mut bad := b
    for i in [:a.m] do
      bad := bad.set! (out+4*((j+1)*a.m+i)) (17+j*a.m+i).toUInt8
    reject "discarded prefix overwrote earlier column" bad
  return 8 + a.n-1

def main : IO Unit := do
  let data ← (← IO.getStdin).readBinToEnd
  let mut pos := 0
  let mut cases := 0
  let mut tiles := 0
  let mut rows := 0
  let mut words := 0
  let mut rejected := 0
  for (mode,r,lo,hi) in paths do
    for d in shapes r lo hi do
      let (stop, calls) ← observe data pos mode d
      if mode == 'O' then rows := rows + calls else tiles := tiles + calls
      let a := layout mode d
      if d.steps == 1 && d.m == a.m && (d.n == 1 || d.n == a.n+1) then
        rejected := rejected + (← mutations (data.extract pos stop) mode d)
      words := words + d.m*d.n
      cases := cases+1
      pos := stop
  unless pos == data.size do throw <| IO.userError "trailing data"
  unless cases == 1793 && tiles == 168965 && rows == 49863 && words == 1847355 &&
      rejected == 88 && pos == 10933700 do throw <| IO.userError "unexpected fixed panel corpus"
  IO.println s!"fixed panels: {cases} shapes, {tiles} tile and {rows} row calls, {words} output tags, {rejected} mutations rejected, {pos} bytes"
