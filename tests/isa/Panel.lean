import AsIf.X86.PanelProduct

open AsIf.X86 AsIf.X86.Dot AsIf.X86.Dot.Panel

-- Check that the common preconditions are inhabited at an actual
-- product size, and at an odd tail with two aliased input matrices.
private def template (k a b : Nat) : State :=
  { reg := fun r => BitVec.ofNat 64 (match r.val with
      | 2 => k | 4 => 0x8000000 | 6 => b | 7 => a | _ => 0)
    z := fun _ _ => 0, cf := false, zf := false, mxcsr := 0x1f80, rip := 0
    mem := fun _ => 0 }

example : Shared ⟨1536,64,9,0x4000000⟩ (template 576 0x1000000 0x2000000) := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

example : Shared ⟨12,5,24,0x10000⟩ (template 1536 2 2) := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

private def samples : List Shape :=
  let small := [64,576,1024,1088,1536].flatMap fun k =>
    (List.range 9).flatMap fun r =>
      (List.range 8).map fun c => Shape.mk (4*r+4) (c+2) (k/64) 0
  small ++ [⟨576,64,9,0⟩, ⟨192,64,9,0⟩, ⟨1536,64,9,0⟩,
    ⟨576,64,24,0⟩, ⟨49152,3,9,0⟩]

private def get (b : ByteArray) (off : Nat) : Nat :=
  b[off]!.toNat + 256*(b[off+1]!.toNat + 256*(b[off+2]!.toNat + 256*b[off+3]!.toNat))

private def check (bytes : ByteArray) (off : Nat) (want : Nat) : IO Unit := do
  unless off+4 ≤ bytes.size do throw <| IO.userError s!"truncated at byte {off}"
  let got := get bytes off
  unless got == want do throw <| IO.userError s!"byte {off}: observed {got}, expected {want}"

private def observe (data : ByteArray) (off path : Nat) (d : Shape) : IO Nat := do
  let k := 64*d.steps
  let mut pos := off
  for x in [path,d.m,d.n,k] do
    check data pos x
    pos := pos+4
  let direct := path == 0
  let count := if direct then (calls d).length else (schedule d).length
  let dst := pos + 16*count
  check data dst 0xa5a5a5a5
  check data (dst+4+4*d.m*d.n) 0xa5a5a5a5
  let mut tag := 0x3f000000
  if direct then
    for (i,j) in calls d do
      let slot := address d i j
      for x in [2*k*i,2*k*j,k,slot] do
        check data pos x
        pos := pos+4
      tag := tag+1
      check data (dst+4+slot) tag
  else
    for t in schedule d do
      for x in [2*k*t.i,2*k*start d t,k,0xffffffff] do
        check data pos x
        pos := pos+4
      for l in lanes d t do
        check data (dst+4+slot d t l) (tag+l+1)
      tag := tag+8
  return dst + 4*(d.m*d.n+2)

-- Use the observed 4×3×64 records, including one overlapping tail. Mutate
-- only low bytes of offsets/tags where the rest of the word is unchanged.
private def controls (data : ByteArray) (off : Nat) (d : Shape) : IO Unit := do
  let reject (path : Nat) (name : String) (b : ByteArray) : IO Unit := do
    try
      discard <| observe b 0 path d
    catch _ => return
    throw <| IO.userError s!"panel mutation accepted: {name}"
  let mut pos := off
  for path in [:3] do
    let stop ← observe data pos path d
    let b := data.extract pos stop
    let out := b.size - 4 - 4*d.m*d.n
    unless (← observe b 0 path d) == b.size do throw <| IO.userError "panel control"
    if path == 0 then
      reject path "row destination" (b.set! 28 4)
    else
      reject path "row base" (b.set! 16 2)
      reject path "column base" (b.set! 36 0)
      reject path "length" (b.set! 24 128)
      reject path "missing second call" (b.extract 0 32 ++ b.extract 48 b.size)
      reject path "swapped lanes" ((b.set! out 2).set! (out+4) 1)
      -- The final tile's first four results (9..12) must be discarded.
      let mut bad := b
      for i in [:4] do bad := bad.set! (out+16+4*i) (9+i).toUInt8
      reject path "odd tail overwrote preceding column" bad
      reject path "end canary" (b.set! (b.size-1) 0)
    pos := stop

def main : IO Unit := do
  let data ← (← IO.getStdin).readBinToEnd
  let mut pos := 0
  let mut dots := 0
  let mut tiles := 0
  let mut tested := false
  for d in samples do
    if d.m == 4 && d.n == 3 && d.steps == 1 then
      controls data pos d
      tested := true
    for path in [:3] do
      pos ← observe data pos path d
    dots := dots + d.m*d.n
    tiles := tiles + d.m/4*((d.n+1)/2)
  unless pos == data.size do throw <| IO.userError "trailing panel data"
  unless tested && samples.length == 365 && dots == 371376 && tiles == 53016 && pos == 12121320 do
    throw <| IO.userError "unexpected panel corpus"
  IO.println s!"panels: {samples.length} shapes, {dots} direct calls, {tiles} calls per tile, all offsets and stored tags matched, 15 mutations rejected"
