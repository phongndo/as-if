import AsIf.Semantics.Sequence
import AsIf.Optimizations.Argmax

-- Differential check against the logical snapshots and rank selector.
-- The score rows come from the runtime, not from an assumed network.
open AsIf.Causal AsIf.Causal.Sequence

private def readState (b : ByteArray) (atByte n : Nat) : IO (Data 192) := do
  let size := 752 + 23052*n
  let bs := ((b.extract atByte (atByte+size)).toList.map UInt8.toBitVec)
  let some xs := decode 192 30 n bs | throw <| IO.userError s!"invalid snapshot at {atByte}"
  unless xs.length == 30 && xs.all (fun l => l.length == n) && encode n xs == bs do
    throw <| IO.userError "cache did not round trip"
  if atByte == 0 then
    let mutations := [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,56+59*780]
    for i in mutations do
      if (decode 192 30 n (bs.modify i (· ^^^ 1))).isSome then
        throw <| IO.userError s!"accepted metadata change at {i}"
    if (decode 192 30 n (bs ++ [0])).isSome || (decode 192 30 n bs.dropLast).isSome then
      throw <| IO.userError "accepted an extra or missing byte"
  return xs

private def score (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*(b[i+1]!.toNat + 256*(b[i+2]!.toNat + 256*b[i+3]!.toNat))

private def flat (xs : Data 192) :=
  xs.flatMap fun l => l.flatMap fun t => t.1.val ++ t.2.val

private def key (xs : Data 192) : Option Half := do
  let ts ← xs[6]?
  let e ← ts[1]?
  e.1.val[172]?

def main : IO Unit := do
  let b ← (← IO.getStdin).readBinToEnd
  let width := 49152
  let stride := 46856+4*width+69908
  let want := #[(216,0xc4db), (4138,0xc4da), (4138,0xc4da), (216,0xc4db),
                (4138,0xc4da), (216,0xc4db)]
  unless b.size == stride*want.size do throw <| IO.userError "bad observation size"
  let mut inputs := #[]
  for i in [:want.size] do
    let xs ← readState b (stride*i) 2
    let start := stride*i+46856
    let ys ← readState b (start+4*width) 3
    unless flat xs == flat (ys.map (·.take 2)) do
      throw <| IO.userError s!"committed cells changed in record {i}"
    let (id,word) := want[i]!
    unless (key xs).map BitVec.toNat == some word do
      throw <| IO.userError s!"wrong FP16 key at {i}"
    let scores := fun j => score b (start+4*j)
    let ranks := Argmax.ranks .binary32 scores
    for j in [:width] do
      if scores j % 2^31 ≥ 0x7f800000 then throw <| IO.userError "nonfinite score"
      if (if j < id then ranks j ≥ ranks id else ranks j > ranks id) then
        throw <| IO.userError s!"better or earlier score {j}"
    unless Argmax.scan ranks width == id do throw <| IO.userError s!"wrong choice at {i}"
    inputs := inputs.push (flat xs)
  for (i,j,n) in [(0,1,1),(2,3,1),(0,2,16510),(2,4,0),(0,5,0)] do
    unless ((inputs[i]!.zip inputs[j]!).countP fun (x,y) => x != y) == n do
      throw <| IO.userError s!"wrong distance between {i} and {j}"
  IO.println "sequence: 12 live snapshots, 20 rejected controls, 294912 finite scores, 6 choices"
