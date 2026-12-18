import AsIf.Semantics.Rejected
import AsIf.Optimizations.Argmax

/- Replay the live proposal, rollback and subsequent choices. The
   rejected row offsets remain in the list given to Policy.accept. -/
open AsIf.Causal
open AsIf.Causal.Sequence (Bytes decode crop)

private def size (n : Nat) := 752 + 23052*n
private def vocab := 49152
private def stride := vocab*4

private def u (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat + 256*(b[i+1]!.toNat + 256*(b[i+2]!.toNat + 256*b[i+3]!.toNat))

private def state (b : ByteArray) (start n : Nat) : IO Bytes := do
  let bs := (b.extract start (start+size n)).toList.map UInt8.toBitVec
  let some _ ← pure (decode 192 30 n bs) | throw <| IO.userError "invalid KV snapshot"
  return bs

private def check (b : ByteArray) (atByte mode n last : Nat) : IO Nat := do
  let prompt := atByte+12
  let start := prompt+stride+size 1
  let full := start+n*stride
  let cut := full+size (n+1)
  let space := cut+size 2
  let digit := space+stride+size 3
  let ids := digit+stride+size 4
  unless ids+16 ≤ b.size && u b atByte == mode && u b (atByte+4) == n &&
      u b (atByte+8) == 28 && (List.range 4).map (fun i => u b (ids+4*i)) == [83,28,216,last] do
    throw <| IO.userError "bad header or IDs"
  let before ← state b (prompt+stride) 1
  let proposed ← state b full (n+1)
  let kept ← state b cut 2
  let three ← state b (space+stride) 3
  let four ← state b (digit+stride) 4
  unless crop 192 30 (n+1) 1 proposed == before && crop 192 30 (n+1) 2 proposed == kept &&
      crop 192 30 3 2 three == kept && crop 192 30 4 3 four == three do
    throw <| IO.userError "incorrect retained entries"
  let scores := fun atRow j => u b (atRow+4*j)
  for row in [prompt, start, space, digit] do
    for j in [:vocab] do
      if scores row j % 2^31 ≥ 0x7f800000 then throw <| IO.userError "nonfinite score"
  let choose := fun offset => Argmax.scan (Argmax.ranks .binary32 (scores offset)) vocab
  let policy : Policy Nat := ⟨choose, fun t => [0,2,4].contains t⟩
  let block := policy.accept prompt ((List.range n).map fun i => (28, start+stride*i))
  unless !block.halt && block.rows == [(28, start)] && block.next == start &&
      choose block.next == 216 && choose space == last do
    throw <| IO.userError "accepted IDs or reader choices changed"
  return ids+16

def main : IO Unit := do
  let b ← (← IO.getStdin).readBinToEnd
  let mut pos := 0
  for (mode,n,last) in [('S',2,34), ('0',2,33), ('2',2,34), ('U',2,34),
                        ('0',64,33), ('1',64,33), ('3',64,33), ('U',64,34)] do
    pos ← check b pos mode.toNat n last
  unless pos == b.size do throw <| IO.userError "trailing bytes"
  IO.println "rejection: 8 walks, 40 snapshots, 32 prefix crops, 1572864 finite score words"
