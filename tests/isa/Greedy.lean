import AsIf.Optimizations.Argmax

open AsIf AsIf.Causal

private def choose (r : Array Nat) : Nat :=
  Argmax.scan (Argmax.ranks .binary32 fun i => r[i]!) 32

def main : IO Unit := do
  let input ← IO.getStdin
  let mut total := 0
  let mut ends := 0
  let mut rejects := 0
  for i in [:2048] do
    let line := (← input.getLine).trimAscii.toString
    let some (n::budget::eog::kept::halt::next::data) := (line.splitOn " ").mapM String.toNat?
      | throw <| IO.userError s!"expected observation {i}"
    let ids := data.take n
    let picks := (data.drop n).take (n+1)
    let scores := (data.drop (2*n+1)).toArray
    unless n ≤ 8 && n ≤ budget && budget ≤ n+1 && eog < 32 && ids.all (· < 32) &&
        scores.size == (n+1)*32 &&
        scores.all (fun v => v < 2^32 && v % 2^31 < 0x7f800000) do
      throw <| IO.userError s!"bad observation {i}"
    let rows := (List.range (n+1)).map fun j => scores.extract (32*j) (32*(j+1))
    let p : Policy (Array Nat) := ⟨choose, (· == eog)⟩
    let b := p.accept rows.head! (ids.zip rows.tail)
    let decision := if b.halt || b.rows.length == budget then 0 else choose b.next + 1
    unless picks == rows.map choose && b.rows.length == kept && b.halt.toNat == halt &&
        decision == next do throw <| IO.userError s!"disagreement {i}"
    total := total + rows.length
    if b.halt then ends := ends + 1
    else if kept < n then rejects := rejects + 1
  unless (← input.getLine).isEmpty && ends > 0 && rejects > 0 && ends + rejects < 2048 do
    throw <| IO.userError "coverage or extra data"
  IO.println s!"greedy: 2048 walks, {total} native maxima, {ends} terminal, {rejects} rejected"
