import AsIf.Observations

/-!
Execute the same definitions used in the theorems. Each line gives the test
coordinates and the observed words, transition keys or complete probe paths.
The independent reader checks coverage as well as the answers.
-/

open AsIf

private def emit (name : String) (fields : List Nat) : IO Unit :=
  IO.println (name ++ " " ++ String.intercalate " " (fields.map toString))

section Messages

open BFOne.Message

private def converted (x : X86.DWord) : IO Unit := do
  let word := X86.neBF16 x
  let reply := (BF16.Observed.guard word).getD 65536
  emit "bf16" [x.toNat, word.toNat, BF16.spec x, reply, (BF16.Observed.correction x).val]

private def conversions : IO Unit := do
  for z in [0, 32768] do
    for k in [:129] do
      converted (BitVec.ofNat 32 (z*65536 + k*65535))
  -- Exercise every high half including signed zeros, tiny values and NaNs.
  for top in [:65536] do
    let low := #[0x7fff, 0x8000, 0x8001, 0xffff][top % 4]!
    converted (BitVec.ofNat 32 (top*65536 + low))

private def evaluate (t : Inputs) : List Nat :=
  let w := wideResult 0x7fc00000 t
  let c := (side t).toNat
  let up := BFOne.hint w (side t)
  [t.1.toNat, t.2.1.toNat, c, w.toNat, target 0x7fc00000 t, decode w (encode c),
   up.toNat, (BFOne.recover w up).toNat]

private def exchange (t : Inputs) (n : X86.DWord := 0x7fc00000) : IO Unit := do
  let w := wideResult n t
  let p := BFOne.rn n t.1 t.2.1 0
  let c := side t
  let tag := signTag c
  let row := Preview.row (Preview.index w) (Preview.negative w)
  let protocol := fun m : Nat =>
    let k := 53/m + 1
    let pos : 0 < k := Nat.succ_pos _
    let q := Preview.request k m pos w
    let r := Preview.reply m q c
    [q.val, r.val, Preview.recover pos w r]
  emit "preview" ([t.1.toNat, t.2.1.toNat, c.toNat, n.toNat, p.toNat, tag.val, w.toNat,
    target n t, withProduct w p tag, row] ++ (List.range 54).flatMap fun j => protocol (j+1))

private def protocols : IO Unit := do
  -- All rows of the lower bound, including the compensating product.
  for s in [:2] do
    for g in [:27] do
      let make := factors (9*g+18) s
      exchange (make false 0)
      for j in [:g+1] do
        exchange (make false (power 0 j))
        exchange (make false (power 1 j))
      if g+1 < 27 then exchange (make true (power s (g+1)))
  -- Both parities and signs at the same exponent, and the carry across
  -- a binade. Check exceptional inputs using low-only NaN payloads.
  for a in ([0x0940, 0x8940, 0x3fc0, 0x08e0, 0x88e0] : List X86.Word) do
    for c in [0, 0x8000, 1, 0x8001] do
      exchange (a, if a.toNat%32768 = 0x08e0 then 0x3f94 else 0x3f83, c)
  exchange (0x08a9, 0x3fe7, 0x0180)
  exchange (0x3f80, 0x3fff, 0x3b80)
  exchange (0x3f80, 0x3f80, 0xbf80)
  exchange (0x8000, 0x3f80, 0x8000)
  exchange (0x7f80, 0, 1) 0xff800001
  exchange (0x7f80, 0x3f80, 0xff80) 0x7f800001
  exchange (0x7f80, 0x3f80, 0)

private def messages : IO Unit := do
  for i in [:clique.length] do
    for b in clique.drop (i+1) do
      let (x, y) := witnesses clique[i]! b
      emit "fma-collision" (evaluate x ++ evaluate y)
  -- Cover all addends in blocks with unrelated signs and magnitudes.
  -- The odd stride permutes 16-bit words. Include the maximal block too.
  for j in [:5960] do
    let cs := fun i : Fin 11 =>
      BitVec.ofNat 16 (if j = 5959 then 0xf200 else (11*j + i.val)*40503)
    let p := packed11 cs
    emit "pack" (j :: p.toNat :: (List.finRange 11).map fun i => (unpack11 p i).val)

end Messages

section Means

open Optimizations Optimizations.ObservedMean

private def code : Option Bool → Nat
  | some b => b.toNat
  | none => 2

private def pairAndTriplet : IO Unit := do
  for (row, k) in [([0x3fb504f3, 0x3a000000], 0x3f800000),
                   ([0x3f800000, 0x3a5b6186, 0x323504f4], 0x3eaaaab2),
                   ([0x3f800000, 0x3a5b6186, 0x323504f4], 0x3eaaaab3)] do
    let ys := row.drop 1 ++ row.take 1
    let t := (ys.map SquareMean.term).foldl (IEEE754.fadd Format.binary64 .rn 0) 0
    let r := guard row.length t [] (.le k)
    let fallback := fun _ : Unit => observe [] (.le k) (SquareMean.reference row)
    emit "mean" [row.length, k, t, SquareMean.reference row, SquareMean.reference ys,
      code r, (Observation.finish r fallback).toNat]

private def programs : List (List Preimage.Op) :=
  [[], [.root], [.times ⟨3,7,by decide,by decide⟩, .root, .times ⟨5,2,by decide,by decide⟩]]

private def filters : List AsIf.Filter :=
  [.le 0, .gt 0x007fffff,
   .both (.le 0x3f800001) (.gt 0x3f800000),
   .either (.le 1) (.gt 0x7f7fffff),
   .branch (.le 7) (.le 9) (.either (.gt 7) .ord),
   .both (.le 0x7f800000) (.gt 0x7f800000)]

private def means : IO Unit := do
  pairAndTriplet
  for n in [1, 3, 1024, 2^29, 2^53-1, 2^53] do
    for (ops, i) in programs.zipIdx do
      for (f, j) in filters.zipIdx do
        let tab := table n ops f
        let rows := tab.rows ++ [tab.last]
        emit "table" ([n, i, j] ++ rows.flatMap fun (k, b) => [k, b.toNat])
        let tree := decision n ops f
        let edges := tree.tests
        -- Both sides of each transition, including the last refusal.
        let probes := 0 :: edges.flatMap (fun k => [k, k+1])
        emit "thresholds" ([n, i, j, tree.depth] ++ edges ++ probes.flatMap fun t =>
          [code (ThresholdTree.run t tree), ThresholdTree.steps t tree])
        for (k, _) in rows do
          for t in [k-(n-1), k, min (k+1) tab.last.1, min (k+n) tab.last.1] do
            let result := match tab.resolve (lower n t) (upper n t) with
              | .error edge => [0, edge]
              | .ok b => [1, b.toNat]
            let r := guard n t ops f
            emit "resolve" ([t, (tab.toFilter.atRank t).toNat, code r,
              code (ThresholdTree.run t tree)] ++ result)

end Means

section Softmax

open MathCore SoftmaxArgmax

private def row (xs : List W) (m : Nat) : IO Unit := do
  let k := first xs
  let p := xs[k]!
  let d := serial xs p
  let ys := normalized xs p d
  let (a,b) := candidates xs p
  let code := Prefix.encode m (xs.take m, p, k)
  let scaled := Reciprocal.scaled xs p (fdiv one d)
  let some best := Scan.scan xs | throw (IO.userError "scan rejected finite logits")
  let binary := match xs with
    | [x,y] => (direct x y).toNat
    | _ => xs.length
  emit "serial" ([xs.length, m, k, d.toNat, tag d, a, b, first ys, choose xs p,
    (PeakTest.guard xs.length k p).getD xs.length, PeakTest.decideRow xs p,
    binary, Prefix.cost m, code.val, best.word.toNat, best.index, best.count,
    (Row.evaluate .divide xs).getD xs.length,
    (Row.evaluate .reciprocal xs).getD xs.length, first scaled,
    (Reciprocal.guard k p).getD xs.length] ++ xs.map BitVec.toNat ++
    (xs.map (weight p)).map BitVec.toNat ++ ys.map BitVec.toNat ++ scaled.map BitVec.toNat)
  for n in [:xs.length+1] do
    let side := (xs.take n, p, k)
    let subtotal := serial (xs.take n) p
    let view := (p,k,subtotal,xs.drop n)
    let v := Prefix.encode n side
    let w := Reciprocal.Streaming.encode n side
    let (i,j) := Prefix.recover n subtotal v
    emit "prefix" [n, subtotal.toNat, Prefix.cost n, v.val, i, j, Prefix.decode n view v,
      Reciprocal.Streaming.cost n, w.val, Reciprocal.Streaming.recover n subtotal w,
      Reciprocal.Streaming.decode n view w]

private def online (x y z : W) : IO Unit := do
  let a := fun i : Nat => if i = 0 then x else (0xc3000000 : W)
  let b := fun i : Nat => if i = 8 then y else (0xc3000000 : W)
  let c := fun i : Nat => if i = 4 then z else (0xc3000000 : W)
  let schedules : List (Online.Chunks × List Online.Chunks) :=
    [(⟨a,[b,c]⟩,[]), (⟨a,[b]⟩,[⟨c,[]⟩]), (⟨a,[]⟩,[⟨b,[c]⟩]),
      (⟨a,[]⟩,[⟨b,[]⟩,⟨c,[]⟩])]
  for (start, rest) in schedules do
    let xs := Online.row start rest
    let (p,d) := Online.fold as_if_expf_cr start rest
    let direct := normalized xs p d
    let scaled := Reciprocal.scaled xs p (fdiv one d)
    emit "online" ([x.toNat,y.toNat,z.toNat,start.rest.length,rest.length,p.toNat,d.toNat,
      first direct, first scaled, (Row.evaluate .reciprocal xs).getD xs.length] ++
      direct.map BitVec.toNat ++ scaled.map BitVec.toNat)

/-- Include out-of-order weights and late ties. Unlike the logits above
these words do not depend on the accuracy of any exponential. -/
private def masks : IO Unit := do
  let weights : List W := [one,prevOne,one-2,one-7,one-8,0]
  let denominators : List W := [one,0x403ffffe,0x403fffff,0x7e7fffff,0x7e800000]
  for d in denominators ++ (List.range 8).map large do
    let r := fdiv one d
    for a in weights do
      for b in weights do
        for c in weights do
          let ws := [a,b,c]
          if one ∈ ws then
            let direct := Mask.divide ws d
            let scaled := Mask.scale ws r
            emit "mask" ([d.toNat,a.toNat,b.toNat,c.toNat,Mask.firstSet direct,
              Mask.firstSet scaled] ++ (direct ++ scaled).map Bool.toNat)

private def softmax : IO Unit := do
  for xs in ([[], [0x7f800000], [0,0xff800000], [0x7fc00000,1],
      [0x80000000,0x7f800001,0]] : List (List W)) do
    emit "invalid" ([xs.length, (Row.evaluate .divide xs).isNone.toNat,
      (Row.evaluate .reciprocal xs).isNone.toNat] ++ xs.map BitVec.toNat)
  for x in ([0,0x80000000,0xff7fffff] : List W) do
    row [x] 0
  for (x,y) in ([(0,0x80000000), (0x80000000,0), (0x007fffff,0x00800000),
      (0x80800000,0x807fffff), (0x80000001,1), (0x3e7fffff,0x3e800000),
      (0x3e7ffffe,0x3e800000), (0x3e7ffffd,0x3e800000),
      (0xa7000000,0x33000000), (0xa7000001,0x33000000),
      (0xf2ffffff,0x7f7fffff), (0xf3000000,0x7f7fffff),
      (0x7f7fffff,0xff7fffff), (0xff7fffff,0x7f7fffff),
      (0,0x42d20000), (0x33800000,0)] : List (W × W)) do
    row [x,y] 1
  for x in ([0xb2ffffff, 0xb3000000, 0xb3000001, 0xb3800000, 0xb3bfffff,
      0xb3c00000, 0xb3c00001] : List W) do
    for z in ([0xb5000000, 0xb4800000] : List W) do
      for xs in [[x,0,z],[x,z,0],[0,x,z],[0,z,x],[z,x,0],[z,0,x]] do
        row xs 2
  for i in [:5] do
    for t in ([0xb4800000, 0xb4000000] : List W) do
      row (Prefix.pairExample i ++ [0,t]) 2
  for i in [:10] do
    for t in ([0xb5000000, 0xb4800000] : List W) do
      row (Prefix.tripleExample i ++ [0,t]) 3
  for i in [:8] do
    let d := large i
    for j in [:8] do
      for g in [cutoff j, cutoff j+1] do
        let w := as_if_expf_cr (shifted g)
        emit "divide" [i, j, g, d.toNat, tag d, w.toNat, (fdiv w d).toNat, (fdiv one d).toNat]
  for d in ([one,0x7e800000,0x7f000000,0x7f500000,0x7f7fffff] : List W) do
    let r := fdiv one d
    for j in [:8] do
      for g in [cutoff j, cutoff j+1] do
        let w := as_if_expf_cr (shifted g)
        emit "scale" [d.toNat, j, g, w.toNat, r.toNat, (Reciprocal.encode d).val, (fmul w r).toNat]
  masks
  for x in ([0x80000000,0xb3800000,0xb3b17218,0xb3c00001] : List W) do
    for z in ([0xb5000000,0xb4800000,0xb5900000] : List W) do
      for (a,b,c) in [(x,0,z),(x,z,0),(0,x,z),(0,z,x),(z,x,0),(z,0,x)] do
        online a b c
  for m in [0,1,2,3,16,255,65536,2^32-1,2^64] do
    for j in [0,m/2,m] do
      for i in [0,j/2,j] do
        let k := Prefix.slot (i,j)
        let ans := Prefix.unrank m k
        emit "unrank" [m,i,j,k,ans.1,ans.2]

end Softmax

section Queries

open Head.Box

private def triples : Array (Int × Int × Int) :=
  #[(-1,-1,-1), (-1,-1,0), (-1,-1,1), (-1,0,0), (-1,0,1), (-1,1,1),
    (0,0,0), (0,0,1), (0,1,1), (1,1,1)]

private def traceFields (s : Head.Scores) (trees : Index.Mixture) :=
  trees.flatMap fun (weight, tree) =>
    let ((w, _), path) := tree.run s
    weight :: w :: path.length :: path

private def weighted (n j : Nat) (l s u : Head.Scores) (c : Index.Weighted.Prices) :
    IO Unit := do
  let h := best l n
  let t := Index.Weighted.balance c l u n h id
  let step := Index.Weighted.balance c l u n h (fun k => if k < 3 then 1 else 4)
  emit "weighted" ([n, j, Index.mass t, Index.Weighted.spend c s t] ++
    traceFields s t ++ step.map Prod.fst)

private def priceRange (n j : Nat) (l s u : Head.Scores) : IO Unit := do
  let h := best l n
  let lo := fun i => (j+i) % 3
  let hi := fun i => lo i + (j+2*i) % 4
  let c := fun i => (lo i + hi i) / 2
  let t := Index.Weighted.robust lo hi l u n h id
  let step := Index.Weighted.robust lo hi l u n h (fun k => if k < 3 then 1 else 4)
  emit "price-range" ([n, j, Index.mass t, Index.Weighted.spend c s t] ++
    traceFields s t ++ step.map Prod.fst)

private def queries : IO Unit := do
  for n in [1:6] do
    for j in [:10^n] do
      let rows := fun i : Nat => triples[j / 10^i % 10]!
      let l := fun i => (rows i).1
      let s := fun i => (rows i).2.1
      let u := fun i => (rows i).2.2
      let w := best s n
      let cert := shortest l u s n w
      let (p, q) := Index.splitCounts l u n
      let step := Index.balance l u n (fun k => if k < 3 then 1 else 4)
      emit "query" ([n, j, w, cert.length] ++ cert ++ [Index.count l u n] ++
        traceFields s (Index.policy l u n) ++ [p, q] ++
        traceFields s (Index.tuned l u n) ++ step.map Prod.fst ++
        traceFields s (Index.Resume.tuned l u n))
      if n ≤ 4 then
        weighted n j l s u (fun i => #[3,8,1,2][i]!)
        weighted n j l s u (fun i => (j+i) % 3)
        priceRange n j l s u
  -- A box where every optimal policy needs at least five trees.
  for j in [:32] do
    weighted 5 j (fun _ => 0) (fun i => (j / 2^i % 2 : Nat)) (fun _ => 1)
      (fun i => #[14,1,2,3,8][i]!)

end Queries

section Rows

open Observation.Carry

-- Read a cut mask from the end. Bit i says to end the group after row i.
private def groups (mask : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | n+2 =>
    let rest := groups mask (n+1)
    if mask.testBit n then rest ++ [1] else rest.dropLast ++ [rest.getLast! + 1]

private def packed (n m : Nat) (x : Fin n → Nat) :=
  (List.finRange n).foldr (fun i rest => x i + m * rest) 0

private def experiment (m : Nat) (pos : 0 < m) (n d : Nat) : IO Unit := do
  for mask in [:2^(n-1)] do
    let p := Optimizations.LineBatch.Shift.restart (groups mask n)
    let t := decode pos n d
    let bits := fun (x : Fin n → Bool) => packed n 2 fun i => (x i).toNat
    let asked := Observation.Protocol.trace () (respond n m) (fun _ => p) t
    let entries := asked.flatMap fun (send,recv) =>
      [packed n m fun i => (send i).val, packed n m fun i => (recv i).val]
    let test := certificate p
    emit "partition" ([n,m,d,mask,bits (fun i => test i),bits (image n copy test p),
      bits (answer t p),cost t p] ++ entries)

private def mixed (menu : List Nat) (d : Nat) : IO Unit := do
  let m := 2^d
  let count := ((available 8 menu).length - 1) / m
  for mask in [:128] do
    let p := Optimizations.LineBatch.Shift.restart (groups mask 8)
    let y := Cyclic.replies menu (by decide : 0 < 2) 8 d p
    let recv := (List.finRange d).map fun t => packed 8 2 fun i => (y t i).val
    for k in [:count+1] do
      let b := count - k
      let ask := Cyclic.pulses menu k y
      let msg := Cyclic.message menu 8 m k b p
      emit "mixed" ([d,mask,k,b,msg.val] ++ recv ++ ask.map Fin.val)

private def adviceCodes : IO Unit := do
  for menu in [[],[2,7],[0,1,4,9,4,6],[1,2,3,4,5,6,7]] do
    for d in [:4] do
      mixed menu d
  for mask in [:64] do
    let p := Optimizations.LineBatch.Shift.restart (groups mask 7)
    let (bit,recv) := Advice.view p
    emit "advice" [mask,bit.toNat,packed 7 3 fun i => (recv i).val]

private def lineCodes : IO Unit := do
  experiment 1 (by decide) 0 0
  experiment 1 (by decide) 1 0
  experiment 3 (by decide) 8 2
  experiment 10 (by decide) 10 1
  experiment 2 (by decide) 16 4

end Rows

def main : IO Unit := do
  lineCodes
  adviceCodes
  conversions
  messages
  protocols
  means
  softmax
  queries
