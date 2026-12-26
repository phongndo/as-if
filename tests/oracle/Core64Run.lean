import AsIf.Math64.Source.Table

/-! Evaluate the Lean model of `kernels/math64`. `core64-run WORDS OUT [NAME...]` reads triples of
little-endian 64-bit words. It writes the results of every operation in `operations` and of every
named function in `table` (of all without a name) on each triple. A `float` is the low half of its
word. Every loop may take 100000 steps. A function that needs more stops the program. -/

open AsIf.Math64

def word (b : ByteArray) (i : Nat) : W64 :=
  BitVec.ofNat 64 ((List.range 8).foldl (fun s k => s + b[8*i+k]!.toNat*2^(8*k)) 0)

def bytes (w : W64) : List UInt8 := (List.range 8).map fun i => UInt8.ofNat (w.toNat / 2^(8*i))

def wide (w : W) : W64 := w.setWidth 64
def low (w : W64) : W := w.setWidth 32
-- C first truncates toward zero. For int32 even -2147483648.5 is in range.
-- For int64 the next binary64 below -2^63 is already out of range.
def signedCast (a : W64) (positiveBound lastNegative : Nat) (w : W64) : W64 :=
  cond (a.toNat < positiveBound ∨ (2^63 ≤ a.toNat ∧ a.toNat ≤ lastNegative)) w 0

/-- Individual comparisons for the operations of `AsIf/Math64/C.lean`. Both
drivers put a zero in the output stream where a guarded operation is omitted. -/
def operations : List (String × (W64 → W64 → W64 → W64)) := [
  ("dadd", fun a b _ => dadd a b), ("dsub", fun a b _ => dsub a b),
  ("dmul", fun a b _ => dmul a b), ("ddiv", fun a b _ => ddiv a b), ("dfma", dfma),
  ("dneg", fun a _ _ => dneg a), ("dabs", fun a _ _ => dabs a), ("dsqrt", fun a _ _ => dsqrt a),
  ("dlt", fun a b _ => wide (bit (dlt a b))), ("dle", fun a b _ => wide (bit (dle a b))),
  ("deq", fun a b _ => wide (bit (deq a b))), ("drint", fun a _ _ => drint a),
  ("dfloor", fun a _ _ => dfloor a), ("dtrunc", fun a _ _ => dtrunc a),
  ("d2i32", fun a _ _ => signedCast a 0x41e0000000000000 0xc1e00000001fffff (wide (d2i32 a))),
  ("d2i64", fun a _ _ => signedCast a 0x43e0000000000000 0xc3e0000000000000 (d2i64 a)),
  ("i32d", fun a _ _ => i32d (low a)), ("u32d", fun a _ _ => u32d (low a)),
  ("i64d", fun a _ _ => i64d a), ("u64d", fun a _ _ => u64d a),
  ("f2d", fun a _ _ => f2d (low a)), ("d2f", fun a _ _ => wide (d2f a)),
  ("clzll", fun a _ _ => cond (a == 0) 0 (wide (clzll a))),
  ("ctzll", fun a _ _ => cond (a == 0) 0 (wide (ctzll a))),
  ("udiv", fun a b _ => cond (b == 0) 0 (udiv a b)),
  ("urem", fun a b _ => cond (b == 0) 0 (urem a b)),
  ("mulhi", fun a b _ => ((a.setWidth 128 * b.setWidth 128) >>> 64).setWidth 64)]

def results (f : List W64 → Option W64) (t : ByteArray) (a b : Nat) : Except Nat ByteArray := do
  let mut out := ByteArray.empty
  for i in [a:b] do
    let some r := f [word t (3*i), word t (3*i+1), word t (3*i+2)] | throw i
    for x in bytes r do out := out.push x
  return out

def main (args : List String) : IO Unit := do
  let source :: target :: names := args
    | throw (IO.userError "usage: core64-run WORDS OUT [NAME...]")
  let input ← IO.FS.readBinFile source
  let n := input.size/24
  let ops := operations.map fun (name, f) =>
    ("= " ++ name, fun (w : List W64) => some (f w[0]! w[1]! w[2]!))
  let chosen := table.filter fun (name, _) => names.isEmpty || names.contains name
  let rows := ops ++ chosen.map fun (name, shape, f) => (s!"{name} {shape}", f 100000)
  let tasks := rows.map fun (name, f) => (name, (List.range ((n+31)/32)).map fun k =>
    Task.spawn fun _ => results f input (32*k) (min n (32*k+32)))
  let out ← IO.FS.Handle.mk target .write
  for (name, parts) in tasks do
    for t in parts do
      match t.get with
      | .ok b => out.write b
      | .error i => throw (IO.userError s!"{name}: too many steps on input {i}")
    IO.println name
