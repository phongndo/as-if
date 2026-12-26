import AsIf.MathCore.Source

/-! Evaluate the Lean model of the math core. `core-run WORDS TRIPLES OUT` reads
little-endian 32-bit words. It writes the results of every function in `unary` on all of
WORDS, and then those of every operation in `operations` on each three words of TRIPLES. -/

open AsIf.MathCore

def word (b : ByteArray) (i : Nat) : W :=
  BitVec.ofNat 32 (b[4*i]!.toNat + b[4*i+1]!.toNat*2^8 + b[4*i+2]!.toNat*2^16 +
    b[4*i+3]!.toNat*2^24)

def bytes (w : W) : List UInt8 := (List.range 4).map fun i => UInt8.ofNat (w.toNat / 2^(8*i))

/-- Results on the words `a, ..., b-1`. -/
def results (f : W → W) (input : ByteArray) (a b : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [a:b] do
    for b in bytes (f (word input i)) do
      out := out.push b
  return out

/-- The operations of `AsIf/MathCore/C.lean`. The cast to signed int is defined for
binary32 inputs in [−2^31, 2^31). Both counts require a nonzero operand. -/
def operations : List (String × (W → W → W → W)) := [
  ("fadd", fun a b _ => fadd a b), ("fsub", fun a b _ => fsub a b),
  ("fmul", fun a b _ => fmul a b), ("fdiv", fun a b _ => fdiv a b),
  ("fmaf", fmaf), ("fneg", fun a _ _ => fneg a), ("fabsf", fun a _ _ => fabsf a),
  ("sqrtf", fun a _ _ => sqrtf a), ("rintf", fun a _ _ => rintf a),
  ("floorf", fun a _ _ => floorf a), ("flt", fun a b _ => bit (flt a b)),
  ("fle", fun a b _ => bit (fle a b)), ("feq", fun a b _ => bit (feq a b)),
  ("toInt", fun a _ _ =>
    cond (a = 0xcf000000#32 ∨ (a &&& 0x7fffffff#32).toNat < 0x4f000000) (toInt a) 0),
  ("ofInt", fun a _ _ => ofInt a), ("ofUInt", fun a _ _ => ofUInt a),
  ("clz", fun a _ _ => cond (a == 0) 0 (clz a)),
  ("clzll", fun a b _ => cond (a == 0 && b == 0) 0 (clzll (a ++ b)))]

def direct (f : W → W → W → W) (t : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:t.size/12] do
    for b in bytes (f (word t (3*i)) (word t (3*i+1)) (word t (3*i+2))) do
      out := out.push b
  return out

def main (args : List String) : IO Unit := do
  let [source, triples, target] := args
    | throw (IO.userError "usage: core-run WORDS TRIPLES OUT")
  let input ← IO.FS.readBinFile source
  let edges ← IO.FS.readBinFile triples
  let n := input.size/4
  let tasks := unary.flatMap fun (_, f) => (List.range ((n+31)/32)).map fun k =>
    Task.spawn fun _ => results f input (32*k) (min n (32*k+32))
  let small := operations.map fun (_, f) => Task.spawn fun _ => direct f edges
  let mut out := ByteArray.empty
  for t in tasks ++ small do out := out ++ t.get
  IO.FS.writeBinFile target out
  for (name, _) in unary do IO.println name
  for (name, _) in operations do IO.println s!"= {name}"
