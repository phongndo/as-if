import AsIf.Float.IEEE754

/-!
Numerical tests of small induced trees. Leaves are raw BF16 words,
multiplied by one after widening. Evaluate each binary addition in the
nearest-even binary32 model. Ties and cancellation both matter.
-/
namespace AsIf.Reduction.Probe
open Format (binary32)
open IEEE754

def leaf (x : Nat) := fmul binary32 .rn 0x7fc00000 (x * 65536) 0x3f800000
def add := fadd binary32 .rn 0x7fc00000
def chain (x y z : Nat) := add (add x y) z
def comb (w x y z : Nat) := add (chain w x y) z
def fork (w x y z : Nat) := add (add w x) (add y z)

def three (x y z : Nat) :=
  let a := leaf x
  let b := leaf y
  let c := leaf z
  [chain a b c, chain a c b, chain b c a]

/-- Up to child swaps the root splits 3+1 or 2+2. For 3+1 choose
the inner pair and order the other two labels. For 2+2 choose a's
partner. Keep distinct labels even if their weights coincide. -/
def four (w x y z : Nat) :=
  let a := leaf w
  let b := leaf x
  let c := leaf y
  let d := leaf z
  [comb a b c d, comb a b d c, comb a c b d, comb a c d b, comb a d b c, comb a d c b,
   comb b c a d, comb b c d a, comb b d a c, comb b d c a, comb c d a b, comb c d b a,
   fork a b c d, fork a c b d, fork a d b c]

/-- Positive terms only. The decision uses bit 1 of the output word.
In units 2^-26 the small terms are 2, 3, 4 and 5. -/
def bit (w : Nat) := w.testBit 1
def passes (xs : List Nat) := (xs.map bit).zipIdx.filterMap fun (ok,i) =>
  if ok then some i else none

theorem triple_bit : passes (three 0x33a0 0x3f80 0x3380) = [0] := by decide +kernel

theorem comb_bit : passes (four 0x3340 0x3340 0x3f80 0x3380) = [0] := by decide +kernel

theorem balanced_bit : passes (four 0x3300 0x3300 0x3f80 0x33a0) = [12] := by decide +kernel

/-- Signed variant: one four-term vector distinguishes either target.
All 15 results are exactly representable in BF16. The reported value
is expressed as its BF16 word. -/
def signed := four 0x3f80 0x33a0 0xbf80 0x3340

theorem signed_table : signed =
    [0x3430,0x3400,0x3400,0x3400,0x3400,0x33a0,
     0x33e0,0x3400,0x3400,0x3400,0x3410,0x3400,
     0x3440,0x3400,0x3380].map (· * 65536) := by decide +kernel

theorem signed_triple : three 0x3f80 0x33a0 0xbf80 =
    [0x34000000,0x33a00000,0x33800000] := by decide +kernel

/-- A separate three-product check for the two predicted accumulation
orders. These correspond to columns 0, 1 and 2. -/
theorem split :
    three 0x3f80 0x3380 0xbf80 = [0,0x33800000,0x33800000] ∧
    three 0x3f80 0x33c0 0xbf80 = [0x34000000,0x33c00000,0x34000000] := by
  decide +kernel

end AsIf.Reduction.Probe
