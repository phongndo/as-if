import AsIf.MathCore.LogfOne

/-!
The sweeps of the branch of `logf` near 1. Written by a generator from exact arithmetic. The kernel checks every
number. Inputs are `1+2n/2^24` or `1-n/2^24`.
-/

namespace AsIf.Logf
open Poly Real32 MathCore Program EFT EFT.Lane LogTools Grid

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

/-- The inputs `lo ≤ n < hi` with `2^-(i+1) ≤ |u| ≤ 2^-i`. The result has half spacing `2^-a`. The sweep takes
`blocks` blocks of `2^K` inputs, except `lo+n` for `n` in `skip`. `K = 0` skips all inputs. -/
structure Strip where
  i : Nat
  a : Nat
  lo : Nat
  hi : Nat
  K : Nat
  blocks : Nat
  skip : List Nat

/-- `u*2^24 = n*stride`. -/
def stride (neg : Bool) : Int := if neg then -1 else 2

/-- `oneTarget` as a polynomial in `n`. -/
def oneLine (neg : Bool) : List Int := stretch (stride neg) (oneRaised 0 oneCoeffs)

noncomputable def Strip.clear (neg : Bool) (s : Strip) : Bool :=
  if s.K = 0 then (List.range (s.hi-s.lo)).all s.skip.contains
  else Nat.ble (s.hi-s.lo) (s.blocks*2^s.K) && Sweep.forceMoments (Packed.moments 98 s.K) fun t =>
    Sweep.sweep t 98 s.K (388-s.a) 60 (oneMargin s.i) s.blocks (Sweep.move s.lo (oneLine neg)) s.skip

/-- The bounds of a strip. -/
def Strip.edges (neg : Bool) (s : Strip) : Bool :=
  decide (6 ≤ s.i) && decide (s.i ≤ 23) && decide (s.lo < s.hi) && decide (25 ≤ s.a) && decide (s.a ≤ 27+s.i) &&
  decide (s.hi ≤ 2^18+1) &&
  decide (2^(23-s.i) ≤ s.lo*(stride neg).natAbs) && decide ((s.hi-1)*(stride neg).natAbs ≤ 2^(24-s.i)) &&
  (s.K == 0 || decide (2*oneMargin s.i ≤ 2^(448-s.a))) &&
  decide (2^24*2^(448-s.a) ≤ (oneTarget (s.lo*stride neg)).natAbs) &&
  decide ((oneTarget ((s.hi-1 : Nat)*stride neg)).natAbs ≤ 2^25*2^(448-s.a))

/-- `one` with its fast two-sums and products, for evaluation. -/
def oneM : List Macro := [
  .op (.const 0x00000000#32), .prod 0 0, .op (.const 0x3e124925#32), .op (.const 0xbe2aaaab#32),
  .op (.fused 0 5 6), .op (.const 0x3e4ccccd#32), .op (.fused 0 7 8), .op (.const 0xbe800000#32),
  .op (.mul 0 9), .op (.twoSum 10 11), .op (.add 13 1), .fast 12 14, .op (.const 0x3eaaaaab#32),
  .op (.const 0xb22aaaab#32), .prod 15 0, .op (.fused 17 0 22), .fast 20 23, .op (.twoSum 18 24),
  .op (.twoSum 19 26), .op (.add 28 29), .fast 27 31, .op (.add 34 30), .fast 32 35,
  .op (.const 0xbf000000#32), .prod 36 0, .op (.fused 38 0 42), .fast 40 43, .op (.twoSum 39 44),
  .op (.twoSum 1 46), .op (.add 48 49), .fast 47 51, .op (.add 54 50), .fast 52 55, .prod 56 2,
  .op (.fused 58 2 61), .op (.fused 56 4 62), .fast 59 63, .op (.twoSum 0 64)]

def oneI : List Inst := [
  .const 0, .prod 0 0, .const 101946268322064548481017704916588144988520448,
  .const (-118937311270104645514632825197610088779481088), .fused 0 5 6,
  .const 142724771397360781361693993591040810086825984, .fused 0 7 8,
  .const (-178405961588244985132285746181186892047843328), .mul 0 9, .twoSum 10 11, .add 13 1,
  .fast 12 14, .const 237874622540209291029265650395220177558962176,
  .const (-7089216188794651360191871237612371968), .prod 15 0, .fused 17 0 22, .fast 20 23,
  .twoSum 18 24, .twoSum 19 26, .add 28 29, .fast 27 31, .add 34 30, .fast 32 35,
  .const (-356811923176489970264571492362373784095686656), .prod 36 0, .fused 38 0 42,
  .fast 40 43, .twoSum 39 44, .twoSum 1 46, .add 48 49, .fast 47 51, .add 54 50, .fast 52 55,
  .prod 56 2, .fused 58 2 61, .fused 56 4 62, .fast 59 63, .twoSum 0 64]

theorem one_compiled : expand 1 oneM = one ∧ oneM.map compile = oneI ∧ allGood oneM 1 = true ∧
    (one.map width).sum = 68 := by
  refine ⟨rfl, ?_⟩; decide +kernel

/-- Run the arithmetic on one input and compare the sum with the polynomial. -/
noncomputable def onePoint (neg : Bool) (n : Nat) : Bool := forceInt (n*stride neg) fun X =>
  forceInt (X*2^125) fun u => evalI oneI [u] 1 fun r =>
  forceInt (at_ r 69 67) fun a => forceInt (at_ r 69 68) fun b => forceInt (at_ r 69 66) fun c =>
  !decide (a = 0) && Nat.ble (32*(b.natAbs+c.natAbs)) a.natAbs && Nat.ble a.natAbs (2^240) &&
  forceInt (a+b+c) fun S => forceInt (oneTarget X) fun P => forceWord (sumCode S) fun y => sideOk P y

def Strip.points (neg : Bool) (s : Strip) : List (Bool × Nat) := s.skip.map fun n => (neg, s.lo+n)

/-- `u > 0`. -/
def plus : List Strip := [
  ⟨22, 48, 1, 2, 0, 0, [0]⟩,
  ⟨21, 47, 2, 3, 0, 0, [0]⟩,
  ⟨21, 46, 3, 4, 0, 0, [0]⟩,
  ⟨20, 46, 4, 5, 0, 0, [0]⟩,
  ⟨20, 45, 5, 8, 0, 0, [0, 1, 2]⟩,
  ⟨19, 45, 8, 9, 0, 0, [0]⟩,
  ⟨19, 44, 9, 16, 0, 0, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨18, 44, 16, 17, 0, 0, [0]⟩,
  ⟨18, 43, 17, 32, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
  ⟨17, 43, 32, 33, 0, 0, [0]⟩,
  ⟨17, 42, 33, 64, 3, 4, []⟩,
  ⟨16, 42, 64, 65, 0, 0, [0]⟩,
  ⟨16, 41, 65, 128, 4, 4, []⟩,
  ⟨15, 41, 128, 129, 0, 0, [0]⟩,
  ⟨15, 40, 129, 256, 4, 8, []⟩,
  ⟨14, 40, 256, 257, 0, 0, [0]⟩,
  ⟨14, 39, 257, 512, 5, 8, []⟩,
  ⟨13, 39, 512, 513, 0, 0, [0]⟩,
  ⟨13, 38, 513, 1024, 5, 16, []⟩,
  ⟨12, 38, 1024, 1025, 0, 0, [0]⟩,
  ⟨12, 37, 1025, 2048, 6, 16, []⟩,
  ⟨11, 37, 2048, 2049, 0, 0, [0]⟩,
  ⟨11, 36, 2049, 4096, 6, 32, []⟩,
  ⟨10, 36, 4096, 4098, 0, 0, [0, 1]⟩,
  ⟨10, 35, 4098, 8192, 7, 32, []⟩,
  ⟨9, 35, 8192, 8197, 0, 0, [0, 1, 2, 3, 4]⟩,
  ⟨9, 34, 8197, 16384, 7, 64, []⟩,
  ⟨8, 34, 16384, 16401, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
  ⟨8, 33, 16401, 32768, 8, 64, []⟩,
  ⟨7, 33, 32768, 32833, 8, 1, []⟩,
  ⟨7, 32, 32833, 65536, 8, 128, []⟩,
  ⟨6, 32, 65536, 65793, 10, 1, []⟩,
  ⟨6, 31, 65793, 131073, 10, 64, []⟩]

/-- `u < 0`. -/
def minus : List Strip := [
  ⟨23, 48, 1, 2, 0, 0, [0]⟩,
  ⟨22, 47, 2, 4, 0, 0, [0, 1]⟩,
  ⟨21, 46, 4, 8, 0, 0, [0, 1, 2, 3]⟩,
  ⟨20, 45, 8, 16, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨19, 44, 16, 32, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩,
  ⟨18, 43, 32, 64, 4, 2, []⟩,
  ⟨17, 42, 64, 128, 4, 4, []⟩,
  ⟨16, 41, 128, 256, 5, 4, []⟩,
  ⟨15, 40, 256, 512, 5, 8, []⟩,
  ⟨14, 39, 512, 1024, 6, 8, []⟩,
  ⟨13, 38, 1024, 2048, 6, 16, []⟩,
  ⟨12, 37, 2048, 4096, 7, 16, []⟩,
  ⟨11, 36, 4096, 8191, 7, 32, []⟩,
  ⟨11, 35, 8191, 8192, 0, 0, [0]⟩,
  ⟨10, 35, 8192, 16377, 8, 32, []⟩,
  ⟨10, 34, 16377, 16384, 0, 0, [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨9, 34, 16384, 32737, 8, 64, []⟩,
  ⟨9, 33, 32737, 32768, 8, 1, []⟩,
  ⟨8, 33, 32768, 65409, 9, 64, []⟩,
  ⟨8, 32, 65409, 65536, 9, 1, []⟩,
  ⟨7, 32, 65536, 130562, 9, 128, []⟩,
  ⟨7, 31, 130562, 131072, 9, 1, []⟩,
  ⟨6, 31, 131072, 260107, 11, 64, []⟩,
  ⟨6, 30, 260107, 262145, 11, 1, []⟩]

/-- The strips cover all inputs from `lo` to `hi`. -/
def joined : Nat → List Strip → Nat → Bool
  | lo, [], hi => Nat.beq lo hi
  | lo, u::l, hi => Nat.beq u.lo lo && joined u.hi l hi

theorem plus_clear : plus.all (Strip.clear false) = true := by decide +kernel
theorem minus_clear : minus.all (Strip.clear true) = true := by decide +kernel
theorem plus_edges : (plus.all (Strip.edges false) && joined 1 plus (2^17+1)) = true := by decide +kernel
theorem minus_edges : (minus.all (Strip.edges true) && joined 1 minus (2^18+1)) = true := by decide +kernel
theorem plus_points : (plus.flatMap (Strip.points false)).all (fun p => onePoint p.1 p.2) = true := by decide +kernel
theorem minus_points : (minus.flatMap (Strip.points true)).all (fun p => onePoint p.1 p.2) = true := by decide +kernel

end AsIf.Logf
