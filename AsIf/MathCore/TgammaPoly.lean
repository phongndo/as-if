import AsIf.MathCore.GammaChecks
import AsIf.MathCore.BesselITight

/-!
The polynomial `asif_tgamma_25_df` as a Horner scheme, and a bound of its rounding errors that follows the sizes of the
partial sums on a short range of the argument.
-/

namespace AsIf.Tgamma
open MathCore EFT.Lane
open BesselI (wordRat size)

/-- The coefficients of `t^16, ..., t^12` and then of `t^11, ..., 1`. -/
def highT : List W := [0xb507d6af#32, 0x358f4843#32, 0xb6295de3#32, 0x36f38409#32]
def lowT : List DF := [⟨0xb756eba5#32, 0xa9efe3d4#32⟩, ⟨0x38809e08#32, 0x2c4af30f#32⟩, ⟨0x36844d8b#32, 0xa7b7f05a#32⟩,
  ⟨0x3a45c7e7#32, 0x2ddc96c3#32⟩, ⟨0x3ad2af68#32, 0x2e11982b#32⟩, ⟨0x3c2a44e6#32, 0x2f55ce2b#32⟩, ⟨0x3ce854de#32, 0x2f9450cb#32⟩,
  ⟨0x3de09c5c#32, 0x31149335#32⟩, ⟨0x3e81fb69#32, 0x327a4f0a#32⟩, ⟨0x3f279127#32, 0xb2b481fe#32⟩, ⟨0x3f6f4ac3#32, 0xb0e58f6a#32⟩,
  ⟨0x3faa27d3#32, 0x33547b39#32⟩]

def words (t : W) (l : List W) (p : W) : W := l.foldl (fun p c => fmaf p t c) p
def pairs (t : DF) (l : List DF) (r : DF) : DF := l.foldl (fun r c => asif_df_add (asif_df_mul r t) c) r

theorem poly_eq (t : DF) : asif_tgamma_25_df t = pairs t lowT ⟨words t.hi highT 0x345ae57d#32, 0#32⟩ := rfl

/-- The exact partial sum is within `r` of `m`, the computed one is off by `E*2^-48`, and `A` bounds its first word. `norm` says that its
second word is small next to the first. -/
structure Sums where
  m : Rat
  r : Rat
  A : Rat
  E : Rat
  norm : Bool

/-- The exact argument is within `δ` of `μ`, and the pair is off by `η*2^-48`. A step with single words. -/
def wordStep (μ δ η : Rat) (n : Sums) (c : W) : Bool × Sums :=
  let Q := (size μ + δ + η/2^48)*(1+1/2^20)
  let m := wordRat c + μ*n.m
  let r := size μ*n.r + δ*(size n.m + n.r)
  let p := n.E*Q + (size n.m + n.r)*(η + (1+1/2^9)*2^24*Q)
  let X := size m + r + p/2^48
  (decide (finite c) && decide (X ≤ (2:Rat)^20), ⟨m, r, X*(1+1/2^22) + 1/2^140, p + (1+1/2^20)*2^24*X + 1/2^90, false⟩)

/-- A step with pairs. The sharp bound of the sum needs a sum that does not cancel. -/
def pairStep (μ δ η : Rat) (n : Sums) (c : DF) : Bool × Sums :=
  let Q := (size μ + δ + η/2^48)*(1+1/2^20)
  let m := wordRat c.hi + wordRat c.lo + μ*n.m
  let r := size μ*n.r + δ*(size n.m + n.r)
  let p := n.E*Q + (size n.m + n.r)*η + (6+1/2^4)*(n.A*Q)
  let B := n.A*Q*(1+1/2^19)
  let L := size (wordRat c.lo) + (1+1/2^9)/2^24*B
  let w := r + L + p/2^48
  let ok := Erf.wordsOk c && decide (1/2^60 ≤ n.A*Q) && decide (n.A*Q ≤ 2^20) && decide (size (wordRat c.hi) ≤ 2)
  cond (decide (L ≤ 1/2^12*(size m - w)))
    (let E := p + (1+1/2^10)*(2*(size m + w) + L*2^24); (ok, ⟨m, r, (size m + w + E/2^48)*(1+1/2^22), E, true⟩))
    (let S := B + size (wordRat c.hi); (ok, ⟨m, r, S*(1+1/2^19), p + (3+1/2^6)*S, false⟩))

def wordRun (μ δ η : Rat) (l : List W) (n : Bool × Sums) : Bool × Sums :=
  l.foldl (fun n c => let s := wordStep μ δ η n.2 c; (n.1 && s.1, s.2)) n
def pairRun (μ δ η : Rat) (l : List DF) (n : Bool × Sums) : Bool × Sums :=
  l.foldl (fun n c => let s := pairStep μ δ η n.2 c; (n.1 && s.1, s.2)) n

def start : Bool × Sums := (true, ⟨wordRat 0x345ae57d#32, 0, 1/2^20, 0, false⟩)

/-- On `[μ-δ, μ+δ]` the relative error of `asif_tgamma_25_df` is at most `ε*2^-48`. -/
def polyOk (μ δ η ε : Rat) : Bool :=
  let n := pairRun μ δ η lowT (wordRun μ δ η highT start)
  n.1 && n.2.norm && decide (0 ≤ δ) && decide (0 ≤ η) && decide (η ≤ 2^10) && decide (size μ + δ ≤ 5/8) && decide (n.2.E ≤ ε*(n.2.m - n.2.r)) &&
    decide (1/2 ≤ n.2.m - n.2.r) && decide (n.2.A ≤ 2^10) && decide (n.2.E ≤ 2^10)

end AsIf.Tgamma
