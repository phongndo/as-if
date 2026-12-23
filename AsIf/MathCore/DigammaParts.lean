import AsIf.MathCore.DigammaModel
import AsIf.MathCore.BesselITight
import AsIf.MathCore.BesselIMain

/-!
The four polynomials of `asif_digamma_ge1_df` below 10: the error of Horner's scheme relative to the value, and the distance
from the digamma function by Taylor models in units of `2^-149`, the unit of the coefficients.
-/

namespace AsIf.Digamma
open Sweep Packed Poly EFT.Lane Stirling MathCore
open Erf (pairs ints)
open BesselI (evalT)

set_option Elab.async false
set_option maxRecDepth 10000

variable {α : Type}

def T12 : List DF := pairs ASIF_DIG_1_2_HI ASIF_DIG_1_2_LO
def T24 : List DF := pairs ASIF_DIG_2_4_HI ASIF_DIG_2_4_LO
def T46 : List DF := pairs ASIF_DIG_4_6_HI ASIF_DIG_4_6_LO
def T610 : List DF := pairs ASIF_DIG_6_10_HI ASIF_DIG_6_10_LO

theorem eval_eq (u : DF) :
    asif_ibessel_eval_df ASIF_DIG_1_2_HI ASIF_DIG_1_2_LO 20#32 u = evalT T12 u ∧
    asif_ibessel_eval_df ASIF_DIG_2_4_HI ASIF_DIG_2_4_LO 18#32 u = evalT T24 u ∧
    asif_ibessel_eval_df ASIF_DIG_4_6_HI ASIF_DIG_4_6_LO 14#32 u = evalT T46 u ∧
    asif_ibessel_eval_df ASIF_DIG_6_10_HI ASIF_DIG_6_10_LO 14#32 u = evalT T610 u := ⟨rfl, rfl, rfl, rfl⟩

/-- For arguments within `δ` of `μ` the error of the scheme is at most `R*2^-48` times the value, which is at least `low`. -/
def steady (T : List DF) (μ δ R low : Rat) : Bool :=
  let n := BesselI.near μ δ T
  n.1 && decide (low ≤ n.2.m - n.2.r) && decide (n.2.E ≤ R*(n.2.m - n.2.r)) && decide (n.2.A ≤ 4)

theorem steady_12 : (steady T12 (-1/2) (1/2+1/2^18) (742/100) (7/10) && steady T12 (1/2) (1/2+1/2^18) (742/100) (7/10)) = true := by decide +kernel
theorem steady_24 : (steady T24 (-1/2) (1/2+1/2^18) (194/10) (2/5) && steady T24 (1/2) (1/2+1/2^18) (194/10) (2/5)) = true := by decide +kernel
theorem steady_46 : steady T46 0 (1+1/2^18) (535/100) 1 = true := by decide +kernel
theorem steady_610 : steady T610 0 (1+1/2^18) 5 (3/2) = true := by decide +kernel

/-! The distance from the function. -/

def unitM : Nat := 2^149

/-- The model of a polynomial with coefficients in units of `1/M` at an argument with the model `w`. -/
def compose (M K : Nat) (w : Model) : List Int → Model
  | [] => ⟨[], 0⟩
  | c::l => Model.add ⟨[c], 0⟩ ((compose M K w l).mul M K w)

noncomputable def composeF (M K : Nat) (w : Model) : List Int → (Model → α) → α
  | [], f => f ⟨[], 0⟩
  | c::l, f => composeF M K w l fun p => mulF M K p w fun q => addF ⟨[c], 0⟩ q f

theorem composeF_eq (M K : Nat) (w : Model) (l : List Int) (f : Model → α) : composeF M K w l f = f (compose M K w l) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => simp only [composeF, ih, mulF_eq, addF_eq, compose]

/-- The numbers `(A+H*v)/N`, `|v| ≤ 1`, where the polynomial `T` stands for the function with `u = (p*X-q)/2`. -/
structure Piece where
  T : List DF
  p : Nat
  q : Nat
  N : Nat
  H : Nat
  A : Nat
  n : Nat
  e : Nat
  K : Nat

/-- The model of `u`. The unit is a multiple of `2*N`. -/
def Piece.arg (s : Piece) : Model :=
  ⟨[((s.A*s.p : Nat) - (s.q*s.N : Nat) : Int)*((unitM/(2*s.N) : Nat) : Int), ((s.H*s.p*(unitM/(2*s.N)) : Nat) : Int)], 0⟩

noncomputable def Piece.models (s : Piece) (f : Model → Model → Bool) : Bool :=
  forceNat unitM fun M => ratioF M 2 1 fun L => forceInt (((s.A*s.p : Nat) - (s.q*s.N : Nat) : Int)*((M/(2*s.N) : Nat) : Int)) fun a =>
  forceInt ((s.H*s.p*(M/(2*s.N)) : Nat) : Int) fun b => Cell.forceInts (ints s.T) fun l =>
  Nat.beq (M % (2*s.N)) 0 && Nat.blt 0 s.N && Nat.blt 0 s.A && psiOk s.n s.e s.N s.H s.A &&
  composeF M s.K ⟨[a, b], 0⟩ l fun P => psiF M s.K L s.n s.e s.N s.H s.A fun y => f P y

/-- The polynomial is within `tol/2^60` of the function, relative to the function. -/
noncomputable def Piece.close (s : Piece) (tol : Nat) : Bool := s.models fun P y => modelAxpyF y (-1) P fun d =>
  decide (((d.hi*2^60 : Nat) : Int) ≤ tol*y.lo)

/-- The center of the root in the C function, in units of `2^-149`. -/
def rootAt : Nat := (val 0x3fbb16c3#32 + val 0x3255af90#32 + val 0xa511e563#32).toNat

/-- The polynomial times the distance `x` from the center of the root, away from the root. -/
noncomputable def Piece.away (s : Piece) (tol : Nat) : Bool := s.models fun P y =>
  forceNat (unitM/s.N) fun g => forceInt ((s.A*g : Nat) - (rootAt : Int)) fun a => forceNat (s.H*g) fun b =>
  mulF unitM s.K P ⟨[a, b], 0⟩ fun P => modelAxpyF y (-1) P fun d =>
  Nat.beq (unitM % s.N) 0 && Nat.blt b a.natAbs && decide (d.hi*2^60 ≤ tol*(a.natAbs - b))

/-- The same around the root. The distance from the center is at least `x0/2^149`. -/
noncomputable def Piece.root (s : Piece) (x0 tol : Nat) : Bool := s.models fun P y =>
  forceNat (unitM/s.N) fun g => forceInt ((s.A*g : Nat) - (rootAt : Int)) fun a => forceNat (s.H*g) fun b =>
  mulF unitM s.K P ⟨[0, b], 0⟩ fun P => modelAxpyF y (-1) P fun d =>
  Nat.beq (unitM % s.N) 0 && decide (a = 0) && Nat.blt 0 b &&
  decide (((d.c.headD 0).natAbs + d.e)*2^60*b + norm d.c.tail*2^60*x0 ≤ tol*x0*b)

/-- Half widths and centers in units of `2^-12`; the cells are a little wider. -/
abbrev Cells := List (Nat × Nat)

/-- The cells follow each other from `a` to `b`. -/
def follow (b : Nat) : Cells → Nat → Bool
  | [], a => Nat.beq a b
  | (H, A)::l, a => Nat.beq (a + H) A && follow b l (A + H)

def piece (T : List DF) (p q n : Nat) (r : Nat × Nat) : Piece := ⟨T, p, q, 2^22, r.1*2^10+16, r.2*2^10, n, 3, 10⟩
def pieceRoot : Piece := ⟨T12, 4, 6, 2^76, 2^71, rootAt/2^73, 34, 5, 20⟩

def cells12a : Cells := [(32, 4128), (32, 4192), (32, 4256), (32, 4320), (32, 4384), (32, 4448), (32, 4512), (32, 4576),
  (32, 4640), (32, 4704), (32, 4768), (32, 4832), (32, 4896), (32, 4960), (32, 5024), (32, 5088), (32, 5152), (32,
  5216), (32, 5280), (32, 5344), (32, 5408), (32, 5472), (32, 5536), (32, 5600), (32, 5664), (32, 5728), (32, 5792),
  (32, 5856)]
def cells12b : Cells := [(32, 6112), (32, 6176), (32, 6240), (64, 6336), (64, 6464), (64, 6592), (64, 6720), (64, 6848),
  (64, 6976), (64, 7104), (64, 7232), (64, 7360), (64, 7488), (64, 7616), (64, 7744), (64, 7872), (32, 7968), (32,
  8032), (32, 8096), (16, 8144), (16, 8176)]
def cells24 : Cells := [(16, 8208), (16, 8240), (32, 8288), (16, 8336), (16, 8368), (16, 8400), (16, 8432), (64, 8512),
  (32, 8608), (32, 8672), (64, 8768), (64, 8896), (32, 8992), (32, 9056), (64, 9152), (64, 9280), (64, 9408), (64,
  9536), (64, 9664), (64, 9792), (64, 9920), (64, 10048), (64, 10176), (128, 10368), (128, 10624), (128, 10880), (128,
  11136), (128, 11392), (128, 11648), (128, 11904), (128, 12160), (128, 12416), (128, 12672), (128, 12928), (128,
  13184), (128, 13440), (128, 13696), (128, 13952), (128, 14208), (128, 14464), (128, 14720), (128, 14976), (128,
  15232), (128, 15488), (128, 15744), (128, 16000), (128, 16256)]
def cells46 : Cells := [(128, 16512), (128, 16768), (128, 17024), (128, 17280), (128, 17536), (128, 17792), (128,
  18048), (128, 18304), (128, 18560), (128, 18816), (256, 19200), (256, 19712), (256, 20224), (256, 20736), (256,
  21248), (256, 21760), (256, 22272), (256, 22784), (256, 23296), (256, 23808), (128, 24192), (128, 24448)]
def cells610 : Cells := [(32, 24608), (32, 24672), (32, 24736), (32, 24800), (128, 24960), (64, 25152), (64, 25280),
  (128, 25472), (128, 25728), (64, 25920), (64, 26048), (64, 26176), (64, 26304), (128, 26496), (128, 26752), (128,
  27008), (128, 27264), (128, 27520), (256, 27904), (128, 28288), (128, 28544), (128, 28800), (128, 29056), (256,
  29440), (256, 29952), (256, 30464), (256, 30976), (256, 31488), (256, 32000), (256, 32512), (256, 33024), (256,
  33536), (256, 34048), (256, 34560), (512, 35328), (512, 36352), (512, 37376), (256, 38144), (256, 38656), (256,
  39168), (256, 39680), (256, 40192), (128, 40576), (64, 40768), (64, 40896)]

theorem follow_all : (follow 5888 cells12a 4096 && follow 8192 cells12b 6080 && follow 16384 cells24 8192 && follow 24576 cells46 16384 &&
    follow 40960 cells610 24576) = true := by decide +kernel

end AsIf.Digamma
