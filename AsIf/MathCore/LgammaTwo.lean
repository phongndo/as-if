import AsIf.MathCore.LgammaModel
import AsIf.MathCore.BesselITight
import AsIf.MathCore.DigammaParts

/-! `asif_lgamma_2_div_t`, a polynomial for `log (Gamma (2+t)) / t`: the error of the scheme, and the distance from the function. -/

namespace AsIf.Lgamma
open Sweep Packed EFT.Lane Stirling MathCore
open Poly hiding size
open Digamma hiding size
open BesselI (Near nearStep argMax prodErr size wordRat)
open Erf (ints)

set_option Elab.async false
set_option maxRecDepth 10000

/-- The coefficients from the constant on. The last six have one word. -/
def T2 : List DF := [⟨0x3ed87730#32, 0x31e4127a#32⟩, ⟨0x3ea51a66#32, 0x3194c1f5#32⟩, ⟨0xbd89f001#32, 0x30b55155#32⟩,
  ⟨0x3ca89915#32, 0x3047d833#32⟩, ⟨0xbbf2027e#32, 0xae0763fa#32⟩, ⟨0x3b3d6eb7#32, 0x2eadfcc8#32⟩, ⟨0xba9c562e#32, 0x2b46f4fc#32⟩,
  ⟨0x3a059b58#32, 0xada68d13#32⟩, ⟨0xb969feb5#32, 0xac9087d2#32⟩, ⟨0x38d093e7#32, 0xabdca6d5#32⟩, ⟨0xb83c6c7c#32, 0xab51e708#32⟩,
  ⟨0x37ac0458#32, 0xab6605b8#32⟩]
def W2 : List W := [0xb71ea673#32, 0x3693106f#32, 0xb6047e66#32, 0x35781c66#32, 0xb51bfecc#32, 0x349381e3#32]

/-- Rounded values of the words, in units of `10^-9`. -/
theorem words_two : (List.zip W2 [-9456, 4383, -1974, 924, -581, 275]).all (fun c => decide (finite c.1) &&
    decide (10^9*size (wordRat c.1 - c.2/10^9) ≤ 1)) = true := by decide +kernel

/-- The scheme with the words, and then with the pairs. -/
def headAt (h : W) : W := fmaf (fmaf (fmaf (fmaf (fmaf 0x349381e3#32 h 0xb51bfecc#32) h 0x35781c66#32) h 0xb6047e66#32) h 0x3693106f#32) h 0xb71ea673#32

def evalOn (r u : DF) : List DF → DF
  | [] => r
  | c::l => asif_df_add (asif_df_mul (evalOn r u l) u) c

theorem two_eq (t : DF) : asif_lgamma_2_div_t t = evalOn ⟨headAt t.hi, 0#32⟩ t T2 := rfl

/-- What is known after the pairs `l` when `n` is known before them. -/
def nearOn (μ δ : Rat) (n : Near) : List DF → Bool × Near
  | [] => (true, n)
  | c::l =>
    let n := nearOn μ δ n l
    let s := nearStep μ δ c n.2 (n.2.E*(size μ + δ) + prodErr*(n.2.A*argMax))
      (size (wordRat c.lo) + (1+1/2^9)/2^24*(n.2.A*argMax*(1+1/2^19)))
    (n.1 && s.1, s.2)

/-- The value after the words. -/
def headNear : Near := ⟨-95/10^7, 35/10^7, 0, 0, 14/10^6, 2^10⟩

/-- For arguments within `δ` of `μ` the error is at most `4.4/2^48`, and the value is between `low` and `high`. -/
def steadyOn (μ δ low high : Rat) : Bool :=
  let n := nearOn μ δ headNear T2
  n.1 && decide (low ≤ n.2.m - n.2.r) && decide (n.2.m + n.2.r ≤ high) && decide (n.2.E ≤ 44/10)

theorem steady_on : ([-3, -1, 1, 3].all fun i => steadyOn (i/8) (1/8+1/2^20) (241/1000) (578/1000)) = true := by decide +kernel
theorem steady_zero : steadyOn 0 (1/60) (415/1000) (431/1000) = true := by decide +kernel

/-- The coefficients of `t*P2 t`, the last one first. -/
def R2 : List Int := (ints (T2 ++ W2.map fun w => ⟨w, 0#32⟩)).reverse ++ [0]

/-- `t*P2 t - log (Gamma (2+t))` at `2+t = (A+H*v)/N`. -/
noncomputable def gapF (P K n N H A : Nat) (f : Model → Bool) : Bool := ratioF (2^P) 2 1 fun L =>
  Cell.forceInts R2 fun R => forceInt (A - (2*N : Nat) : Int) fun a => Nat.ble (2*H) A && Nat.blt 0 A && Nat.blt 0 N &&
  polyF P 149 a H N R ⟨[], 0⟩ fun p => lgamF P K L n 7 N H A fun y => modelAxpyF p (-1) y f

/-- The distance is at most `tol*|t|/2^60`. -/
noncomputable def apart (P K n N tol : Nat) (r : Nat × Nat) : Bool := gapF P K n N r.1 r.2 fun d =>
  forceNat (r.2 - (2*N : Nat) : Int).natAbs fun a => Nat.blt r.1 a && Nat.ble (d.hi*2^60*N) (tol*(a-r.1)*2^P)

/-- The distance is at most `tol*|t|/2^60 + 1/2^78` around 2. -/
noncomputable def around (P K n N H tol : Nat) : Bool := gapF P K n N H (2*N) fun d =>
  Nat.blt 0 H && Nat.ble (((d.c.headD 0).natAbs + d.e)*2^78) (2^P) && Nat.ble (norm d.c.tail*2^60*N) (tol*H*2^P)

theorem around_two : around 120 24 40 1024 128 1000 = true := by decide +kernel
theorem apart_two : (apart 120 24 24 1024 1000 (96, 2272) && apart 120 24 24 1024 1000 (32, 2400) && apart 120 24 24 1024 1000 (65, 2496) &&
    apart 120 24 24 1024 1000 (96, 1824) && apart 120 24 24 1024 1000 (32, 1696) && apart 120 24 24 1024 1000 (65, 1600)) = true := by
  decide +kernel

end AsIf.Lgamma
