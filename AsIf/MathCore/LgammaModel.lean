import AsIf.MathCore.LgammaLanes
import AsIf.MathCore.TrigConst

/-!
Taylor models of `log |Gamma|` in the kernel: the Stirling series at a large argument minus the logarithms of the recurrence.
The functions check what they need and pass their models on.
-/

namespace AsIf.Lgamma
open Sweep Packed Poly EFT.Lane Stirling Digamma
open Cell (forceInts)

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

variable (P K : Nat) (L : Model)

/-- `log ((A+H*v)/N)`. `L` is `log 2`. A small argument is scaled by a power of 2. -/
noncomputable def lnF (N : Nat) (H : Int) (A : Nat) (f : Model → Bool) : Bool :=
  Nat.ble (2*H.natAbs) A && forceNat (cond (Nat.ble N A) 0 (Nat.log2 N - Nat.log2 A + 1)) fun k => forceNat (2^k) fun s =>
  forceNat (A*s) fun B => forceInt (H*(s:Int)) fun G => forceNat (Nat.log2 (B/N)) fun e =>
  (Nat.ble (N*2^e) B && Nat.ble B (2*(N*2^e))) && recipF (2^P) K N G B fun w _ => logOfF (2^P) L N G B e w fun l =>
  forceInt (-(k:Int)) fun j => modelAxpyF l j L f

/-- `r` minus the logarithms of `(A+j*N+H*v)/N` for `j < n`. -/
noncomputable def logsF (N : Nat) (H : Int) : Nat → Nat → Model → (Model → Bool) → Bool
  | 0, _, r, f => f r
  | n+1, A, r, f => lnF P K L N H A fun l => modelAxpyF r (-1) l fun r => forceNat (A+N) fun A => logsF N H n A r f

/-- The coefficients of the Stirling series, the last one first. -/
def serC (M : Nat) : List Int :=
  [(M:Int)/156, -(691*(M:Int))/360360, (M:Int)/1188, -(M:Int)/1680, (M:Int)/1260, -(M:Int)/360, (M:Int)/12]

/-- The Stirling series in `w` with `s` terms, and a bound of the rest. -/
noncomputable def serF (s : Nat) (w : Model) (f : Model → Bool) : Bool :=
  Nat.ble s 7 && Nat.ble (2*w.hi) (2^P) && forceNat (w.hi^(2*s+1)/(11*(2^P)^(2*s)) + 1) fun e => forceInts ((serC (2^P)).drop (7-s)) fun T =>
  mulF (2^P) K w w fun u => hornerF (2^P) K u T ⟨[], 0⟩ fun p => mulF (2^P) K w p fun q => addF q ⟨[], e⟩ f

/-- `((a+b*v)*p + b*z)/d` for the coefficients `p`. -/
def tilt (a b : Int) (d : Nat) : Int → List Int → List Int
  | z, [] => [b*z/(d:Int)]
  | z, c::l => (a*c + b*z)/(d:Int) :: tilt a b d c l

noncomputable def tiltF (a b : Int) (d : Nat) : Int → List Int → (List Int → Bool) → Bool
  | z, [], f => forceInt (b*z/(d:Int)) fun c => f [c]
  | z, c::l, f => forceInt ((a*c + b*z)/(d:Int)) fun q => tiltF a b d c l fun l => f (q::l)

theorem tiltF_eq (a b : Int) (d : Nat) (z : Int) (l : List Int) (f : List Int → Bool) : tiltF a b d z l f = f (tilt a b d z l) := by
  induction l generalizing z f with
  | nil => simp only [tiltF, forceInt_eq, tilt]
  | cons c l ih => simp only [tiltF, forceInt_eq, ih, tilt]

/-- `log (2*π)/2` in units of `2^-140`. -/
def root : Nat := 1280813380131804953049154421862698133372155

theorem root_ok : (ratioF (2^150) Trig.pi330 (2^331) fun a => ratioF (2^150) 2 1 fun b => modelAxpyF a 2 b fun m =>
    decide ((m.c.headD 0 - ((root*2^11 : Nat) : Int)).natAbs + m.e ≤ 2^11)) = true := by decide +kernel

/-- `log (Gamma ((A+H*v)/N))` by the Stirling series with `s` terms. -/
noncomputable def bigF (s N : Nat) (H : Int) (A : Nat) (f : Model → Bool) : Bool :=
  Nat.ble (2*H.natAbs) A && forceNat (Nat.log2 (A/N)) fun e => (Nat.ble (N*2^e) A && Nat.ble A (2*(N*2^e))) &&
  recipF (2^P) K N H A fun w _ => logOfF (2^P) L N H A e w fun l => forceInt ((2*A : Nat) - (N:Int)) fun a => forceInt (2*H) fun b =>
  forceNat (2*N) fun d => tiltF a b d 0 l.c fun p => forceNat (l.e*(a.natAbs + b.natAbs)/d + l.c.length + 2) fun e =>
  forceInt (((root*2^P/2^140 : Nat) : Int) - (A:Int)*2^P/(N:Int)) fun c => forceInt (-H*2^P/(N:Int)) fun h =>
  addF ⟨p, e⟩ ⟨[c, h], 4⟩ fun p => serF P K s w fun q => addF p q f

/-- `log (Gamma ((A+H*v)/N))` by `n` steps of the recurrence. -/
noncomputable def lgamF (n s N : Nat) (H : Int) (A : Nat) (f : Model → Bool) : Bool :=
  forceNat (A+n*N) fun B => bigF P K L s N H B fun r => logsF P K L N H n A r f

/-! The generators. -/

/-- `log (Gamma x)`. -/
noncomputable def posG (n s : Nat) : Gen := fun N H A f => Nat.ble (2*H) A && lgamF P K L n s N H A f

/-- `log |Gamma (-x)|` for `0 < x < 1`. -/
noncomputable def negG (n s : Nat) : Gen := fun N H A f => Nat.ble (A+2*H) N && Nat.blt A N &&
  forceNat (N-A) fun B => forceInt (-(H:Int)) fun G => lgamF P K L n s N G B fun r => lnF P K L N H A fun l => modelAxpyF r (-1) l f

/-- `-log r - log (1-r)`. -/
noncomputable def poleG : Gen := fun N H A f => Nat.ble (A+2*H) N && Nat.blt A N && forceNat (N-A) fun B => forceInt (-(H:Int)) fun G =>
  lnF P K L N H A fun a => lnF P K L N G B fun b => modelAxpyF ⟨[], 0⟩ (-1) a fun a => modelAxpyF a (-1) b f

/-- `log (Gamma (1+r)) + log (Gamma (2-r))`. -/
noncomputable def ringG (n s : Nat) : Gen := fun N H A f => Nat.ble (2*H) (N+A) && Nat.ble (A+2*H) (2*N) && Nat.blt A (2*N) &&
  forceNat (2*N-A) fun B => forceInt (-(H:Int)) fun G =>
  forceNat (N+A) fun C => lgamF P K L n s N H C fun a => lgamF P K L n s N G B fun b => addF a b f

/-- `-log (Gamma (1+a))`. -/
noncomputable def leftG (n s : Nat) : Gen := fun N H A f => forceNat (N+A) fun B => Nat.ble (2*H) B && lgamF P K L n s N H B fun a =>
  modelAxpyF ⟨[], 0⟩ (-1) a f

/-- The polynomial with the coefficients `l/2^Q`, the last one first, at `(a+b*v)/d`, continued from `p`. -/
noncomputable def polyF (Q : Nat) (a b : Int) (d : Nat) : List Int → Model → (Model → Bool) → Bool
  | [], p, f => f p
  | c::l, p, f => tiltF a b d 0 p.c fun q => forceNat (p.e*(a.natAbs + b.natAbs)/d + p.c.length + 2) fun e =>
    forceInt (c*2^P/((2^Q : Nat):Int)) fun c => addF (Model.const c) ⟨q, e⟩ fun p => polyF Q a b d l p f

/-- `log |Gamma (x)|` or `log |Gamma (-x)|` for small `x`: `-log x` plus the polynomial of `log (Gamma (1+x))` at `x` or `-x`. The
polynomial holds up to `1/128` within `2^-80`. -/
noncomputable def smallG (neg : Bool) (Q : Nat) (R : List Int) : Gen := fun N H A f => Nat.ble (128*(A+H)) N &&
  lnF P K L N H A fun l => forceInt (cond neg (-(A:Int)) A) fun a => forceInt (cond neg (-(H:Int)) H) fun b =>
  polyF P Q a b N R ⟨[], 0⟩ fun p => modelAxpyF p (-1) l fun p => forceNat (2^P/2^80 + 1) fun e => addF p ⟨[], e⟩ f

end AsIf.Lgamma
