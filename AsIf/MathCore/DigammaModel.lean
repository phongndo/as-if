import AsIf.MathCore.StirlingModel

/-!
Taylor models of the digamma function in the kernel. The logarithm is a constant, computed by the series of the area
tangent, plus the integral of the model of the reciprocal.
-/

namespace AsIf.Digamma
open Sweep Packed Poly EFT.Lane Stirling
open Cell (forceInts forceInts_eq)

variable {α : Type} (M K : Nat)

/-! The logarithm. -/

/-- The integral of `c*H/N` from 0, without the leading 0. -/
def integ (H : Int) (N : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, c::l => c*H/((N*(k+1) : Nat) : Int) :: integ H N (k+1) l

noncomputable def integF (H : Int) (N : Nat) : Nat → List Int → (List Int → α) → α
  | _, [], f => f []
  | k, c::l, f => forceInt (c*H/((N*(k+1) : Nat) : Int)) fun c => integF H N (k+1) l fun l => f (c::l)

theorem integF_eq (H : Int) (N k : Nat) (l : List Int) (f : List Int → α) : integF H N k l f = f (integ H N k l) := by
  induction l generalizing k f with
  | nil => rfl
  | cons c l ih => simp only [integF, forceInt_eq, ih, integ]

/-- `1/(2*j+1)` for `j = n-1, ..., 0`. -/
def odds : Nat → List Int
  | 0 => []
  | n+1 => ((M/(2*n+1) : Nat) : Int) :: odds n

/-- `log (a/b)` for `b ≤ a ≤ 2*b`: twice the area tangent of `(a-b)/(a+b)`, with 48 terms. -/
def ratio (a b : Nat) : Model :=
  let z := Model.const (((a-b : Nat) : Int)*(M:Int)/((a+b : Nat) : Int))
  let p := horner M 1 (z.mul M 1 z) (odds M 48) (Model.const ((M/97 : Nat) : Int))
  Model.axpy ⟨[], M/9^48 + 1⟩ 2 (z.mul M 1 p)

noncomputable def ratioF (a b : Nat) (f : Model → α) : α :=
  forceInt (((a-b : Nat) : Int)*(M:Int)/((a+b : Nat) : Int)) fun z => mulF M 1 (Model.const z) (Model.const z) fun u =>
  forceInts (odds M 48) fun l => forceInt ((M/97 : Nat) : Int) fun c => hornerF M 1 u l (Model.const c) fun p =>
  mulF M 1 (Model.const z) p fun q => forceNat (M/9^48 + 1) fun e => modelAxpyF ⟨[], e⟩ 2 q f

theorem ratioF_eq (a b : Nat) (f : Model → α) : ratioF M a b f = f (ratio M a b) := by
  simp only [ratioF, forceInt_eq, mulF_eq, forceInts_eq, hornerF_eq, forceNat_eq, modelAxpyF_eq, ratio]

/-- `log ((B+H*v)/N)` for `2^e*N ≤ B ≤ 2^(e+1)*N`. `L` is `log 2`, and `w` the model of `N/(B+H*v)`. -/
def logOf (L : Model) (N : Nat) (H : Int) (B e : Nat) (w : Model) : Model :=
  ((ratio M B (N*2^e)).axpy (e : Int) L).add ⟨0 :: integ H N 0 w.c, w.e*H.natAbs/N + w.c.length + 1⟩

noncomputable def logOfF (L : Model) (N : Nat) (H : Int) (B e : Nat) (w : Model) (f : Model → α) : α :=
  forceNat (N*2^e) fun b => ratioF M B b fun r => forceInt (e : Int) fun j => modelAxpyF r j L fun r =>
  integF H N 0 w.c fun l => forceNat (w.e*H.natAbs/N + w.c.length + 1) fun g => addF r ⟨0::l, g⟩ f

theorem logOfF_eq (L : Model) (N : Nat) (H : Int) (B e : Nat) (w : Model) (f : Model → α) :
    logOfF M L N H B e w f = f (logOf M L N H B e w) := by
  simp only [logOfF, forceNat_eq, ratioF_eq, forceInt_eq, modelAxpyF_eq, integF_eq, addF_eq, logOf]

/-! The series. -/

/-- `B₂ₖ/(2k)` from `k = 6` down to 1. -/
def terms : List Int :=
  [-(691*(M:Int))/32760, (M:Int)/132, -(M:Int)/240, (M:Int)/252, -(M:Int)/120, (M:Int)/12]

/-- `w/2 + w^2/12 - w^4/120 + ... + w^14/12`. The error covers the next term, `3617/8160*w^16`. -/
def rest (w : Model) : Model :=
  let u := w.mul M K w
  let p := horner M K u (terms M) (Model.const ((M:Int)/12))
  ((w.div 2).add (u.mul M K p)).add ⟨[], w.hi^16/(2*M^15) + 1⟩

noncomputable def restF (w : Model) (f : Model → α) : α :=
  mulF M K w w fun u => forceInts (terms M) fun T => forceInt ((M:Int)/12) fun c =>
  hornerF M K u T (Model.const c) fun p => mulF M K u p fun q => divF w 2 fun h => addF h q fun s =>
  forceNat (w.hi^16/(2*M^15) + 1) fun e => addF s ⟨[], e⟩ f

theorem restF_eq (w : Model) (f : Model → α) : restF M K w f = f (rest M K w) := by
  simp only [restF, mulF_eq, forceInts_eq, forceInt_eq, hornerF_eq, divF_eq, addF_eq, forceNat_eq, rest]

/-- `r` minus the numbers `N/(A+j*N+H*v)` for `j < n`. -/
def steps (N : Nat) (H : Int) : Nat → Nat → Model → Model
  | 0, _, r => r
  | n+1, A, r => steps N H n (A+N) (r.axpy (-1) (recip M K N H A).1)

noncomputable def stepsF (N : Nat) (H : Int) : Nat → Nat → Model → (Model → α) → α
  | 0, _, r, f => f r
  | n+1, A, r, f => recipF M K N H A fun w _ => modelAxpyF r (-1) w fun r => forceNat (A+N) fun A => stepsF N H n A r f

theorem stepsF_eq (N : Nat) (H : Int) (n A : Nat) (r : Model) (f : Model → α) :
    stepsF M K N H n A r f = f (steps M K N H n A r) := by
  induction n generalizing A r with
  | zero => rfl
  | succ n ih => simp only [stepsF, recipF_eq, modelAxpyF_eq, forceNat_eq, ih, steps]

/-- The exponent of `B/N`, which is `e` or `e+1`. -/
def level (e B N : Nat) : Nat := bif Nat.ble (2*(N*2^e)) B then e+1 else e

/-- `digamma ((A+H*v)/N)` by `n` steps of the recurrence. `e` is a guess of the exponent of the last argument. -/
def psi (L : Model) (n e N : Nat) (H : Int) (A : Nat) : Model :=
  let B := A + n*N
  let w := (recip M K N H B).1
  steps M K N H n A ((logOf M L N H B (level e B N) w).axpy (-1) (rest M K w))

noncomputable def psiF (L : Model) (n e N : Nat) (H : Int) (A : Nat) (f : Model → α) : α :=
  forceNat (A + n*N) fun B => forceNat (level e B N) fun e => recipF M K N H B fun w _ => logOfF M L N H B e w fun l =>
  restF M K w fun r => modelAxpyF l (-1) r fun r => stepsF M K N H n A r f

theorem psiF_eq (L : Model) (n e N : Nat) (H : Int) (A : Nat) (f : Model → α) :
    psiF M K L n e N H A f = f (psi M K L n e N H A) := by
  simp only [psiF, forceNat_eq, recipF_eq, logOfF_eq, restF_eq, modelAxpyF_eq, stepsF_eq, psi]

/-- What `psi` needs. -/
def psiOk (n e N H A : Nat) : Bool :=
  Nat.ble (2*H) A && Nat.ble (N*2^(level e (A+n*N) N)) (A+n*N) && Nat.ble (A+n*N) (2*(N*2^(level e (A+n*N) N)))


/-- `1/r - 1/(1-r)` for `r = (R+H*v)/N`. -/
def poles (N : Nat) (H : Int) (R : Nat) : Model := (recip M K N H R).1.axpy (-1) (recip M K N (-H) (N-R)).1

noncomputable def polesF (N : Nat) (H : Int) (R : Nat) (f : Model → α) : α :=
  recipF M K N H R fun a _ => forceNat (N-R) fun S => forceInt (-H) fun G => recipF M K N G S fun b _ => modelAxpyF a (-1) b f

theorem polesF_eq (N : Nat) (H : Int) (R : Nat) (f : Model → α) : polesF M K N H R f = f (poles M K N H R) := by
  simp only [polesF, recipF_eq, forceNat_eq, forceInt_eq, modelAxpyF_eq, poles]

/-- `π*cot (π*r)` for `r = (R+H*v)/N`, as `1/r - 1/(1-r) + digamma (2-r) - digamma (1+r)`. -/
def turn (L : Model) (n e N : Nat) (H : Int) (R : Nat) : Model :=
  ((poles M K N H R).add (psi M K L n e N (-H) (2*N-R))).axpy (-1) (psi M K L n e N H (N+R))

noncomputable def turnF (L : Model) (n e N : Nat) (H : Int) (R : Nat) (f : Model → α) : α :=
  polesF M K N H R fun p => forceNat (2*N-R) fun S => forceInt (-H) fun G => psiF M K L n e N G S fun a => addF p a fun p =>
  forceNat (N+R) fun T => psiF M K L n e N H T fun b => modelAxpyF p (-1) b f

theorem turnF_eq (L : Model) (n e N : Nat) (H : Int) (R : Nat) (f : Model → α) :
    turnF M K L n e N H R f = f (turn M K L n e N H R) := by
  simp only [turnF, polesF_eq, forceNat_eq, forceInt_eq, psiF_eq, addF_eq, modelAxpyF_eq, turn]

/-- What `turn` needs. -/
def turnOk (n e N H R : Nat) : Bool :=
  Nat.ble (2*H) R && Nat.ble (R+2*H) N && Nat.blt 0 R && Nat.blt R N && psiOk n e N H (2*N-R) && psiOk n e N H (N+R)

end AsIf.Digamma
