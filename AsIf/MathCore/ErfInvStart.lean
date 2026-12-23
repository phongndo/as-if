import AsIf.MathCore.ErfInvMain
import AsIf.MathCore.ErfcfPatch
import AsIf.MathCore.StirlingModel

/-!
The polynomials for the first value `y` of the inverse error functions, on small cells. For the tail let
`s = sqrt (-log q)` be the root. The kernel compares `erfc (P(s) ± H)` with `exp (-s^2)` at the center of a cell and bounds
`2*s*M(P(s)) - P'(s)` on the cell, which tells how `log (erfc (P(s))) + s^2` moves.
-/

namespace AsIf.ErfInv
open MathCore EFT.Lane Mills Stirling Sweep Poly
open Erf (kappa erfList total)
set_option exponentiation.threshold 6000
set_option Elab.async false

variable {α : Type}

/-! ### Polynomials of models, with 64 bits and 7 coefficients -/

/-- The constant `n/d`. -/
def constM (n : Int) (d : Nat) : Model := Model.const (n*((2^64 : Nat) : Int)/(d:Int))

/-- `p := p*w + c` for a list of numbers in units of `2^-149`, and the derivative `q := q*w + p`. -/
def hornerD (w : Model) : List Int → Model → Model → Model × Model
  | [], p, q => (p, q)
  | c::l, p, q => hornerD w l ((constM c (2^149)).add (p.mul (2^64) 7 w)) ((q.mul (2^64) 7 w).add p)

noncomputable def hornerDF (w : Model) : List Int → Model → Model → (Model → Model → α) → α
  | [], p, q, f => f p q
  | c::l, p, q, f => forceNat (2^64) fun M => forceInt (c*(M:Int)/((2^149 : Nat) : Int)) fun k => mulF M 7 p w fun r => mulF M 7 q w fun s =>
    addF (Model.const k) r fun r => addF s p fun s => hornerDF w l r s f

theorem hornerDF_eq (w : Model) (l : List Int) (p q : Model) (f : Model → Model → α) :
    hornerDF w l p q f = f (hornerD w l p q).1 (hornerD w l p q).2 := by
  induction l generalizing p q with
  | nil => rfl
  | cons c l ih => simp only [hornerDF, forceNat_eq, forceInt_eq, mulF_eq, addF_eq, ih, hornerD, constM]

/-- The polynomial in `w` with the coefficients of a list, in units of `1/d`. -/
def lineM (d : Nat) (w : Model) : List Int → Model
  | [] => ⟨[], 0⟩
  | c::l => (constM c d).add ((lineM d w l).mul (2^64) 7 w)

noncomputable def lineMF (d : Nat) (w : Model) : List Int → (Model → α) → α
  | [], f => f ⟨[], 0⟩
  | c::l, f => lineMF d w l fun p => forceNat (2^64) fun M => forceInt (c*(M:Int)/(d:Int)) fun k => mulF M 7 p w fun p =>
    addF (Model.const k) p f

theorem lineMF_eq (d : Nat) (w : Model) (l : List Int) (f : Model → α) : lineMF d w l f = f (lineM d w l) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => simp only [lineMF, forceNat_eq, forceInt_eq, mulF_eq, addF_eq, ih, lineM, constM]

/-! ### The tail -/

/-- `s = (2*i+v)/64`. -/
def rootM (i : Nat) : Model := ⟨[((i*2^59 : Nat) : Int), 2^58], 0⟩

/-- The first polynomial and its derivative. The center of the argument is `0x400570a4*2^-22`. -/
def nearM (i : Nat) : Model × Model :=
  hornerD ⟨[((i*2^59 : Nat) : Int)-val 0x400570a4#32/2^85, 2^58], 0⟩ (nearT.map val) (constM (-val 0x3862fe33#32) (2^149)) ⟨[], 0⟩

/-- `1/s - c`, and the polynomial in it. -/
def farU (i : Nat) : Model := (recip (2^64) 7 64 1 (2*i)).1.add ⟨[-(val 0x3e5eb852#32/2^85)], 0⟩
def farQ (i : Nat) : Model × Model := hornerD (farU i) (farT.map val) (constM (val 0x43084d13#32) (2^149)) ⟨[], 0⟩
/-- The second polynomial times `s`, and its derivative `Q - Q'/s`. -/
def farM (i : Nat) : Model × Model :=
  ((farQ i).1.mul (2^64) 7 (rootM i), (farQ i).1.axpy (-1) ((farQ i).2.mul (2^64) 7 (recip (2^64) 7 64 1 (2*i)).1))

noncomputable def nearMF (i : Nat) (f : Model → Model → α) : α :=
  forceInt (((i*2^59 : Nat) : Int)-val 0x400570a4#32/2^85) fun a => forceInt (2^58) fun b => Cell.forceInts (nearT.map val) fun l =>
  forceInt (-val 0x3862fe33#32*((2^64 : Nat) : Int)/((2^149 : Nat) : Int)) fun k => hornerDF ⟨[a, b], 0⟩ l (Model.const k) ⟨[], 0⟩ f
theorem nearMF_eq (i : Nat) (f : Model → Model → α) : nearMF i f = f (nearM i).1 (nearM i).2 := by
  simp only [nearMF, forceInt_eq, Cell.forceInts_eq, hornerDF_eq, nearM, constM]

noncomputable def farMF (i : Nat) (f : Model → Model → α) : α :=
  forceNat (2^64) fun M => recipF M 7 64 1 (2*i) fun r _ => forceInt (-(val 0x3e5eb852#32/2^85)) fun a => addF r ⟨[a], 0⟩ fun u =>
  Cell.forceInts (farT.map val) fun l => forceInt (val 0x43084d13#32*(M:Int)/((2^149 : Nat) : Int)) fun k =>
  hornerDF u l (Model.const k) ⟨[], 0⟩ fun p q => forceInt ((i*2^59 : Nat) : Int) fun a => forceInt (2^58) fun b =>
  mulF M 7 p ⟨[a, b], 0⟩ fun y => mulF M 7 q r fun q => modelAxpyF p (-1) q fun d => f y d
theorem farMF_eq (i : Nat) (f : Model → Model → α) : farMF i f = f (farM i).1 (farM i).2 := by
  simp only [farMF, forceNat_eq, forceInt_eq, recipF_eq, addF_eq, Cell.forceInts_eq, hornerDF_eq, mulF_eq, modelAxpyF_eq, farM, farQ,
    farU, constM, rootM]

/-- The index of the table near the first value. -/
def spot (Y : Model) : Nat := ((Y.c.headD 0).toNat+2^58)/2^59
/-- `16*y - j/2`. -/
def spotM (Y : Model) : Model := (Model.mk [-((spot Y*2^63 : Nat) : Int)] 0).axpy 16 Y
/-- `M(y)`. -/
def millsM (Y : Model) : Model := lineM (2^110) (spotM Y) (ratioCell 2 (spot Y) 4)
/-- `2*s*M(y) - y'`. -/
def residM (i : Nat) (Y D : Model) : Model := D.axpy (-2) ((rootM i).mul (2^64) 7 (millsM Y))

/-- The tail of the error function at `m*2^-64`. -/
def erfcAt (j m : Int) (L : List Int) : Int := eval L (m-j*2^59)

/-- `y` with its derivative is the inverse of `erfc` at `exp (-s^2)`, up to `rel/2^28` of it. The numbers `ρ` and `μ` bound the
derivative of `log (erfc y) + s^2` and its change on the cell. Also `s^2 ≤ (48+rel)/40*y^2`. -/
noncomputable def fitOk (i rel : Nat) (Y D : Model) : Bool :=
  forceNat (Y.c.headD 0).toNat fun c0 => forceNat ((c0+2^58)/2^59) fun j => forceInt (-((j*2^63 : Nat) : Int)) fun a =>
  modelAxpyF ⟨[a], 0⟩ 16 Y fun t => forceNat t.hi fun th => growI 2 j 5 4 30 0 0 (ratioAt 2 j) (-2^(115+4)) fun C =>
  residN 2 j 5 4 0 0 (-2^(115+4)) C 0 fun tot => lineMF (2^110) t C fun m => forceNat (2^64) fun M =>
  forceInt ((i*2^59 : Nat) : Int) fun a => forceInt (2^58) fun b => mulF M 7 ⟨[a, b], 0⟩ m fun sm => modelAxpyF D (-2) sm fun R =>
  forceNat (R.hi+1) fun ρ => forceInt (m.lo-1) fun ml => forceInt Y.lo fun yl => forceInt (rel*yl/2^28) fun H =>
  forceNat ((((ρ:Int)*32+(2*i+1)*H)*2^60/(2048*(ml-H))).toNat+1) fun μ => forceInt ((c0:Int)-Y.e+H) fun m1 => forceInt ((c0:Int)+Y.e-H) fun m2 =>
  Nat.ble th M && Nat.ble tot (2^28) && Nat.ble j 332 && Nat.ble i 416 && Nat.ble 1 i && decide ((c0:Int) = Y.c.headD 0) && decide (0 ≤ H) && decide (H < ml) &&
  decide (((ρ:Int)*32+(2*i+1)*H)*2^60 ≤ (μ:Int)*(2048*(ml-H))) && Nat.ble μ (2^50) && decide (H*2^28 ≤ rel*yl) && decide (H < yl) &&
  decide (((2*i+1)^2*2^116*40 : Nat) ≤ (48+rel)*yl^2) && decide (((j:Int)-1)*2^59 ≤ m1) && decide (m1 ≤ ((j:Int)+1)*2^59) && decide (((j:Int)-1)*2^59 ≤ m2) && decide (m2 ≤ ((j:Int)+1)*2^59) &&
  tailLineI 2 kappa j 64 fun L => forceNat (tailScale 64) fun U => forceInt ((2^(U-77) : Nat) : Int) fun E =>
  forceInt ((2^(110+(gaussAt 2 i).2) : Nat) : Int) fun P => forceInt (((gaussAt 2 i).1*2^(U+(gaussAt 2 j).2) : Nat) : Int) fun A =>
  Arc.evalI L (m1-j*2^59) fun S1 => Arc.evalI L (m2-j*2^59) fun S2 =>
  decide ((S1+E)*P*2^60 ≤ A*(2^60-μ-1)) && decide (A*2^60 ≤ (S2-E)*P*(2^60-μ-1))

/-- What `fitOk` says. -/
theorem fitOk_spec {i rel : Nat} {Y D : Model} (h : fitOk i rel Y D = true) :
    ∃ (μ : Nat) (H : Int), let c0 := Y.c.headD 0; let j := spot Y; let m1 := c0-Y.e+H; let m2 := c0+Y.e-H; let ml := (millsM Y).lo-1
    let L := tailLine 2 kappa j 64; let U := tailScale 64; let E : Int := (2^(U-77) : Nat); let P : Int := (2^(110+(gaussAt 2 i).2) : Nat)
    let A : Int := ((gaussAt 2 i).1*2^(U+(gaussAt 2 j).2) : Nat)
    (spotM Y).hi ≤ 2^64 ∧ total (resid 2 j 5 4 0 0 (-2^(115+4)) (ratioCell 2 j 4)) ≤ 2^28 ∧ j ≤ 332 ∧ i ≤ 416 ∧ 1 ≤ i ∧ 0 ≤ c0 ∧ 0 ≤ H ∧ H < ml ∧
    ((((residM i Y D).hi+1 : Nat) : Int)*32+(2*i+1)*H)*2^60 ≤ (μ:Int)*(2048*(ml-H)) ∧ μ ≤ 2^50 ∧ H*2^28 ≤ rel*Y.lo ∧ H < Y.lo ∧ ((2*i+1)^2*2^116*40 : Nat) ≤ (48+rel)*Y.lo^2 ∧
    ((j:Int)-1)*2^59 ≤ m1 ∧ m1 ≤ ((j:Int)+1)*2^59 ∧ ((j:Int)-1)*2^59 ≤ m2 ∧ m2 ≤ ((j:Int)+1)*2^59 ∧
    (eval L (m1-j*2^59)+E)*P*2^60 ≤ A*(2^60-μ-1) ∧ A*2^60 ≤ (eval L (m2-j*2^59)-E)*P*(2^60-μ-1) := by
  simp only [fitOk, forceNat_eq, forceInt_eq, modelAxpyF_eq, growI_eq, residN_eq, lineMF_eq, mulF_eq, tailLineI_eq, Arc.evalI_eq,
    Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.add_zero] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, k⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17, h18⟩ := h
  rw [h6] at h13 h14 h15 h16 h17 h18
  exact ⟨_, _, h1, h2, h3, h4, h5, by omega, h7, h8, h9, h10, h11, h12, k, h13, h14, h15, h16, h17, h18⟩

noncomputable def nearOk (i rel : Nat) : Bool := nearMF i fun Y D => fitOk i rel Y D
noncomputable def farOk (i rel : Nat) : Bool := farMF i fun Y D => fitOk i rel Y D

/-- The error in units of `2^-28` of the value: 3 of the last places, and 1 from `y = 3/2` on. -/
def relOf (i : Nat) : Nat := cond (Nat.ble i 56) 48 16

/-! ### The center -/

/-- `x^2 = (2*i+1+v)/128`. -/
def squareM (i : Nat) : Model := ⟨[(((2*i+1)*2^57 : Nat) : Int), 2^57], 0⟩
/-- The polynomial of the first value. -/
def midP (i : Nat) : Model :=
  (hornerD ⟨[(((2*i+1)*2^57 : Nat) : Int)-9*2^59, 2^57], 0⟩ (midT.map val) (constM (val 0x3f3e1c68#32) (2^149)) ⟨[], 0⟩).1

/-- `erf (x*p)/x`, from the series of `erf (4*v)/v` in `v^2`. -/
def midM (i : Nat) : Model :=
  ((midP i).mul (2^64) 7 (lineM (2^128) (((squareM i).mul (2^64) 7 ((midP i).mul (2^64) 7 (midP i))).div 16) erfList)).div 4

/-- The first value of the center solves the equation up to `2^-24` of `x`. -/
noncomputable def midOk (i : Nat) : Bool :=
  forceNat (2^64) fun M => forceInt (((2*i+1)*2^57 : Nat) : Int) fun a => forceInt (a-9*2^59) fun b => forceInt (2^57) fun c =>
  Cell.forceInts (midT.map val) fun l => forceInt (val 0x3f3e1c68#32*(M:Int)/((2^149 : Nat) : Int)) fun k =>
  hornerDF ⟨[b, c], 0⟩ l (Model.const k) ⟨[], 0⟩ fun p _ => decide (2^63 ≤ p.lo) && Nat.ble p.hi (2^65) && mulF M 7 p p fun q => mulF M 7 ⟨[a, c], 0⟩ q fun w => divF w 16 fun w =>
  Cell.forceInts erfList fun L => lineMF (2^128) w L fun e => mulF M 7 p e fun e => divF e 4 fun e => addF e ⟨[-2^64], 0⟩ fun e =>
  forceNat w.hi fun w => Nat.ble w M && Nat.ble e.hi (2^40)

theorem midOk_spec {i : Nat} (h : midOk i = true) : 2^63 ≤ (midP i).lo ∧ (midP i).hi ≤ 2^65 ∧
    (((squareM i).mul (2^64) 7 ((midP i).mul (2^64) 7 (midP i))).div 16).hi ≤ 2^64 ∧ ((midM i).add ⟨[-2^64], 0⟩).hi ≤ 2^40 := by
  simp only [midOk, forceNat_eq, forceInt_eq, Cell.forceInts_eq, hornerDF_eq, mulF_eq, divF_eq, lineMF_eq, addF_eq, Bool.and_eq_true,
    Nat.ble_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end AsIf.ErfInv
