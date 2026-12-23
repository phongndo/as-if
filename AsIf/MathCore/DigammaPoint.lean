import AsIf.MathCore.DigammaRun
import AsIf.MathCore.DigammaMain
import AsIf.MathCore.DigammaPlane
import AsIf.MathCore.Cut

/-! The check of one input: the code runs in the kernel, and a constant model of the function shows that the result is right. -/

namespace AsIf.Digamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling AsIf.BesselJ.Run

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The number `p/2^149` is the rounded value of all numbers in the model `a` with the unit `2^-P`. -/
noncomputable def lands (P : Nat) (p : Int) (a : Model) : Bool :=
  forceNat p.natAbs fun n => forceNat (Nat.sub (length n) 23) fun e => forceNat (Nat.add (Nat.mul e 8388608) (Nat.shiftRight n e)) fun c =>
  modelAxpyF ⟨[], 0⟩ (cond (decide (p < 0)) (-1) 1) a fun a =>
  Nat.blt 0 c && Nat.blt c 2139095040 && Nat.beq (value F.n c) n &&
  decide (((mid (c-1) * 2^P : Nat) : Int) < a.lo*2^150) && decide (a.hi*2^150 < mid c * 2^P)

variable (P : Nat) (L : Model)

/-- `digamma (A/2^149)`. -/
noncomputable def psiP (A : Nat) (f : Model → Bool) : Bool :=
  cond (Nat.blt A (8*2^149)) (psiOk 24 4 (2^149) 0 A && psiF (2^P) 1 L 24 4 (2^149) 0 A f)
    <| cond (Nat.blt A (40*2^149)) (psiOk 24 5 (2^149) 0 A && psiF (2^P) 1 L 24 5 (2^149) 0 A f)
    (forceNat (length A - 149) fun e => psiOk 0 e (2^149) 0 A && psiF (2^P) 1 L 0 e (2^149) 0 A f)

/-- The number `p/2^149` is the rounded value of `digamma x`, for `x > 0`. -/
noncomputable def posTest (x : W) (p : Int) : Bool := forceNat (val x).toNat fun A => Nat.blt 0 A &&
  cond (Nat.blt A (2^149)) (psiP P L (2^149+A) fun a => recipF (2^P) 1 (2^149) 0 A fun q _ => modelAxpyF a (-1) q fun a => lands P p a)
    (psiP P L A fun a => lands P p a)

/-- The same for `x < 0`. -/
noncomputable def negTest (x : W) (p : Int) : Bool := forceNat (-val x).toNat fun A => Nat.blt 0 A &&
  cond (Nat.blt A (2^149)) (polesF (2^P) 1 (2^149) 0 A fun q => psiP P L (2*2^149-A) fun a => addF q a fun a => lands P p a)
    (forceNat (A % 2^149) fun R => turnOk 24 4 (2^149) 0 R && turnF (2^P) 1 L 24 4 (2^149) 0 R fun c =>
      psiP P L (2^149+A) fun a => addF c a fun a => lands P p a)

/-- `p/2^149` is the value of the word `w`, and not 0. -/
noncomputable def codeIs (w : Nat) (p : Int) : Bool :=
  Nat.beq p.natAbs (value F.n (w % 2147483648)) && cond (Nat.ble 2147483648 w) (decide (p < 0)) (decide (0 < p))

/-- The code has the listed results. The input number of `(y, w, k)` is `y - o`. -/
noncomputable def codes (neg : Bool) (b o : Nat) (cuts : Marks) : Bool := cuts.all fun ex => ex.2.all fun h =>
  forceWord (word neg b (h.1 - o)) fun x => cond neg (leftK x (codeIs h.2.1)) (posK x (codeIs h.2.1))

/-- Input numbers in the table, or with a check of the code against the constant model. -/
noncomputable def hardAll (neg : Bool) (b o : Nat) (l : List Nat) : Bool := withLog 110 fun L => l.all fun y =>
  forceWord (word neg b (y - o)) fun x => isHard x || cond neg (leftK x fun p => negTest 110 L x p) (posK x fun p => posTest 110 L x p)

/-- The same from `2^48` on, where the code returns the logarithm. -/
noncomputable def logAll (b : Nat) (l : List Nat) : Bool := withLog 110 fun L => l.all fun y =>
  forceWord (word false b y) fun x => isHard x || forceWord (as_if_logf_cr x) fun w => wordK w fun p _ => posTest 110 L x p

/-! ### The table -/

theorem lookup_hit : ∀ l ∈ ASIF_HARD_DIGAMMA, as_if_digammaf_cr (at1 l 0#32) = at1 l 1#32 := by decide +kernel

theorem table_right : (withLog 110 fun L => ASIF_HARD_DIGAMMA.all fun l => forceWord (at1 l 0#32) fun x => forceWord (at1 l 1#32) fun y =>
    wordK y fun p _ => cond (decide (val x < 0)) (negTest 110 L x p) (posTest 110 L x p)) = true := by decide +kernel

end AsIf.Digamma
