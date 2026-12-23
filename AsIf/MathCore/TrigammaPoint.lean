import AsIf.MathCore.Cut
import AsIf.MathCore.DigammaMain
import AsIf.MathCore.TrigammaPlane
import AsIf.MathCore.TrigammaRun
import AsIf.MathCore.TrigammaMain

/-! The check of one input below 0: the code runs in the kernel, and a constant model of the function shows that the result is right. -/

namespace AsIf.Trigamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Stirling AsIf.BesselJ.Run
open AsIf.Digamma (Marks word)

set_option exponentiation.threshold 600
set_option maxRecDepth 100000
set_option Elab.async false

/-- The number `p/2^149` is the rounded value of all numbers in the model `a` with the unit `2^-P`. -/
noncomputable def lands (P : Nat) (p : Int) (a : Model) : Bool :=
  forceNat p.natAbs fun n => forceNat (Nat.sub (length n) 23) fun e => forceNat (Nat.add (Nat.mul e 8388608) (Nat.shiftRight n e)) fun c =>
  modelAxpyF ⟨[], 0⟩ (cond (decide (p < 0)) (-1) 1) a fun a =>
  Nat.blt 0 c && Nat.blt c 2139095040 && Nat.beq (value F.n c) n &&
  decide (((mid (c-1) * 2^P : Nat) : Int) < a.lo*2^150) && decide (a.hi*2^150 < mid c * 2^P)

/-- `p/2^149` is the value of the word `w`, and not 0. -/
noncomputable def codeIs (w : Nat) (p : Int) : Bool :=
  Nat.beq p.natAbs (value F.n (w % 2147483648)) && cond (Nat.ble 2147483648 w) (decide (p < 0)) (decide (0 < p))

/-- The number `p/2^149` is the rounded value of `trigamma x`, for `x < 0`. -/
noncomputable def negTest (x : W) (p : Int) : Bool := forceNat (-val x).toNat fun A => Nat.blt 0 A &&
  cond (Nat.blt A (2^149)) (below 110 1 24 (2^149) 0 A fun a => lands 110 p a)
    (forceNat (A % 2^149) fun R => Nat.blt 0 R && poles 110 1 (2^149) 0 R fun a => bulk 110 1 24 (2^149) 0 R fun b =>
      slow 110 1 24 (2^149) 0 A fun c => addF a b fun a => addF a c fun a => lands 110 p a)

/-- The same for `x > 0`. -/
noncomputable def posTest (x : W) (p : Int) : Bool := forceNat (val x).toNat fun A => Nat.blt 0 A &&
  above 110 1 24 (2^149) 0 A fun a => lands 110 p a

noncomputable def isHard (x : W) : Bool := hardWords.any fun h => Nat.beq h.toNat x.toNat

theorem isHard_mem {x : W} (h : isHard x = true) : x ∈ hardWords := by
  obtain ⟨y, m, e⟩ := List.any_eq_true.mp h
  rw [← BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true e)]; exact m

/-- The result of the code outside of the table, and how the kernel computes it. -/
def codeOf (neg : Bool) (x : W) : W := cond neg (fadd (left x).hi (left x).lo)
  (fadd (asif_trigamma_pos_df ⟨x, 0#32⟩).hi (asif_trigamma_pos_df ⟨x, 0#32⟩).lo)
noncomputable def runK (neg : Bool) (x : W) (k : Int → Bool) : Bool := cond neg (leftK x k) (rightK x k)

theorem runK_sound {neg : Bool} {x : W} {k : Int → Bool} (H : runK neg x k = true) : ∃ p, Is (codeOf neg x) p ∧ k p = true := by
  cases neg
  · exact rightK_sound H
  · exact leftK_sound H

/-- The code has the listed results. The input number of `(y, w, k)` is `y - o`. -/
noncomputable def codes (neg : Bool) (b o : Nat) (cuts : Marks) : Bool := cuts.all fun ex => ex.2.all fun h =>
  forceWord (word neg b (h.1 - o)) fun x => runK neg x (codeIs h.2.1)

/-- `codes` for the `n` listed inputs from number `i` on. -/
noncomputable def codesOn (neg : Bool) (b o i n : Nat) (cuts : Marks) : Bool :=
  (((cuts.flatMap fun ex => ex.2).drop i).take n).all fun h => forceWord (word neg b (h.1 - o)) fun x => runK neg x (codeIs h.2.1)

variable {neg : Bool} {b o i n m : Nat} {cuts : Marks}

theorem codesOn_add (h : codesOn neg b o i n cuts = true) (h1 : codesOn neg b o (i+n) m cuts = true) : codesOn neg b o i (n+m) cuts = true := by
  unfold codesOn at *; rw [List.take_add, List.all_append, h, List.drop_drop, h1, Bool.and_self]

theorem codes_all (h : codesOn neg b o 0 n cuts = true) (l : (cuts.flatMap fun ex => ex.2).length ≤ n) : codes neg b o cuts = true := by
  unfold codesOn at h; rw [List.drop_zero, List.take_of_length_le l, List.all_flatMap] at h; exact h

/-- Input numbers in the table, or with a check of the code against the constant model. -/
noncomputable def hardAll (neg : Bool) (b o : Nat) (l : List Nat) : Bool := l.all fun y =>
  forceWord (word neg b (y - o)) fun x => isHard x || runK neg x fun p => cond neg (negTest x p) (posTest x p)

/-! ### The table -/

theorem lookup_hit : ∀ l ∈ ASIF_HARD_TRIGAMMA, as_if_trigammaf_cr (at1 l 0#32) = at1 l 1#32 := by decide +kernel

theorem table_right : (ASIF_HARD_TRIGAMMA.all fun l => forceWord (at1 l 0#32) fun x => forceWord (at1 l 1#32) fun y =>
    wordK y fun p _ => cond (decide (val x < 0)) (negTest x p) (posTest x p)) = true := by decide +kernel

/-- The arithmetic of a positive input that is not in the table. -/
theorem right_eq {x : W} (lo : 0x34800000 ≤ x.toNat) (hi : x.toNat < 0x50000000) (soft : x ∉ hardWords) :
    as_if_trigammaf_cr x = codeOf false x := by
  have h := rightF_eq lo hi fun w => w
  rw [← h]
  simp only [rightF, posF_eq, Alg.addF_eq, forceWord_eq]
  cases c : hardWords.contains x with
  | true => exact absurd (List.contains_iff_mem.mp c) soft
  | false => rfl

end AsIf.Trigamma
