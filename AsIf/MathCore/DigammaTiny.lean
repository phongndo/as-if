import AsIf.MathCore.DigammaRun
import AsIf.MathCore.Cut

/-! The check of one input below `2^-26` in magnitude: `digamma x = -1/x - 0.5772156…` up to `2|x|`. -/

namespace AsIf.Digamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.BesselJ.Run

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

noncomputable def smallK (x : W) (k : Int → Int → Bool) : Bool :=
  wordK (split x).1 fun s e => and (decide (0 < s)) (divD (2^149) 0 149 s 0 e fun h l u =>
  forceInt (cond (!(x &&& 0x80000000#32 != 0)) (-h) h) fun h => forceInt (cond (!(x &&& 0x80000000#32 != 0)) (-l) l) fun l =>
  cond (BitVec.ule 0x26800000#32 (mag x))
    (pairK ⟨0xbf13c468#32, 0x31e4127a#32⟩ fun ch cl ce => wordK (((split x).2 + 127#32) <<< 23) fun q qe =>
      mulW ch cl ce q qe fun a b c => addD h l u a b c fun h l _ => k h l) (k h l))

theorem flipK_sound {r : DF} {h l : Int} (hr : IsD r h l) (s : Bool) : IsD (flip s r) (cond s (-h) h) (cond s (-l) l) := by
  cases s
  · exact hr
  · exact hr.neg

theorem smallK_sound {x : W} {k : Int → Int → Bool} (H : smallK x k = true) : ∃ h l, IsD (small x) h l ∧ k h l = true := by
  unfold smallK at H
  obtain ⟨_, s, H⟩ := wordK_sound H
  rw [Bool.and_eq_true] at H
  obtain ⟨_, _, _, d, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0#32⟩) (b := ⟨(split x).1, 0#32⟩) ⟨one_is, zero_is⟩ ⟨s, zero_is⟩ H.2
  simp only [forceInt_eq] at H
  have f := flipK_sound d (!(x &&& 0x80000000#32 != 0))
  unfold small
  dsimp only
  revert H; cases BitVec.ule 0x26800000#32 (mag x) <;> intro H
  · rw [Bool.cond_false] at H ⊢; exact ⟨_, _, f, H⟩
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, c, H⟩ := pairK_sound H
    obtain ⟨_, q, H⟩ := wordK_sound H
    obtain ⟨_, _, _, m, H⟩ := mulW_sound c q.fin q.eq H
    obtain ⟨_, _, _, r, H⟩ := addD_sound f m H
    exact ⟨_, _, r, H⟩

/-- The pair times `2^p` rounds to the word `c`, and between the midpoints around `c` is `2^(p+23)/M ± g` for all `g` between
`0.5772156` and `0.5772158`. -/
noncomputable def tinyOk (x : W) : Bool := smallK x fun h l =>
  forceNat ((split x).1.toNat - 127*2^23 + 2^23) fun M => forceNat (-(split x).2).toNat fun p => forceNat ((h+l).natAbs*2^p) fun v =>
  forceNat (Nat.sub (length v) 23) fun e => forceNat (Nat.add (Nat.mul e 8388608) (Nat.shiftRight v e)) fun c =>
  forceNat (cond (Nat.blt (mid c) (2*v) || (Nat.beq (mid c) (2*v) && Nat.beq (c % 2) 1)) (c+1) c) fun c =>
  forceNat (mid (c-1)) fun a => forceNat (mid c) fun b => forceNat (2^(p+23)*10^7) fun q =>
  Nat.blt 0 c && Nat.blt c 2139095040 && (Nat.blt a (2*v) || (Nat.beq a (2*v) && Nat.beq (c % 2) 0)) &&
  (Nat.blt (2*v) b || (Nat.beq (2*v) b && Nat.beq (c % 2) 0)) &&
  cond (!(x &&& 0x80000000#32 != 0))
    (decide (h + l < 0) && Nat.blt (a*(M*10^7)) (2^150*(q + 5772156*M)) && Nat.blt (2^150*(q + 5772158*M)) (b*(M*10^7)))
    (decide (0 < h + l) && Nat.blt (a*(M*10^7) + 2^150*(5772158*M)) (2^150*q) && Nat.blt (2^150*q) (b*(M*10^7) + 2^150*(5772156*M)))

/-- The result is right, or the table holds the input. -/
noncomputable def tinyOr (x : W) : Bool := tinyOk x || isHard x

noncomputable def tinyAll (neg : Bool) (b : Nat) (l : List Nat) : Bool := l.all fun i => forceWord (word neg b i) tinyOr

/-- The two inputs with the magnitude word `n`. -/
noncomputable def twice (n : Nat) : Bool := forceNat n fun n => forceWord (BitVec.ofNat 32 n) tinyOr && forceWord (BitVec.ofNat 32 (2^31 + n)) tinyOr

/-- The inputs with the significand `(2^23+m)/2^23` below `2^-45`, of both signs. -/
noncomputable def lowAll (l : List Nat) : Bool := l.all fun m =>
  ((List.range 81).all fun f => twice ((f+1)*2^23 + m)) &&
  (Nat.beq (m % 2) 1 || twice ((2^23+m)/2)) && (Nat.blt 0 (m % 4) || Nat.beq m 0 || twice ((2^23+m)/4))

end AsIf.Digamma
