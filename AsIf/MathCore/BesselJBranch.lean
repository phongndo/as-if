import AsIf.MathCore.BesselJWaves
import AsIf.MathCore.BesselJTurns

/-!
The branch `x ≥ 8` on one input.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r : DF} {x y : Int}

/-! ### The whole branch -/

/-- `quad`. -/
noncomputable def quadR (q : Nat) (sh sl : Int) (se : Nat) (ch cl : Int) (ce : Nat) (k : Int → Int → Nat → Int → Int → Nat → Bool) : Bool :=
  match q with
  | 0 => k ch cl ce sh sl se
  | 1 => negK sh sl fun sh sl => k sh sl se ch cl ce
  | 2 => negK ch cl fun ch cl => negK sh sl fun sh sl => k ch cl ce sh sl se
  | _ => negK ch cl fun ch cl => k sh sl se ch cl ce

theorem quadR_sound {q : Nat} (hq : q < 4) {t : DF × DF} {sh sl ch cl : Int} {se ce : Nat} (hs : IsD t.1 sh sl) (hc : IsD t.2 ch cl)
    {k : Int → Int → Nat → Int → Int → Nat → Bool} (ok : quadR q sh sl se ch cl ce k = true) :
    ∃ ah al ae bh bl be, IsD (quad (BitVec.ofNat 32 q) t).1 ah al ∧ IsD (quad (BitVec.ofNat 32 q) t).2 bh bl ∧ k ah al ae bh bl be = true := by
  match q, hq with
  | 0, _ => exact ⟨_, _, _, _, _, _, hc, hs, ok⟩
  | 1, _ => unfold quadR at ok; simp only [negK_eq] at ok; exact ⟨_, _, _, _, _, _, hs.neg, hc, ok⟩
  | 2, _ => unfold quadR at ok; simp only [negK_eq] at ok; exact ⟨_, _, _, _, _, _, hc.neg, hs.neg, ok⟩
  | 3, _ => unfold quadR at ok; simp only [negK_eq] at ok; exact ⟨_, _, _, _, _, _, hs, hc.neg, ok⟩

/-- `P*cos χ - Q*sin χ` or `P*sin χ + Q*cos χ`. -/
noncomputable def oscR (second : Bool) (ph pl : Int) (pe : Nat) (qh ql : Int) (qe : Nat) (ch cl : Int) (ce : Nat) (sh sl : Int) (se : Nat)
    (k : Int → Int → Nat → Bool) : Bool :=
  cond second (combD ph pl pe qh ql qe ch cl ce sh sl se k) (negK qh ql fun qh ql => combD ph pl pe qh ql qe sh sl se ch cl ce k)

theorem oscR_sound {second : Bool} {a t : DF × DF} {ph pl qh ql ch cl sh sl : Int} {pe qe ce se : Nat} (hp : IsD a.1 ph pl) (hq : IsD a.2 qh ql)
    (hc : IsD t.1 ch cl) (hs : IsD t.2 sh sl) {k : Int → Int → Nat → Bool} (ok : oscR second ph pl pe qh ql qe ch cl ce sh sl se k = true) :
    ∃ h l e, IsD (oscOf second a t) h l ∧ k h l e = true := by
  unfold oscR at ok
  cases second with
  | true => rw [Bool.cond_true] at ok; exact combD_sound hp hq hc hs ok
  | false => rw [Bool.cond_false, negK_eq] at ok; exact combD_sound hp hq.neg hs hc ok

/-- The result before the last scaling. -/
def resOf (second shift : Bool) (P Q : DF → DF) (c x : W) : DF :=
  asif_df_mul (oscOf second (ampOf P Q c x) (waveOf shift x)) (asif_df_mul (asif_bessel_inv_sqrt_norm (mant x)) rootTwoPi)

theorem farOf_eq (second shift : Bool) (P Q : DF → DF) (c x : W) :
    farOf second shift P Q c x = asif_mc_scale_df_pow2 (resOf second shift P Q c x) (-(halfExpo x)) := rfl

/-- The result, with a check that its high word is the rounded sum. -/
noncomputable def farR (second shift : Bool) (CP CQ : List Coef) (c x : W) (k : Int → Bool) : Bool :=
  invR x fun ih il ie => ampR CP CQ c x ih il ie fun ph pl pe qh ql qe => redR x fun q rh rl re => sincosR rh rl re fun sh sl se ch cl ce =>
  forceNat (cond shift (Nat.mod (Nat.add q 3) 4) q) fun q => quadR q sh sl se ch cl ce fun ch cl ce sh sl se =>
  oscR second ph pl pe qh ql qe ch cl ce sh sl se fun oh ol oe => forceWord (mant x) fun m => isqR m fun bh bl be =>
  pairK rootTwoPi fun th tl te => mulD bh bl be th tl te fun bh bl be => mulD oh ol oe bh bl be fun h l e =>
  forceInt (h+l) fun z => rnd 0 (Nat.add e 2) z fun _ s _ => and (decide (s = h)) (k z)

theorem farR_sound {second shift : Bool} {P Q : List DF} {CP CQ : List Coef} (hP : coefsOk P.reverse CP = true) (hQ : coefsOk Q.reverse CQ = true)
    {c x : W} {k : Int → Bool} (ok : farR second shift CP CQ c x k = true) : ∃ o : DF, ∃ z : Int, resOf second shift (evalJ P) (evalJ Q) c x = o ∧
      finite o.hi ∧ finite o.lo ∧ val o.hi + val o.lo = z ∧ val (fadd o.hi o.lo) = val o.hi ∧ finite (fadd o.hi o.lo) ∧ k z = true := by
  unfold farR at ok
  obtain ⟨_, _, _, h1, ok⟩ := invR_sound ok
  obtain ⟨_, _, _, _, _, _, h2, h3, ok⟩ := ampR_sound hP hQ h1 ok
  obtain ⟨q, _, _, _, q4, hq, h4, ok⟩ := redR_sound ok
  obtain ⟨_, _, _, _, _, _, h5, h6, ok⟩ := sincosR_sound h4 ok
  rw [forceNat_eq] at ok
  have hw : cond shift (((asif_bessel_payne_hanek x).1 - 1#32) &&& 3#32) (asif_bessel_payne_hanek x).1 =
      BitVec.ofNat 32 (cond shift (Nat.mod (Nat.add q 3) 4) q) ∧ cond shift (Nat.mod (Nat.add q 3) 4) q < 4 := by
    rw [hq]
    cases shift with
    | false => exact ⟨rfl, q4⟩
    | true => exact ⟨(by decide : ∀ q < 4, ((BitVec.ofNat 32 q - 1#32) &&& 3#32) = BitVec.ofNat 32 ((q+3)%4)) q q4, Nat.mod_lt _ (by decide)⟩
  obtain ⟨_, _, _, _, _, _, h7, h8, ok⟩ := quadR_sound hw.2 h5 h6 ok
  rw [← hw.1] at h7 h8
  obtain ⟨_, _, _, h9, ok⟩ := oscR_sound (second := second) (t := waveOf shift x) h2 h3 h7 h8 ok
  rw [forceWord_eq] at ok
  obtain ⟨_, _, _, g1, ok⟩ := isqR_sound ok
  obtain ⟨_, _, _, g2, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, g3, ok⟩ := mulD_sound g1 g2 ok
  obtain ⟨h, l, _, g4, ok⟩ := mulD_sound h9 g3 ok
  rw [forceInt_eq] at ok
  obtain ⟨_, sm, ok⟩ := rnd_sound ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  have s := add_is g4.hi g4.lo sm
  refine ⟨_, h+l, rfl, g4.hi.fin, g4.lo.fin, ?_, ?_, s.fin, ok.2⟩
  · exact congr (congrArg (fun a b : Int => a + b) g4.hi.eq) g4.lo.eq
  · exact s.eq.trans (ok.1.trans g4.hi.eq.symm)

end AsIf.BesselJ.Run
