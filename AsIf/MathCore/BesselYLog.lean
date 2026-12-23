import AsIf.MathCore.BesselJNear
import AsIf.MathCore.InvsoftplusLog

/-!
The code of `y0f` and `y1f` below 8 on one input, with the evaluator of `BesselJRun.lean`: the logarithm, and the ranges around it.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ
open AsIf.Invsoftplus (lnAt lnRest lnTable lnBody sigOf expOf ln_eq)
open AsIf.Softplus (reduced)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

/-- `fmaf`. -/
noncomputable def fmaV (U : Nat) (a b c : Int) (k : Int → Nat → Bool) : Bool :=
  forceInt (a*b + c*2^149) fun x => rnd 149 U x fun _ p e => forceNat (Nat.sub e 149) fun e => k p e

theorem fmaV_sound {a b c : W} {x y z : Int} {U : Nat} {k : Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (hc : Is c z)
    (h : fmaV U x y z k = true) : ∃ p e, Is (fmaf a b c) p ∧ k p e = true := by
  unfold fmaV at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  rw [forceNat_eq] at h
  exact ⟨_, _, fma_is ha.fin ha.eq hb.fin hb.eq hc sm, h⟩

/-! ### The logarithm -/

theorem ln_consts : Is 0x3e124925#32 101946268322064548481017704916588144988520448 ∧ Is (fneg 0x3e2aaaab#32) (-118937311270104645514632825197610088779481088) ∧
    Is 0x3e4ccccd#32 142724771397360781361693993591040810086825984 ∧ Is (fneg 0x3e800000#32) (-178405961588244985132285746181186892047843328) ∧
    Is 0x3eaaaaab#32 237874622540209291029265650395220177558962176 ∧ Is 0xb22aaaab#32 (-7089216188794651360191871237612371968) ∧
    Is (fneg 0x3f000000#32) (-356811923176489970264571492362373784095686656) ∧ Is 0x3f800000#32 713623846352979940529142984724747568191373312 ∧
    Is (fneg 0x3f800000#32) (-713623846352979940529142984724747568191373312) ∧ Is 0x3f317218#32 494646358439118383336582547474078384059842560 ∧
    Is 0xb102e308#32 (-1359206664829713270019802594384281600) ∧ Is 0xa4ca86c4#32 (-62678893627570706642278285312) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

/-- `lnBody`. -/
noncomputable def bodyR (zh zl : Int) (ze : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.add ze 152) fun U =>
  fmaV 298 zh 101946268322064548481017704916588144988520448 (-118937311270104645514632825197610088779481088) fun t _ =>
  fmaV 298 zh t 142724771397360781361693993591040810086825984 fun t _ =>
  fmaV 298 zh t (-178405961588244985132285746181186892047843328) fun t _ =>
  forceInt (zh*t) fun x => rnd 149 U x fun _ t _ =>
  addW 237874622540209291029265650395220177558962176 (-7089216188794651360191871237612371968) 147 t 146 fun ph pl pe =>
  mulD ph pl pe zh zl ze fun ph pl pe =>
  addW ph pl pe (-356811923176489970264571492362373784095686656) 148 fun ph pl pe =>
  mulD ph pl pe zh zl ze fun ph pl pe =>
  addW ph pl pe 713623846352979940529142984724747568191373312 149 fun ph pl pe =>
  mulD ph pl pe zh zl ze k

theorem bodyR_sound {z : DF} {zh zl : Int} {ze : Nat} {k : Int → Int → Nat → Bool} (hz : IsD z zh zl)
    (h : bodyR zh zl ze k = true) : ∃ s t e, IsD (lnBody z) s t ∧ k s t e = true := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := ln_consts
  unfold bodyR at h
  rw [forceNat_eq] at h
  obtain ⟨_, _, t1, h⟩ := fmaV_sound hz.hi c0 c1 h
  obtain ⟨_, _, t2, h⟩ := fmaV_sound hz.hi t1 c2 h
  obtain ⟨_, _, t3, h⟩ := fmaV_sound hz.hi t2 c3 h
  rw [forceInt_eq] at h
  obtain ⟨_, sm, h⟩ := rnd_sound h
  have t4 := mul_is hz.hi.fin hz.hi.eq t3.fin t3.eq sm
  obtain ⟨_, _, _, p0, h⟩ := addW_sound (a := DF.mk 0x3eaaaaab#32 0xb22aaaab#32) ⟨c4, c5⟩ t4 h
  obtain ⟨_, _, _, p1, h⟩ := mulD_sound p0 hz h
  obtain ⟨_, _, _, p2, h⟩ := addW_sound p1 c6 h
  obtain ⟨_, _, _, p3, h⟩ := mulD_sound p2 hz h
  obtain ⟨_, _, _, p4, h⟩ := addW_sound p3 c7 h
  exact mulD_sound p4 hz h

/-- `lnRest`. -/
noncomputable def lnRestR (zh zl : Int) (ze : Nat) (j : Nat) (e : W) (k : Int → Int → Nat → Bool) : Bool :=
  bodyR zh zl ze fun ph pl pe => forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b => forceWord e fun w =>
  wordK a fun ah ae => wordK b fun al _ => wordK w fun wv we => addW ah al ae wv we fun bh bl be =>
  mulD bh bl be 494646358439118383336582547474078384059842560 (-1359206664829713270019802594384281600) 148 fun mh ml me =>
  fmaV (Nat.add me 130) bh (-62678893627570706642278285312) ml fun ml _ => addD mh ml me ph pl pe k

theorem lnRestR_sound {z : DF} {zh zl : Int} {ze j : Nat} {e : W} {k : Int → Int → Nat → Bool} (hz : IsD z zh zl)
    (h : lnRestR zh zl ze j e k = true) : ∃ s t e', IsD (lnRest z j e) s t ∧ k s t e' = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l1, l2, l3⟩ := ln_consts
  unfold lnRestR at h
  obtain ⟨_, _, _, p, h⟩ := bodyR_sound hz h
  simp only [forceWord_eq] at h
  obtain ⟨_, a, h⟩ := wordK_sound h
  obtain ⟨_, b, h⟩ := wordK_sound h
  obtain ⟨_, w, h⟩ := wordK_sound h
  obtain ⟨_, _, _, bs, h⟩ := addW_sound (a := DF.mk (ASIF_LOG2_HI.getD j 0) (ASIF_LOG2_LO.getD j 0)) ⟨a, b⟩ w h
  obtain ⟨_, _, _, m, h⟩ := mulD_sound (b := DF.mk 0x3f317218#32 0xb102e308#32) bs ⟨l1, l2⟩ h
  obtain ⟨_, _, m', h⟩ := fmaV_sound bs.hi l3 m.lo h
  exact addD_sound (a := lnTable _ e) ⟨m.hi, m'⟩ p h

/-- `lnAt` for a significand of one word. -/
noncomputable def lnAtR (m e : W) (k : Int → Int → Nat → Bool) : Bool :=
  forceNat (((m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat fun j => forceWord (ASIF_LOG2_INVC.getD j 0) fun c =>
  wordK m fun mv me => wordK c fun cv ce => mulW mv 0 me cv ce fun h l u =>
  addW h l u (-713623846352979940529142984724747568191373312) 149 fun h l u => lnRestR h l u j (ofInt e) k

theorem lnAtR_sound {m e : W} {k : Int → Int → Nat → Bool} (h : lnAtR m e k = true) :
    ∃ s t e', IsD (lnAt ⟨m, 0x00000000#32⟩ e) s t ∧ k s t e' = true := by
  obtain ⟨-, -, -, -, -, -, -, -, one, -⟩ := ln_consts
  have zero : Is 0x00000000#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  unfold lnAtR at h
  rw [forceNat_eq, forceWord_eq] at h
  obtain ⟨_, a, h⟩ := wordK_sound h
  obtain ⟨_, c, h⟩ := wordK_sound h
  obtain ⟨_, _, _, p, h⟩ := mulW_sound (a := DF.mk m 0x00000000#32) ⟨a, zero⟩ c.fin c.eq h
  obtain ⟨_, _, _, z, h⟩ := addW_sound p one h
  exact lnRestR_sound (z := reduced ⟨m, 0x00000000#32⟩ _) z h

/-- The logarithm of a word. -/
noncomputable def logR (x : W) (k : Int → Int → Nat → Bool) : Bool := cond (BitVec.ult x 0x800000#32)
  (forceWord ((clz x) - 8#32) fun lz =>
    forceWord (0x3f800000#32 ||| ((x <<< lz.toNat) &&& 0x7fffff#32)) fun m => forceWord ((-126#32) - lz) fun e => lnAtR m e k)
  (forceWord ((x >>> 23) - 127#32) fun e => forceWord ((127#32 - e) <<< 23) fun s => Alg.mulF x s fun m =>
    Alg.mulF 0x00000000#32 s fun l => and (l == 0x00000000#32) (lnAtR m e k))

theorem logR_sound {x : W} {k : Int → Int → Nat → Bool} (h : logR x k = true) :
    ∃ s t e, IsD (asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩) s t ∧ k s t e = true := by
  rw [ln_eq]
  unfold logR at h
  unfold sigOf expOf
  dsimp only
  revert h
  cases BitVec.ult x 0x800000#32 <;> intro h
  · simp only [Bool.cond_false, forceWord_eq, Alg.mulF_eq, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rw [h.1]
    exact lnAtR_sound h.2
  · simp only [Bool.cond_true, forceWord_eq] at h ⊢
    exact lnAtR_sound h

/-! ### The ranges -/

end Run

open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

/-- `2/π*v`, where `w` is the size that the code multiplies with the third word of `2/π`. -/
def timesTwoPi (v : DF) (w : W) : DF :=
  ⟨(asif_df_mul ⟨0x3f22f983#32, 0x32dc9c88#32⟩ v).hi, fmaf w 0x25a94fe1#32 (asif_df_mul ⟨0x3f22f983#32, 0x32dc9c88#32⟩ v).lo⟩

def lnOf (x : W) : DF := asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩
def one2 : DF := ⟨0x3f800000#32, 0x00000000#32⟩
def recipOf (x : W) : DF := asif_df_div one2 ⟨x, 0x00000000#32⟩

/-- `2/π*(log x*J + 0) + R` for two pairs `J` and `R`. -/
def logSum (l J R : DF) : DF := asif_df_add (timesTwoPi (asif_df_mul l J) (fmul l.hi J.hi)) R

/-- `y0f` up to 3/4, and below `2^-26`. -/
def y0Low (T R : List DF) (x : W) : DF := logSum (lnOf x) (evenOf T x) (evenOf R x)
def y0Tiny (r : DF) (x : W) : DF := logSum (lnOf x) one2 r

/-- `log x*J_1 x - 1/x`. -/
def innerOf (T : List DF) (x : W) : DF :=
  asif_df_add (asif_df_mul (lnOf x) (oddOf T x)) ⟨fneg (recipOf x).hi, fneg (recipOf x).lo⟩

/-- `y1f` from `2^-26` to 3/2. -/
def y1Low (T R : List DF) (x : W) : DF := asif_df_add (timesTwoPi (innerOf T x) (innerOf T x).hi) (oddOf R x)

/-- `T(x-c)`. -/
def shiftOf (T : List DF) (c x : W) : DF := evalJ T (asif_df_2sum x (fneg c))

namespace Run

theorem two_consts : Is 0x3f22f983#32 454307032293629486660313676652342344809447424 ∧ Is 0x32dc9c88#32 18327682236894938861004122969700564992 ∧ Is 0x25a94fe1#32 209598137328062071957851471872 := by
  refine ⟨?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

noncomputable def timesR (h l : Int) (e : Nat) (w : Int) (k : Int → Int → Nat → Bool) : Bool :=
  mulD 454307032293629486660313676652342344809447424 18327682236894938861004122969700564992 148 h l e fun ph pl pe => fmaV (Nat.add pe 130) w 209598137328062071957851471872 pl fun pl _ => k ph pl pe

theorem timesR_sound {v : DF} {h l : Int} {e : Nat} {w : W} {x : Int} {k : Int → Int → Nat → Bool} (hv : IsD v h l) (hw : Is w x)
    (run : timesR h l e x k = true) : ∃ s t e, IsD (timesTwoPi v w) s t ∧ k s t e = true := by
  obtain ⟨c0, c1, c2⟩ := two_consts
  unfold timesR at run
  obtain ⟨_, _, _, p, run⟩ := mulD_sound (a := DF.mk 0x3f22f983#32 0x32dc9c88#32) ⟨c0, c1⟩ hv run
  obtain ⟨_, _, q, run⟩ := fmaV_sound hw c2 p.lo run
  exact ⟨_, _, _, ⟨p.hi, q⟩, run⟩

noncomputable def logSumR (lh ll : Int) (le : Nat) (jh jl : Int) (je : Nat) (rh rl : Int) (re : Nat) (k : Int → Bool) : Bool :=
  mulV lh le jh je fun w _ => mulD lh ll le jh jl je fun h l e => timesR h l e w fun h l e => addD h l e rh rl re fun h l _ => forceInt (h+l) k

theorem logSumR_sound {L J R : DF} {lh ll jh jl rh rl : Int} {le je re : Nat} {k : Int → Bool} (hL : IsD L lh ll) (hJ : IsD J jh jl)
    (hR : IsD R rh rl) (h : logSumR lh ll le jh jl je rh rl re k = true) : ∃ s t, IsD (logSum L J R) s t ∧ k (s+t) = true := by
  unfold logSumR at h
  obtain ⟨_, _, w, h⟩ := mulV_sound hL.hi.fin hL.hi.eq hJ.hi.fin hJ.hi.eq h
  obtain ⟨_, _, _, p, h⟩ := mulD_sound hL hJ h
  obtain ⟨_, _, _, t, h⟩ := timesR_sound p w h
  obtain ⟨_, _, _, r, h⟩ := addD_sound t hR h
  rw [forceInt_eq] at h
  exact ⟨_, _, r, h⟩

noncomputable def y0LowR (C D : List Coef) (x : W) (k : Int → Bool) : Bool :=
  logR x fun lh ll le => evenK C x fun jh jl je => evenK D x fun rh rl re => logSumR lh ll le jh jl je rh rl re k

theorem y0LowR_sound {T R : List DF} {C D : List Coef} (ok : coefsOk T.reverse C = true) (ok' : coefsOk R.reverse D = true) {x : W}
    {k : Int → Bool} (h : y0LowR C D x k = true) : ∃ s t, IsD (y0Low T R x) s t ∧ k (s+t) = true := by
  unfold y0LowR at h
  obtain ⟨_, _, _, l, h⟩ := logR_sound h
  obtain ⟨_, _, _, j, h⟩ := evenK_sound ok h
  obtain ⟨_, _, _, r, h⟩ := evenK_sound ok' h
  exact logSumR_sound l j r h

noncomputable def y0TinyR (c : Coef) (x : W) (k : Int → Bool) : Bool :=
  logR x fun lh ll le => logSumR lh ll le 713623846352979940529142984724747568191373312 0 149 c.h c.l c.e k

theorem one2_is : IsD one2 713623846352979940529142984724747568191373312 0 :=
  ⟨⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩, ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩⟩

theorem y0TinyR_sound {r : DF} {c : Coef} (hr : IsD r c.h c.l) {x : W} {k : Int → Bool} (h : y0TinyR c x k = true) :
    ∃ s t, IsD (y0Tiny r x) s t ∧ k (s+t) = true := by
  unfold y0TinyR at h
  obtain ⟨_, _, _, l, h⟩ := logR_sound h
  exact logSumR_sound l one2_is hr h

/-- `T(x^2)*x`, as a pair. -/
noncomputable def oddK (C : List Coef) (x : W) (k : Int → Int → Nat → Bool) : Bool :=
  evenK C x fun h l e => wordK x fun a f => mulW h l e a f k

theorem oddK_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {x : W} {k : Int → Int → Nat → Bool}
    (h : oddK C x k = true) : ∃ s t e, IsD (oddOf T x) s t ∧ k s t e = true := by
  obtain ⟨_, _, _, r, h⟩ := evenK_sound ok h
  obtain ⟨_, i, h⟩ := wordK_sound h
  exact mulW_sound r i.fin i.eq h

noncomputable def y1LowR (C D : List Coef) (x : W) (k : Int → Bool) : Bool :=
  logR x fun lh ll le => oddK C x fun jh jl je => mulD lh ll le jh jl je fun ph pl pe => wordK x fun a e =>
  divD 713623846352979940529142984724747568191373312 0 149 a 0 e fun qh ql qe => negK qh ql fun qh ql =>
  addD ph pl pe qh ql qe fun ih il ie => timesR ih il ie ih fun h l e => oddK D x fun rh rl re =>
  addD h l e rh rl re fun h l _ => forceInt (h+l) k

theorem y1LowR_sound {T R : List DF} {C D : List Coef} (ok : coefsOk T.reverse C = true) (ok' : coefsOk R.reverse D = true) {x : W}
    {k : Int → Bool} (h : y1LowR C D x k = true) : ∃ s t, IsD (y1Low T R x) s t ∧ k (s+t) = true := by
  have zero : Is 0x00000000#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  unfold y1LowR at h
  obtain ⟨_, _, _, l, h⟩ := logR_sound h
  obtain ⟨_, _, _, j, h⟩ := oddK_sound ok h
  obtain ⟨_, _, _, p, h⟩ := mulD_sound l j h
  obtain ⟨_, a, h⟩ := wordK_sound h
  obtain ⟨_, _, _, q, h⟩ := divD_sound (b := DF.mk x 0x00000000#32) one2_is ⟨a, zero⟩ h
  rw [negK_eq] at h
  obtain ⟨_, _, _, i, h⟩ := addD_sound p q.neg h
  obtain ⟨_, _, _, t, h⟩ := timesR_sound i i.hi h
  obtain ⟨_, _, _, r, h⟩ := oddK_sound ok' h
  obtain ⟨_, _, _, s, h⟩ := addD_sound t r h
  rw [forceInt_eq] at h
  exact ⟨_, _, s, h⟩

noncomputable def shiftR (C : List Coef) (c x : W) (k : Int → Bool) : Bool :=
  wordK x fun a e => wordK (fneg c) fun b f => twoP (Nat.add (maxE e f) 2) a b fun s t e =>
  polyR C s t e fun h l _ => forceInt (h+l) k

theorem shiftR_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {c x : W} {k : Int → Bool}
    (h : shiftR C c x k = true) : ∃ s t, IsD (shiftOf T c x) s t ∧ k (s+t) = true := by
  unfold shiftR at h
  obtain ⟨_, i, h⟩ := wordK_sound h
  obtain ⟨_, j, h⟩ := wordK_sound h
  obtain ⟨_, _, _, d, h⟩ := twoP_sound i j h
  obtain ⟨_, _, _, r, h⟩ := polyR_sound ok d h
  rw [forceInt_eq] at h
  exact ⟨_, _, r, h⟩

end AsIf.BesselJ.Run
