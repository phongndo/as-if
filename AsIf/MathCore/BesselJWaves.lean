import AsIf.MathCore.BesselJStep

/-!
The amplitude and the sine and cosine on one input, for the branch `x ≥ 8`.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r : DF} {x y : Int}

/-! ### The amplitude -/

/-- `1/x`. -/
noncomputable def invR (x : W) (k : Int → Int → Nat → Bool) : Bool := cond (BitVec.ult x 0x7e000000#32)
  (wordK x fun a e => divD (2^149) 0 149 a 0 e k)
  (forceInt (val x) fun a => and (Nat.blt (Nat.mod x.toNat 2147483648) 2139095040)
    (mulV a 277 (2^85) 85 fun a e => divD (2^149) 0 149 a 0 e fun h l e => mulW h l e (2^85) 85 k))

theorem invR_sound {x : W} {k : Int → Int → Nat → Bool} (h : invR x k = true) : ∃ s t e, IsD (invOf x) s t ∧ k s t e = true := by
  have one : IsD ⟨0x3f800000#32, 0x00000000#32⟩ (2^149) 0 := by
    refine ⟨⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩, ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩⟩
  have small : Is 0x1f800000#32 (2^85) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  unfold invR at h
  unfold invOf
  cases c : BitVec.ult x 0x7e000000#32 with
  | true =>
    rw [c, Bool.cond_true] at h
    obtain ⟨_, hx, h⟩ := wordK_sound h
    exact divD_sound one ⟨hx, one.lo⟩ h
  | false =>
    rw [c, Bool.cond_false, forceInt_eq, Bool.and_eq_true] at h
    obtain ⟨_, _, h1, h⟩ := mulV_sound (show finite x by
      have a := h.1
      rw [Nat.blt_eq] at a
      unfold finite; rw [F_sign, F_inf]; exact a) rfl small.fin small.eq h.2
    have i1 : IsD ⟨fmul x 0x1f800000#32, 0x00000000#32⟩ _ 0 := ⟨h1, one.lo⟩
    obtain ⟨_, _, _, h2, h⟩ := divD_sound one i1 h
    exact mulW_sound h2 small.fin small.eq h

/-- `P` and `Q`. -/
noncomputable def ampR (CP CQ : List Coef) (c x : W) (ih il : Int) (ie : Nat) (k : Int → Int → Nat → Int → Int → Nat → Bool) : Bool :=
  cond (BitVec.ult x 0x5c000000#32)
  (mulD ih il ie ih il ie fun h l e => mulW h l e (2^155) 155 fun uh ul ue => polyR CP uh ul ue fun ph pl pe => polyR CQ uh ul ue fun qh ql qe =>
    mulD qh ql qe ih il ie fun qh ql qe => k ph pl pe qh ql qe)
  (wordK c fun c ce => mulW ih il ie c ce fun qh ql qe => k (2^149) 0 149 qh ql qe)

theorem ampR_sound {P Q : List DF} {CP CQ : List Coef} (hP : coefsOk P.reverse CP = true) (hQ : coefsOk Q.reverse CQ = true) {c x : W}
    {ih il : Int} {ie : Nat} (hi : IsD (invOf x) ih il) {k : Int → Int → Nat → Int → Int → Nat → Bool}
    (h : ampR CP CQ c x ih il ie k = true) : ∃ ph pl pe qh ql qe, IsD (ampOf (evalJ P) (evalJ Q) c x).1 ph pl ∧
      IsD (ampOf (evalJ P) (evalJ Q) c x).2 qh ql ∧ k ph pl pe qh ql qe = true := by
  have one : IsD ⟨0x3f800000#32, 0x00000000#32⟩ (2^149) 0 := by
    refine ⟨⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩, ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩⟩
  have big : Is 0x42800000#32 (2^155) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  unfold ampR at h
  unfold ampOf
  cases e : BitVec.ult x 0x5c000000#32 with
  | true =>
    rw [e, Bool.cond_true] at h
    obtain ⟨_, _, _, h1, h⟩ := mulD_sound hi hi h
    obtain ⟨_, _, _, h2, h⟩ := mulW_sound h1 big.fin big.eq h
    obtain ⟨_, _, _, h3, h⟩ := polyR_sound hP h2 h
    obtain ⟨_, _, _, h4, h⟩ := polyR_sound hQ h2 h
    obtain ⟨_, _, _, h5, h⟩ := mulD_sound h4 hi h
    exact ⟨_, _, _, _, _, _, h3, h5, h⟩
  | false =>
    rw [e, Bool.cond_false] at h
    obtain ⟨_, hc, h⟩ := wordK_sound h
    obtain ⟨_, _, _, h1, h⟩ := mulW_sound hi hc.fin hc.eq h
    exact ⟨_, _, _, _, _, _, one, h1, h⟩

/-! ### The sine and the cosine -/

open AsIf.Sincos in
noncomputable def sinD (dh dl : Int) (de : Nat) (qh ql : Int) (qe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  wordK 0xb9500d01#32 fun c e => mulV qh qe c e fun p pe => pairK ⟨0x3c088889#32, 0xafeeeeef#32⟩ fun h l e => addW h l e p pe fun h l e =>
  mulD h l e qh ql qe fun ph pl pe => pairK ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩ fun h l e => addD h l e ph pl pe fun sh sl se =>
  mulD dh dl de qh ql qe fun h l e => mulD h l e sh sl se fun h l e => addD dh dl de h l e k

open AsIf.Sincos in
theorem sinD_sound {d q : DF} {dh dl qh ql : Int} {de qe : Nat} (hd : IsD d dh dl) (hq : IsD q qh ql) {k : Int → Int → Nat → Bool}
    (h : sinD dh dl de qh ql qe k = true) : ∃ s t e, IsD (sinPart d q) s t ∧ k s t e = true := by
  unfold sinD at h
  obtain ⟨_, c1, h⟩ := wordK_sound h
  obtain ⟨_, _, h1, h⟩ := mulV_sound hq.hi.fin hq.hi.eq c1.fin c1.eq h
  obtain ⟨_, _, _, c2, h⟩ := pairK_sound h
  obtain ⟨_, _, _, h2, h⟩ := addW_sound c2 h1 h
  obtain ⟨_, _, _, h3, h⟩ := mulD_sound h2 hq h
  obtain ⟨_, _, _, c3, h⟩ := pairK_sound h
  obtain ⟨_, _, _, h4, h⟩ := addD_sound c3 h3 h
  obtain ⟨_, _, _, h5, h⟩ := mulD_sound hd hq h
  obtain ⟨_, _, _, h6, h⟩ := mulD_sound h5 h4 h
  exact addD_sound hd h6 h

noncomputable def cosD (qh ql : Int) (qe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  wordK 0xbab60b61#32 fun c e => mulV qh qe c e fun p pe => pairK ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩ fun h l e => addW h l e p pe fun h l e =>
  mulD h l e qh ql qe fun ph pl pe => pairK ⟨0xbf000000#32, 0#32⟩ fun h l e => addD h l e ph pl pe fun ch cl ce =>
  mulD qh ql qe ch cl ce fun ph pl pe => addD (2^149) 0 149 ph pl pe k

open AsIf.Sincos in
theorem cosD_sound {q : DF} {qh ql : Int} {qe : Nat} (hq : IsD q qh ql) {k : Int → Int → Nat → Bool}
    (h : cosD qh ql qe k = true) : ∃ s t e, IsD (cosPart q) s t ∧ k s t e = true := by
  have one : IsD ⟨0x3f800000#32, 0x00000000#32⟩ (2^149) 0 := by
    refine ⟨⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩, ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩⟩
  unfold cosD at h
  obtain ⟨_, c1, h⟩ := wordK_sound h
  obtain ⟨_, _, h1, h⟩ := mulV_sound hq.hi.fin hq.hi.eq c1.fin c1.eq h
  obtain ⟨_, _, _, c2, h⟩ := pairK_sound h
  obtain ⟨_, _, _, h2, h⟩ := addW_sound c2 h1 h
  obtain ⟨_, _, _, h3, h⟩ := mulD_sound h2 hq h
  obtain ⟨_, _, _, c3, h⟩ := pairK_sound h
  obtain ⟨_, _, _, h4, h⟩ := addD_sound c3 h3 h
  obtain ⟨_, _, _, h5, h⟩ := mulD_sound hq h4 h
  exact addD_sound one h5 h

/-- `a*x + b*y`. -/
noncomputable def combD (ah al : Int) (ae : Nat) (bh bl : Int) (be : Nat) (yh yl : Int) (ye : Nat) (xh xl : Int) (xe : Nat)
    (k : Int → Int → Nat → Bool) : Bool :=
  mulD ah al ae xh xl xe fun ph pl pe => mulD bh bl be yh yl ye fun qh ql qe => addD ph pl pe qh ql qe k

theorem combD_sound {a b y x : DF} {ah al bh bl yh yl xh xl : Int} {ae be ye xe : Nat} (ha : IsD a ah al) (hb : IsD b bh bl) (hy : IsD y yh yl)
    (hx : IsD x xh xl) {k : Int → Int → Nat → Bool} (h : combD ah al ae bh bl be yh yl ye xh xl xe k = true) :
    ∃ s t e, IsD (asif_df_add (asif_df_mul a x) (asif_df_mul b y)) s t ∧ k s t e = true := by
  unfold combD at h
  obtain ⟨_, _, _, h1, h⟩ := mulD_sound ha hx h
  obtain ⟨_, _, _, h2, h⟩ := mulD_sound hb hy h
  exact addD_sound h1 h2 h

open AsIf.Sincos in
/-- `asif_mc_sincos_reduced`. -/
noncomputable def sincosR (h l : Int) (e : Nat) (k : Int → Int → Nat → Int → Int → Nat → Bool) : Bool :=
  forceInt (h*2^11) fun x => forceInt (cellOf x) fun n =>
  and (and (decide (x.natAbs ≤ 51*2^154)) (decide ((x - n*Sincos.turn).natAbs < Sincos.turn.toNat - halfCell)))
  (pairK ⟨stepHi n, stepLo n⟩ fun jh jl je => addD h l e jh jl je fun dh dl de => mulD dh dl de dh dl de fun qh ql qe =>
  sinD dh dl de qh ql qe fun yh yl ye => cosD qh ql qe fun xh xl xe =>
  pairK ⟨sinHi n, sinLo n⟩ fun sh sl se => pairK ⟨cosHi n, cosLo n⟩ fun ch cl ce =>
  combD sh sl se ch cl ce yh yl ye xh xl xe fun Sh Sl Se => negK sh sl fun nh nl =>
  combD ch cl ce nh nl se yh yl ye xh xl xe fun Ch Cl Ce => k Sh Sl Se Ch Cl Ce)

open AsIf.Sincos in
theorem sincosR_sound {h l : Int} {e : Nat} (hr : IsD r h l) {k : Int → Int → Nat → Int → Int → Nat → Bool} (ok : sincosR h l e k = true) :
    ∃ sh sl se ch cl ce, IsD (asif_mc_sincos_reduced r).1 sh sl ∧ IsD (asif_mc_sincos_reduced r).2 ch cl ∧ k sh sl se ch cl ce = true := by
  unfold sincosR at ok
  simp only [forceInt_eq, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨small, cell⟩, ok⟩ := ok
  rw [← hr.hi.eq] at small cell ok
  obtain ⟨m, ix⟩ := nearest_spec hr.hi.fin (in_iff.mpr (by omega))
  have u := cell_unique cell (in_iff.mp ix.cell)
  rw [← u] at ok
  clear cell small u
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  obtain ⟨_, _, _, hj, ok⟩ := pairK_sound ok
  rw [hr.hi.eq] at ok
  obtain ⟨_, _, _, hd, ok⟩ := addD_sound hr hj ok
  obtain ⟨_, _, _, hq, ok⟩ := mulD_sound hd hd ok
  obtain ⟨_, _, _, hs, ok⟩ := sinD_sound hd hq ok
  obtain ⟨_, _, _, hc, ok⟩ := cosD_sound hq ok
  obtain ⟨_, _, _, h1, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, h2, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, hS, ok⟩ := combD_sound h1 h2 hs hc ok
  rw [negK_eq] at ok
  obtain ⟨_, _, _, hC, ok⟩ := combD_sound h2 h1.neg hs hc ok
  exact ⟨_, _, _, _, _, _, hS, hC, ok⟩

end AsIf.BesselJ.Run
