import AsIf.MathCore.DigammaRun
import AsIf.MathCore.InvsoftplusMain
import AsIf.MathCore.LgammaTwo
import AsIf.MathCore.LgammaMain

/-! The code of `as_if_lgammaf_cr` on one input, with the evaluator of `BesselJRun.lean`. -/

namespace AsIf.Lgamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.BesselJ.Run
open AsIf.Digamma (fmaK fmaK_sound logK logK_sound sincosE sincosE_sound zero_is one_is words_is limits)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r y a : DF} {x : W} {h l v : Int} {e : Nat} {k : Int → Int → Nat → Bool}

/-! ### `asif_lgamma_2_div_t` -/

abbrev C2 : List Coef := [
  ⟨14633585236127026611005839597545556279296, -583175911861782830836060109406208, 133⟩,
  ⟨-32058642724745830182006987570613762129920, -532165973573009093918704246194176, 134⟩,
  ⟨70975328255509904578880968528321048477696, -1118836977021956829952140489261056, 135⟩,
  ⟨-159248710418478850844969229089497579257856, -2931427776717328709087964822503424, 136⟩,
  ⟨363712336495640229326081788531564775211008, -13512228181343500670128956725264384, 138⟩,
  ⟨-851177627087350330678833257109937515921408, 504415845424873277658962390417408, 139⟩,
  ⟨2062737043773402310849703701186024868675584, 56462148086196765846883080066826240, 140⟩,
  ⟨-5270505310736822616202474077129340773990400, -21968370046674744103374567759675392, 141⟩,
  ⟨14686955152462536504776042411310813661888512, 518826057979553843185179323267022848, 143⟩,
  ⟨-48064209079760699226938228165750637453115392, 941455340966513298537055014178783232, 145⟩,
  ⟨230120161624575282530592437536500221128736768, 3089575404065901024708182777962430464, 147⟩,
  ⟨301708978653881642060556852057125262309982208, 4736873731818532678487082503789084672, 147⟩]
abbrev I17 : Int := 196070925782113655010126307913721970688
abbrev I16 : Int := -414706640720577902917006651300675321856
abbrev I15 : Int := 659591992144955368248252494932749582336
abbrev I14 : Int := -1408915149228510847799044936912947118080
abbrev I13 : Int := 3127709495641363134309330943157934751744
abbrev I12 : Int := -6748232866868413095911562619162971865088
abbrev Ic7 : Int := 4574511895240871224509962147765365321498624
abbrev Ic6 : Int := -1368392950989970790083739226920033521238016
abbrev Ic5 : Int := 600693458955529877776389832565851571617792
abbrev Ic4 : Int := -424776115239377294118999035269519228534784
abbrev Irt : Int := 655776439470562513382680362366909977838223360
abbrev Irtl : Int := 11156921254114106073987472556644368384

theorem coefs_two : coefsOk T2.reverse C2 = true := by decide +kernel

theorem horner_append (x c : DF) : ∀ (cs : List DF) (r : DF), horner x (cs ++ [c]) r = asif_df_add (asif_df_mul (horner x cs r) x) c
  | [], _ => rfl
  | d::cs, r => by rw [List.cons_append, horner, horner, horner_append x c cs]

theorem evalOn_eq (r u : DF) : ∀ T : List DF, evalOn r u T = horner u T.reverse r
  | [] => rfl
  | c::T => by rw [List.reverse_cons, horner_append, evalOn, evalOn_eq r u T]

theorem head_words : Is 0x349381e3#32 I17 ∧ Is 0xb51bfecc#32 I16 ∧ Is 0x35781c66#32 I15 ∧ Is 0xb6047e66#32 I14 ∧
    Is 0x3693106f#32 I13 ∧ Is 0xb71ea673#32 I12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

noncomputable def twoK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  fmaK 298 I17 h I16 fun p _ => fmaK 298 p h I15 fun p _ => fmaK 298 p h I14 fun p _ => fmaK 298 p h I13 fun p _ =>
  fmaK 298 p h I12 fun p u => polyD h l e C2 p 0 u k

theorem twoK_sound (hr : IsD r h l) (H : twoK h l e k = true) : ∃ s t e, IsD (asif_lgamma_2_div_t r) s t ∧ k s t e = true := by
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := head_words
  unfold twoK at H
  obtain ⟨_, _, p, H⟩ := fmaK_sound c0 hr.hi c1 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p hr.hi c2 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p hr.hi c3 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p hr.hi c4 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p hr.hi c5 H
  rw [two_eq, evalOn_eq]
  exact polyD_sound hr (coefsOk_sound coefs_two) ⟨p, zero_is⟩ H

/-- `t` times the polynomial. -/
noncomputable def lg2K (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool := twoK h l e fun ph pl pe => mulD h l e ph pl pe k

theorem lg2K_sound (hr : IsD r h l) (H : lg2K h l e k = true) :
    ∃ s t e, IsD (asif_df_mul r (asif_lgamma_2_div_t r)) s t ∧ k s t e = true := by
  obtain ⟨_, _, _, p, H⟩ := twoK_sound hr H
  exact mulD_sound hr p H

/-! ### `asif_lgamma_log1p_df` -/

noncomputable def slopeK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  fmaK 298 h 101946268322064548481017704916588144988520448 (-118937311270104645514632825197610088779481088) fun p _ =>
  fmaK 298 h p 142724771397360781361693993591040810086825984 fun p u => mulW p 0 u h e fun ph pl pe =>
  addW ph pl pe (-178405961588244985132285746181186892047843328) 147 fun ph pl pe => mulD ph pl pe h l e fun ph pl pe =>
  addD ph pl pe 237874622540209291029265650395220177558962176 (-7089216188794651360191871237612371968) 147 fun ph pl pe =>
  mulD ph pl pe h l e fun ph pl pe => addW ph pl pe (-356811923176489970264571492362373784095686656) 148 fun ph pl pe =>
  mulD ph pl pe h l e fun ph pl pe => addW ph pl pe 713623846352979940529142984724747568191373312 149 fun ph pl pe =>
  mulD ph pl pe h l e k

noncomputable def log1pK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  cond (decide ((h.natAbs : Int) < 2^143)) (slopeK h l e k) (addW h l e (2^149) 149 fun h l e => logK h l e k)

theorem log1pK_sound (hr : IsD r h l) (H : log1pK h l e k = true) : ∃ s t e, IsD (asif_lgamma_log1p_df r) s t ∧ k s t e = true := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := AsIf.Digamma.ln_consts
  have m := AsIf.Digamma.mag_is hr.hi
  have q : finite 0x3c800000#32 ∧ val 0x3c800000#32 = 2^143 := by unfold finite; decide +kernel
  have t : flt (fabsf r.hi) 0x3c800000#32 = decide ((h.natAbs : Int) < 2^143) := by rw [flt_eq m.fin q.1, q.2, m.eq]; rfl
  rw [AsIf.Invsoftplus.log1p_eq]
  unfold AsIf.Invsoftplus.logPart
  rw [t]
  unfold log1pK at H
  revert H; cases decide ((h.natAbs : Int) < 2^143) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, _, i, H⟩ := addW_sound hr one_is H
    exact logK_sound i H
  · rw [Bool.cond_true] at H ⊢
    unfold slopeK at H
    obtain ⟨_, _, p, H⟩ := fmaK_sound hr.hi c0 c1 H
    obtain ⟨_, _, p, H⟩ := fmaK_sound hr.hi p c2 H
    obtain ⟨_, _, _, i, H⟩ := mulW_sound (a := DF.mk _ _) ⟨p, zero_is⟩ hr.hi.fin hr.hi.eq H
    obtain ⟨_, _, _, i, H⟩ := addW_sound i c3 H
    obtain ⟨_, _, _, i, H⟩ := mulD_sound i hr H
    obtain ⟨_, _, _, i, H⟩ := addD_sound (b := DF.mk 0x3eaaaaab#32 0xb22aaaab#32) i ⟨c4, c5⟩ H
    obtain ⟨_, _, _, i, H⟩ := mulD_sound i hr H
    obtain ⟨_, _, _, i, H⟩ := addW_sound i c6 H
    obtain ⟨_, _, _, i, H⟩ := mulD_sound i hr H
    obtain ⟨_, _, _, i, H⟩ := addW_sound i c7 H
    exact mulD_sound i hr H

/-! ### The parts -/

/-- `small y a`. `a` is the word `b`. -/
noncomputable def smallK (h l : Int) (e : Nat) (ah al : Int) (ae : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  lg2K h l e fun ph pl pe => logK ah al ae fun qh ql qe => negK qh ql fun qh ql => addD ph pl pe qh ql qe fun ph pl pe =>
  log1pK h l e fun qh ql qe => negK qh ql fun qh ql => addD ph pl pe qh ql qe k

theorem smallK_sound {ah al : Int} {ae : Nat} (hr : IsD y h l) (ha : IsD a ah al) (H : smallK h l e ah al ae k = true) :
    ∃ s t e, IsD (small y a) s t ∧ k s t e = true := by
  unfold smallK at H
  obtain ⟨_, _, _, p, H⟩ := lg2K_sound hr H
  obtain ⟨_, _, _, q, H⟩ := logK_sound ha H
  rw [negK_eq] at H
  obtain ⟨_, _, _, s, H⟩ := addD_sound p q.neg H
  obtain ⟨_, _, _, q, H⟩ := log1pK_sound hr H
  rw [negK_eq] at H
  exact addD_sound s q.neg H

noncomputable def middleK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  lg2K h l e fun ph pl pe => log1pK h l e fun qh ql qe => negK qh ql fun qh ql => addD ph pl pe qh ql qe k

theorem middleK_sound (hr : IsD r h l) (H : middleK h l e k = true) : ∃ s t e, IsD (middle r) s t ∧ k s t e = true := by
  unfold middleK at H
  obtain ⟨_, _, _, p, H⟩ := lg2K_sound hr H
  obtain ⟨_, _, _, q, H⟩ := log1pK_sound hr H
  rw [negK_eq] at H
  exact addD_sound p q.neg H

theorem down_words : ∀ j : Nat, j < 10 → Is (fneg (ofInt (1#32 + BitVec.ofNat 32 j))) (-((j:Int)+1)*2^149) := by
  have h : ∀ j : Nat, j < 10 → finite (fneg (ofInt (1#32 + BitVec.ofNat 32 j))) ∧
      val (fneg (ofInt (1#32 + BitVec.ofNat 32 j))) = -((j:Int)+1)*2^149 := by unfold finite; decide +kernel
  exact fun j hj => ⟨(h j hj).1, (h j hj).2, by omega⟩

theorem one_minus : Is (fneg 0x3f800000#32) (-1*2^149) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
theorem two_minus : Is (fneg 0x40000000#32) (-2*2^149) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

theorem next_words : ∀ j : Nat, j < 9 → fneg (ofInt (BitVec.ofInt 32 (j:Int) + 2#32)) = fneg (ofInt (1#32 + BitVec.ofNat 32 (j+1))) ∧
    stepsTo 1#32 (BitVec.ofInt 32 (j:Int)) = j := by decide +kernel

noncomputable def fallK (h l : Int) (e : Nat) : Nat → (Int → Int → Nat → Bool) → Bool
  | 0, k => k (2^149) 0 149
  | n+1, k => fallK h l e n fun ph pl pe => forceInt (-((n:Int)+1)*2^149) fun w => addW h l e w 152 fun dh dl de => mulD ph pl pe dh dl de k

theorem fallK_sound (hr : IsD y h l) : ∀ {n : Nat} {k : Int → Int → Nat → Bool}, n ≤ 10 → fallK h l e n k = true →
    ∃ s t e, IsD (fall y n) s t ∧ k s t e = true
  | 0, _, _, H => ⟨_, _, _, ⟨one_is, zero_is⟩, H⟩
  | n+1, k, le, H => by
    unfold fallK at H
    obtain ⟨_, _, _, p, H⟩ := fallK_sound hr (by omega) H
    rw [forceInt_eq] at H
    obtain ⟨_, _, _, d, H⟩ := addW_sound hr (down_words n (by omega)) H
    exact mulD_sound p d H

/-- `upper` with the number of factors. -/
noncomputable def upperK (h l : Int) (e : Nat) (n : Nat) (k : Int → Int → Nat → Bool) : Bool := and (Nat.blt n 9)
  (forceInt (-((n:Int)+2)*2^149) fun w => addW h l e w 152 fun th tl te => lg2K th tl te fun ph pl pe =>
    fallK h l e n fun qh ql qe => logK qh ql qe fun qh ql qe => addD ph pl pe qh ql qe k)

theorem upperK_sound {n : Nat} (hr : IsD y h l) (H : upperK h l e n k = true) :
    ∃ s t e, IsD (upper y (BitVec.ofInt 32 (n:Int))) s t ∧ k s t e = true := by
  unfold upperK at H
  rw [Bool.and_eq_true, Nat.blt_eq, forceInt_eq] at H
  obtain ⟨n9, H⟩ := H
  have d := down_words (n+1) (by omega)
  rw [show -(((n+1 : Nat) : Int)+1)*2^149 = -((n:Int)+2)*2^149 by push_cast; omega] at d
  obtain ⟨_, _, _, t, H⟩ := addW_sound hr d H
  obtain ⟨_, _, _, p, H⟩ := lg2K_sound t H
  obtain ⟨_, _, _, q, H⟩ := fallK_sound hr (by omega) H
  obtain ⟨_, _, _, q, H⟩ := logK_sound q H
  unfold upper
  rw [(next_words n n9).1, (next_words n n9).2]
  exact addD_sound p q H

theorem large_words : Is 0x3f6b3f8e#32 Irt ∧ Is 0x32864beb#32 Irtl ∧ Is 0x3bd20d21#32 Ic7 ∧ Is 0xbafb5587#32 Ic6 ∧
    Is 0x3a5ca8f1#32 Ic5 ∧ Is 0xba1c09c1#32 Ic4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

noncomputable def largeK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  logK h l e fun lh ll le => addW lh ll le (-713623846352979940529142984724747568191373312) 149 fun ph pl pe =>
  mulD h l e ph pl pe fun ph pl pe => mulV (-2^148) 148 lh le fun qh qe => mulV (-2^148) 148 ll (Nat.sub le 24) fun ql _ =>
  addD ph pl pe qh ql qe fun ph pl pe => addD ph pl pe Irt Irtl 148 k

theorem largeK_sound (hr : IsD y h l) (H : largeK h l e k = true) : ∃ s t e, IsD (large y) s t ∧ k s t e = true := by
  obtain ⟨-, -, -, -, -, -, -, -, one, -⟩ := AsIf.Digamma.ln_consts
  obtain ⟨-, -, -, -, -, half⟩ := words_is
  obtain ⟨r1, r2, -⟩ := large_words
  unfold largeK at H
  obtain ⟨_, _, _, i, H⟩ := logK_sound hr H
  obtain ⟨_, _, _, p, H⟩ := addW_sound i one H
  obtain ⟨_, _, _, p, H⟩ := mulD_sound hr p H
  obtain ⟨_, _, q1, H⟩ := mulV_sound half.fin half.eq i.hi.fin i.hi.eq H
  obtain ⟨_, _, q2, H⟩ := mulV_sound half.fin half.eq i.lo.fin i.lo.eq H
  obtain ⟨_, _, _, p, H⟩ := addD_sound (b := DF.mk _ _) p ⟨q1, q2⟩ H
  exact addD_sound (b := DF.mk _ _) p ⟨r1, r2⟩ H

noncomputable def restK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  divD (2^149) 0 149 h l e fun vh vl ve => mulD vh vl ve vh vl ve fun wh wl we =>
  fmaK 298 Ic7 wh Ic6 fun p _ => fmaK 298 p wh Ic5 fun p _ => fmaK 298 p wh Ic4 fun p u =>
  mulD p 0 u wh wl we fun sh sl se => pairK ⟨0x3a500d01#32, 0xad3fcbfd#32⟩ fun ch cl ce => addD sh sl se ch cl ce fun sh sl se =>
  mulD sh sl se wh wl we fun sh sl se => pairK ⟨0xbb360b61#32, 0x2e93e93f#32⟩ fun ch cl ce => addD sh sl se ch cl ce fun sh sl se =>
  mulD sh sl se wh wl we fun sh sl se => pairK ⟨0x3daaaaab#32, 0xb12aaaab#32⟩ fun ch cl ce => addD sh sl se ch cl ce fun sh sl se =>
  mulD sh sl se vh vl ve k

theorem restK_sound (hr : IsD y h l) (H : restK h l e k = true) : ∃ s t e, IsD (rest y) s t ∧ k s t e = true := by
  obtain ⟨-, -, c7, c6, c5, c4⟩ := large_words
  unfold restK at H
  obtain ⟨_, _, _, v, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0x00000000#32⟩) ⟨one_is, zero_is⟩ hr H
  obtain ⟨_, _, _, w, H⟩ := mulD_sound v v H
  obtain ⟨_, _, p, H⟩ := fmaK_sound c7 w.hi c6 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p w.hi c5 H
  obtain ⟨_, _, p, H⟩ := fmaK_sound p w.hi c4 H
  obtain ⟨_, _, _, s, H⟩ := mulD_sound (a := DF.mk _ _) ⟨p, zero_is⟩ w H
  obtain ⟨_, _, _, c, H⟩ := pairK_sound H
  obtain ⟨_, _, _, s, H⟩ := addD_sound s c H
  obtain ⟨_, _, _, s, H⟩ := mulD_sound s w H
  obtain ⟨_, _, _, c, H⟩ := pairK_sound H
  obtain ⟨_, _, _, s, H⟩ := addD_sound s c H
  obtain ⟨_, _, _, s, H⟩ := mulD_sound s w H
  obtain ⟨_, _, _, c, H⟩ := pairK_sound H
  obtain ⟨_, _, _, s, H⟩ := addD_sound s c H
  exact mulD_sound s v H

/-! ### `asif_lgamma_pos_df` -/

noncomputable def posK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  cond (decide (10*2^149 ≤ h)) (cond (decide (h < 2^24*2^149))
    (largeK h l e fun ph pl pe => restK h l e fun qh ql qe => addD ph pl pe qh ql qe k) (largeK h l e k)) <|
  cond (decide (h < 2^148)) (smallK h l e h l e k) <|
  cond (decide (h ≤ 3*2^148)) (addW h l e (-1*2^149) 149 fun h l e => middleK h l e k) <|
  cond (decide (h ≤ 5*2^148)) (addW h l e (-2*2^149) 150 fun h l e => lg2K h l e k) <|
  addV h (-3*2^148) 152 fun v _ => forceNat (v.toNat/2^149) fun n => and (decide (0 ≤ v)) (upperK h l e n k)

theorem pos_words : (finite 0x41200000#32 ∧ val 0x41200000#32 = 10*2^149) ∧ (finite 0x4b800000#32 ∧ val 0x4b800000#32 = 2^24*2^149) ∧
    (finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148) ∧ (finite 0x3fc00000#32 ∧ val 0x3fc00000#32 = 3*2^148) ∧
    (finite 0x40200000#32 ∧ val 0x40200000#32 = 5*2^148) := by unfold finite; decide +kernel

theorem posK_sound (hr : IsD y h l) (H : posK h l e k = true) : ∃ s t e, IsD (asif_lgamma_pos_df y) s t ∧ k s t e = true := by
  obtain ⟨w10, w24, w05, w15, w25⟩ := pos_words
  have fl {c : W} {n : Int} (g : finite c ∧ val c = n) : flt y.hi c = decide (h < n) := by rw [flt_eq hr.hi.fin g.1, g.2, hr.hi.eq]
  have le {c : W} {n : Int} (g : finite c ∧ val c = n) : fle y.hi c = decide (h ≤ n) := by
    rw [Bool.eq_iff_iff, fle_iff hr.hi.fin g.1, g.2, hr.hi.eq, decide_eq_true_eq]
  have ge : fle 0x41200000#32 y.hi = decide (10*2^149 ≤ h) := by
    rw [Bool.eq_iff_iff, fle_iff w10.1 hr.hi.fin, w10.2, hr.hi.eq, decide_eq_true_eq]
  rw [pos_eq, ge, fl w24, fl w05, le w15, le w25]
  unfold posK at H
  revert H; cases decide (10*2^149 ≤ h) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    revert H; cases decide (h < 2^148) <;> intro H
    · rw [Bool.cond_false] at H ⊢
      revert H; cases decide (h ≤ 3*2^148) <;> intro H
      · rw [Bool.cond_false] at H ⊢
        revert H; cases decide (h ≤ 5*2^148) <;> intro H
        · rw [Bool.cond_false] at H ⊢
          have t : Is (fneg 0x3fc00000#32) (-3*2^148) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
          obtain ⟨v, _, i, H⟩ := addV_sound hr.hi t H
          have i : Is (fsub y.hi 0x3fc00000#32) v := i
          rw [forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at H
          obtain ⟨v0, H⟩ := H
          have n9 : v.toNat/2^149 < 9 := by
            have := H; unfold upperK at this; rw [Bool.and_eq_true, Nat.blt_eq] at this; exact this.1
          obtain ⟨-, -, f⟩ := floor_word i.fin (by rw [i.eq]; omega)
          rw [f, i.eq, show v/2^149 = ((v.toNat/2^149 : Nat) : Int) by omega]
          exact upperK_sound hr H
        · rw [Bool.cond_true] at H ⊢
          obtain ⟨_, _, _, t, H⟩ := addW_sound hr two_minus H
          exact lg2K_sound t H
      · rw [Bool.cond_true] at H ⊢
        obtain ⟨_, _, _, t, H⟩ := addW_sound hr one_minus H
        exact middleK_sound t H
    · rw [Bool.cond_true] at H ⊢
      exact smallK_sound hr hr H
  · rw [Bool.cond_true] at H ⊢
    revert H; cases decide (h < 2^24*2^149) <;> intro H
    · rw [Bool.cond_false] at H ⊢
      exact largeK_sound hr H
    · rw [Bool.cond_true] at H ⊢
      obtain ⟨_, _, _, p, H⟩ := largeK_sound hr H
      obtain ⟨_, _, _, q, H⟩ := restK_sound hr H
      exact addD_sound p q H

/-! ### The whole code outside the table -/

/-- The argument of the sine. -/
def frac (x : W) : W := fabsf (fsub x (floorf (fadd x 0x3f000000#32)))

/-- The code below `-1/2`. -/
def left (x : W) : DF :=
  asif_df_add (asif_df_add ⟨0x3f928682#32, 0x330e7a1c#32⟩ (minus (asif_lgamma_log_df_pos (asif_lgamma_sinpi_half_df (frac x)))))
    (minus (asif_lgamma_pos_df (asif_df_2sum 0x3f800000#32 (fneg x))))

noncomputable def sineK (v : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  pairK ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ fun ph pl pe => cond (decide (v ≤ 2^147))
    (mulW ph pl pe v e fun h l e => sincosE h l e fun sh sl se _ _ _ => k sh sl se)
    (addV (2^148) (-v) 148 fun v e => mulW ph pl pe v e fun h l e => sincosE h l e fun _ _ _ ch cl ce => k ch cl ce)

theorem sineK_sound (hr : Is x v) (H : sineK v e k = true) : ∃ s t e, IsD (asif_lgamma_sinpi_half_df x) s t ∧ k s t e = true := by
  unfold sineK at H
  obtain ⟨_, _, _, hp, H⟩ := pairK_sound H
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have cl : fle x 0x3e800000#32 = decide (v ≤ 2^147) := by
    rw [Bool.eq_iff_iff, fle_iff hr.fin q.1, q.2, hr.eq, decide_eq_true_eq]
  unfold asif_lgamma_sinpi_half_df
  dsimp only
  rw [cl]
  revert H; cases decide (v ≤ 2^147) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, b, H⟩ := addV_sound words_is.2.2.2.2.1 hr.neg H
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp b.fin b.eq H
    obtain ⟨_, _, _, _, _, _, -, c, H⟩ := sincosE_sound a H
    exact ⟨_, _, _, c, H⟩
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp hr.fin hr.eq H
    obtain ⟨_, _, _, _, _, _, s, -, H⟩ := sincosE_sound a H
    exact ⟨_, _, _, s, H⟩

/-- The code for `x > 0`. -/
noncomputable def upK (x : W) (k : Int → Bool) : Bool := wordK x fun v e => posK v 0 e fun h l _ => addV h l 200 fun p _ => k p

theorem upK_sound {k : Int → Bool} (H : upK x k = true) :
    ∃ p, Is (fadd (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩).hi (asif_lgamma_pos_df ⟨x, 0x00000000#32⟩).lo) p ∧ k p = true := by
  unfold upK at H
  obtain ⟨_, i, H⟩ := wordK_sound H
  obtain ⟨_, _, _, s, H⟩ := posK_sound (y := ⟨x, 0x00000000#32⟩) ⟨i, zero_is⟩ H
  obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
  exact ⟨_, p, H⟩

/-- The code for `-1/2 < x < 0`. -/
noncomputable def nearK (x : W) (k : Int → Bool) : Bool := wordK x fun v e => forceInt (-v) fun w =>
  smallK v 0 e w 0 e fun h l _ => addV h l 200 fun p _ => k p

theorem nearK_sound {k : Int → Bool} (H : nearK x k = true) :
    ∃ p, Is (fadd (small ⟨x, 0x00000000#32⟩ ⟨fneg x, 0x00000000#32⟩).hi (small ⟨x, 0x00000000#32⟩ ⟨fneg x, 0x00000000#32⟩).lo) p ∧
      k p = true := by
  unfold nearK at H
  obtain ⟨_, i, H⟩ := wordK_sound H
  rw [forceInt_eq] at H
  obtain ⟨_, _, _, s, H⟩ := smallK_sound (y := ⟨x, 0x00000000#32⟩) (a := ⟨fneg x, 0x00000000#32⟩) ⟨i, zero_is⟩ ⟨i.neg, zero_is⟩ H
  obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
  exact ⟨_, p, H⟩

/-- The code for `-2^23 < x ≤ -1/2`. -/
noncomputable def leftK (x : W) (k : Int → Bool) : Bool :=
  wordK x fun v e => addV v (2^148) e fun s _ => and (Nat.blt s.natAbs (Nat.pow 2 172)) (forceInt (s/2^149*2^149) fun n =>
  forceInt (-n) fun n => addV v n e fun r e' => forceInt (Int.ofNat r.natAbs) fun m => sineK m e' fun sh sl se =>
  logK sh sl se fun qh ql qe => negK qh ql fun qh ql => pairK ⟨0x3f928682#32, 0x330e7a1c#32⟩ fun ph pl pe =>
  addD ph pl pe qh ql qe fun ah al ae => forceInt (-v) fun w => twoP (Nat.add e 2) (2^149) w fun h l u =>
  posK h l u fun qh ql qe => negK qh ql fun qh ql => addD ah al ae qh ql qe fun h l _ => addV h l 200 fun p _ => k p)

theorem leftK_sound {k : Int → Bool} (H : leftK x k = true) : ∃ p, Is (fadd (left x).hi (left x).lo) p ∧ k p = true := by
  unfold leftK at H
  obtain ⟨_, i, H⟩ := wordK_sound H
  obtain ⟨s, _, f, H⟩ := addV_sound i words_is.2.2.2.2.1 H
  simp only [Bool.and_eq_true, Nat.blt_eq, forceInt_eq] at H
  obtain ⟨sm, H⟩ := H
  have sm : s.natAbs < 2^172 := sm
  obtain ⟨g1, g2, -⟩ := floor_word f.fin (by rw [f.eq]; exact sm)
  rw [f.eq] at g2
  have g : Is (floorf (fadd x 0x3f000000#32)) (s/2^149*2^149) := ⟨g1, g2, by omega⟩
  obtain ⟨r, _, hr, H⟩ := addV_sound i g.neg H
  have hr : Is (fsub x (floorf (fadd x 0x3f000000#32))) r := hr
  have m : Is (frac x) _ := AsIf.Digamma.mag_is hr
  obtain ⟨_, _, _, q, H⟩ := sineK_sound m H
  obtain ⟨_, _, _, q, H⟩ := logK_sound q H
  rw [negK_eq] at H
  obtain ⟨_, _, _, p, H⟩ := pairK_sound H
  obtain ⟨_, _, _, a, H⟩ := addD_sound p q.neg H
  obtain ⟨_, _, _, y, H⟩ := twoP_sound one_is i.neg H
  obtain ⟨_, _, _, b, H⟩ := posK_sound y H
  rw [negK_eq] at H
  obtain ⟨_, _, _, t, H⟩ := addD_sound a b.neg H
  obtain ⟨_, _, p, H⟩ := addV_sound t.hi t.lo H
  exact ⟨_, p, H⟩

end AsIf.Lgamma
