import AsIf.MathCore.TrigammaRun
import AsIf.MathCore.TgammaCode
import AsIf.MathCore.TgammaMain
import AsIf.MathCore.TgammaSine

/-!
Single inputs. The kernel runs the code up to its last rounding, with the integers of `AsIf/MathCore/BesselJRun.lean`, and
compares the result with the reference polynomial: no midpoint between two words lies between them.
-/

namespace AsIf.Tgamma
open MathCore EFT EFT.Lane Sweep Alg BesselJ.Run
open AsIf.Trigamma (fmaK fmaK_sound mag_is)

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

/-! ### The polynomials -/

/-- A coefficient of `words` and an upper bound of the exponent of the partial sum. -/
abbrev Step := Int × Nat

noncomputable def wordsK (t : Int) : List Step → Int → (Int → Bool) → Bool
  | [], p, k => k p
  | c::l, p, k => fmaK c.2 p t c.1 fun p _ => wordsK t l p k

def stepsOk : List W → List Step → Bool
  | [], [] => true
  | w::ws, c::cs => decide (val w = c.1 ∧ (val w).natAbs ≤ 2^274) && stepsOk ws cs
  | _, _ => false

theorem wordsK_sound {t : W} {x : Int} (ht : Is t x) : ∀ {ws : List W} {cs : List Step}, stepsOk ws cs = true →
    ∀ {w : W} {p : Int} {k : Int → Bool}, Is w p → wordsK x cs p k = true → ∃ q, Is (words t ws w) q ∧ k q = true
  | [], [], _, _, _, _, hw, h => ⟨_, hw, h⟩
  | w::ws, c::cs, ok, _, _, _, hp, h => by
    unfold stepsOk at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    unfold wordsK at h
    obtain ⟨_, _, q, h⟩ := fmaK_sound hp ht (ok.1.1 ▸ is_val ok.1.2) h
    exact wordsK_sound ht ok.2 q h
  | [], _::_, ok, _, _, _, _, _ => absurd ok Bool.false_ne_true
  | _::_, [], ok, _, _, _, _, _ => absurd ok Bool.false_ne_true

theorem zero_word : Is 0#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide⟩

theorem horner_pairs (t : DF) : ∀ (l : List DF) (r : DF), horner t l r = pairs t l r
  | [], _ => rfl
  | _::l, _ => horner_pairs t l _

/-- `words` on the first word of the argument and then `pairs`. -/
noncomputable def mixK (C : List Step) (D : List Coef) (w : Int) (th tl : Int) (te : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  wordsK th C w fun p => forceNat (length p.natAbs) fun e => polyD th tl te D p 0 e k

theorem mixK_sound {t : DF} {th tl : Int} {te : Nat} {k : Int → Int → Nat → Bool} (ht : IsD t th tl) {high : List W} {C : List Step} (hC : stepsOk high C = true)
    {low : List DF} {D : List Coef} (hD : coefsOk low D = true) {w : W} {p : Int} (hw : Is w p) (h : mixK C D p th tl te k = true) :
    ∃ s l e, IsD (pairs t low ⟨words t.hi high w, 0#32⟩) s l ∧ k s l e = true := by
  unfold mixK at h
  obtain ⟨_, q, h⟩ := wordsK_sound ht.hi hC hw h
  rw [forceNat_eq] at h
  rw [← horner_pairs]
  exact polyD_sound ht (coefsOk_sound hD) (r := ⟨_, 0#32⟩) ⟨q, zero_word⟩ h

def highC : List Step := [(-361120960760741469993687340242549342208, 278), (761819230770003688305668039286517137408, 279),
  (-1801016152019796403355063722976301023232, 280), (5179007499243961395641999307021477740544, 281)]
def lowC : List Coef := [⟨-9141706478633993082231658522682324942848, -76024160921649521267370268557312, 132⟩,
  ⟨43766202527589008309851779510761259270144, 2058151912851875489924303405711360, 135⟩, ⟨2813771544906415752526212941476547002368, -3643284736447815478184553480192, 131⟩,
  ⟨538410736601283176849398766509649408557056, 17896298747029689224783312831119360, 138⟩, ⟨1147079231224523603634243215485417977544704, 23624043048696661668996202260070400, 139⟩,
  ⟨7416266765894448138046170132179888640098304, 138767601757157330293855671784833024, 142⟩, ⟨20238929143604800304271452796779228381052928, 192524652787109254579240181562343424, 143⟩,
  ⟨78265433547718295445617388310304871801683968, 1542891296735009081169452320985972736, 145⟩, ⟨181168565251740556606567119392534666758062080, 10397418538192164253915934804768980992, 147⟩,
  ⟨467108625078378652125037561071229180808527872, -14995999829254698588190836717422379008, 148⟩, ⟨667048845833664846509907774221824376466046976, -1191944763363024227823893031984037888, 148⟩,
  ⟨948648965620241225424020302618247083233116160, 35304517964668669624891314102656303104, 149⟩]
def sinHighC : List Step := [(-17877781630018538192348329531783774208, 273), (1966555986907942802527692657476434395136, 280)]
def sinLowC : List Coef := [⟨-141592034951594525683114592736175523364864, 1945050925497674755903900893577216, 136⟩,
  ⟨5946865696428031854223228550261210467008512, -310153200336949745581960607291146240, 142⟩, ⟨-118937311270104645514632825197610088779481088, 3544608094397325680095935618806185984, 146⟩]
def cosHighC : List Step := [(-196655606803758121713437435326543953920, 277), (17699004368949315710389324092021940420608, 283)]
def cosLowC : List Coef := [⟨-991144255045755396851457406214221321994240, 23999950969265903101750970725433344, 139⟩,
  ⟨29734327817526161378658206299402522194870272, -886152023599331420023983904701546496, 144⟩]

theorem coefs_all : (stepsOk highT highC && coefsOk lowT lowC && stepsOk sinHigh sinHighC && coefsOk sinLow sinLowC && stepsOk cosHigh cosHighC &&
    coefsOk cosLow cosLowC) = true := by decide +kernel

theorem words_all : Is 0x345ae57d#32 145481637181458296139383208103458635776 ∧ Is 0x2f309231#32 114601170135528250681975717035507712 ∧
    Is 0x310f76c7#32 1489815083016103173186135731952680960 ∧ Is 0x40490fdb#32 2241915495515993670335938605166943104936181760 ∧
    Is 0xb3bbbd2e#32 (-62386978077221029657910921413051547648) ∧ Is 0x3f800000#32 (2^149) ∧ Is 0x40000000#32 (2^150) ∧
    Is 0x3f000000#32 (2^148) ∧ Is (fneg 0x3f000000#32) (-2^148) ∧ Is 0x1f800000#32 (2^85) ∧ Is 0x5f800000#32 (2^213) ∧ Is 0#32 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

/-- `asif_tgamma_25_df`. -/
noncomputable def polyK (th tl : Int) (te : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  mixK highC lowC 145481637181458296139383208103458635776 th tl te k

theorem polyK_sound {t : DF} {th tl : Int} {te : Nat} {k : Int → Int → Nat → Bool} (ht : IsD t th tl) (h : polyK th tl te k = true) :
    ∃ s l e, IsD (asif_tgamma_25_df t) s l ∧ k s l e = true := by
  have c := coefs_all
  simp only [Bool.and_eq_true] at c
  rw [poly_eq]
  exact mixK_sound ht c.1.1.1.1.1 c.1.1.1.1.2 words_all.1 h

/-! ### The steps of `asif_tgamma_pos_df` -/

theorem int_words : ∀ n < 64, finite (ofInt (BitVec.ofNat 32 n)) ∧ val (ofInt (BitVec.ofNat 32 n)) = (n:Int)*2^149 := by unfold finite; decide +kernel

theorem int_is {n : Nat} (h : n < 64) : Is (ofInt (BitVec.ofNat 32 n)) ((n:Int)*2^149) := by
  obtain ⟨a, b⟩ := int_words n h
  exact ⟨a, b, by omega⟩

noncomputable def placeK (yh yl : Int) (ye n : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceInt (-((n:Int)*2^149)) fun q => addW yh yl ye q 154 fun h l e => addW h l e (-2^148) 148 k

theorem placeK_sound {y : DF} {yh yl : Int} {ye n : Nat} {k : Int → Int → Nat → Bool} (hy : IsD y yh yl) (hn : n < 64) (h : placeK yh yl ye n k = true) :
    ∃ s l e, IsD (place y n) s l ∧ k s l e = true := by
  unfold placeK at h
  rw [forceInt_eq] at h
  obtain ⟨_, _, _, a, h⟩ := addW_sound hy (int_is hn).neg h
  exact addW_sound a words_all.2.2.2.2.2.2.2.2.1 h

/-- The loop above 3; `m` counts the scalings. -/
noncomputable def loopK (yh yl : Int) (ye : Nat) : Nat → Int → Int → Nat → (Int → Int → Nat → Nat → Bool) → Bool
  | 0, h, l, e, k => k h l e 0
  | n+1, h, l, e, k => loopK yh yl ye n h l e fun h l e m => forceInt (-(((1+n : Nat):Int)*2^149)) fun q => addW yh yl ye q 154 fun fh fl fe =>
      mulD h l e fh fl fe fun h l e => cond (decide (2^213 < h))
        (mulV h e (2^85) 85 fun h e => mulV l (e-24) (2^85) 85 fun l _ => forceNat (Nat.succ m) fun m => k h l e m) (k h l e m)

theorem loopK_sound {y : DF} {yh yl : Int} {ye : Nat} (hy : IsD y yh yl) : ∀ {n : Nat}, n < 63 → ∀ {g : DF} {h l : Int} {e : Nat} {k : Int → Int → Nat → Nat → Bool},
    IsD g h l → loopK yh yl ye n h l e k = true →
    ∃ s t e m, IsD (loop (posStep y) n (g, 0#32)).1 s t ∧ (loop (posStep y) n (g, 0#32)).2 = BitVec.ofNat 32 (64*m) ∧ k s t e m = true
  | 0, _, _, _, _, _, _, hg, h => ⟨_, _, _, 0, hg, rfl, h⟩
  | n+1, hn, r, _, _, _, _, hg, h => by
    unfold loopK at h
    obtain ⟨_, _, _, m, p, c, h⟩ := loopK_sound hy (Nat.lt_of_succ_lt hn) hg h
    rw [forceInt_eq] at h
    obtain ⟨_, _, _, f, h⟩ := addW_sound hy (int_is (n := 1+n) (by omega)).neg h
    obtain ⟨u, _, _, g, h⟩ := mulD_sound p f h
    have big := words_all.2.2.2.2.2.2.2.2.2.2.1
    have dn := words_all.2.2.2.2.2.2.2.2.2.1
    have t : flt 0x5f800000#32 (asif_df_mul (loop (posStep y) n (r, 0#32)).1 (asif_df_add_f y (fneg (ofInt (BitVec.ofNat 32 (1+n)))))).hi = decide (2^213 < u) := by
      rw [flt_eq big.fin g.hi.fin, big.eq, g.hi.eq]
    rw [MathCore.loop]
    generalize MathCore.loop (posStep y) n (r, 0#32) = L at p c g t ⊢
    unfold posStep
    dsimp only
    rw [show 1#32 + BitVec.ofNat 32 n = BitVec.ofNat 32 (1+n) from (BitVec.ofNat_add _ _).symm]
    revert h t
    cases decide (2^213 < u) <;> intro h t
    · rw [t]; exact ⟨_, _, _, m, g, c, h⟩
    · rw [t, Bool.cond_true]
      rw [Bool.cond_true] at h
      obtain ⟨_, _, a, h⟩ := mulV_sound g.hi.fin g.hi.eq dn.fin dn.eq h
      obtain ⟨_, _, b, h⟩ := mulV_sound g.lo.fin g.lo.eq dn.fin dn.eq h
      rw [forceNat_eq] at h
      refine ⟨_, _, _, _, ⟨a, b⟩, ?_, h⟩
      dsimp only
      rw [c, show 64*m.succ = 64*m + 64 from rfl, BitVec.ofNat_add]

/-- `(int)floorf(w)`, proved in `real/AsIfReal/TgammaPoint.lean`. -/
def Floors : Prop := ∀ (w : W) (h : Int), Is w h → 0 ≤ h → h.toNat/2^149 < 44 → toInt (floorf w) = BitVec.ofNat 32 (h.toNat/2^149)

/-- `asif_tgamma_pos_df`. -/
noncomputable def posK (yh yl : Int) (ye : Nat) (k : Int → Int → Nat → Nat → Bool) : Bool :=
  forceNat (yh.toNat/2^149) fun n => decide (0 ≤ yh) && Nat.blt n 44 && placeK yh yl ye n fun th tl te => polyK th tl te fun gh gl ge =>
    cond (Nat.ble n 1)
      (addW yh yl ye 0 0 fun ah al ae => mulD (2^149) 0 149 ah al ae fun dh dl de =>
        cond (Nat.beq n 0) (addW yh yl ye (2^149) 149 fun bh bl be => mulD dh dl de bh bl be fun dh dl de => divD gh gl ge dh dl de fun h l e => k h l e 0)
          (divD gh gl ge dh dl de fun h l e => k h l e 0))
      (loopK yh yl ye (n-2) gh gl ge k)

theorem posK_sound (F : Floors) {y : DF} {yh yl : Int} {ye : Nat} {k : Int → Int → Nat → Nat → Bool} (hy : IsD y yh yl)
    (h : posK yh yl ye k = true) :
    ∃ s t e m, IsD (asif_tgamma_pos_df y).1 s t ∧ (asif_tgamma_pos_df y).2 = BitVec.ofNat 32 (64*m) ∧ k s t e m = true := by
  unfold posK at h
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨p0, hn⟩, h⟩ := h
  have hf := F _ _ hy.hi p0 hn
  generalize yh.toNat/2^149 = n at *
  obtain ⟨_, _, _, t, h⟩ := placeK_sound hy (by omega) h
  obtain ⟨_, _, _, g, h⟩ := polyK_sound t h
  have zero := words_all.2.2.2.2.2.2.2.2.2.2.2
  have one := words_all.2.2.2.2.2.1
  have i0 := int_is (n := 0) (by decide)
  have i1 := int_is (n := 1) (by decide)
  rw [show ((0:Nat):Int)*2^149 = 0 by decide] at i0
  rw [show ((1:Nat):Int)*2^149 = 2^149 by decide] at i1
  match n with
  | 0 =>
    rw [show Nat.ble 0 1 = true from rfl, show Nat.beq 0 0 = true from rfl] at h; simp only [Bool.cond_true] at h
    obtain ⟨_, _, _, a, h⟩ := addW_sound hy i0 h
    obtain ⟨_, _, _, d, h⟩ := mulD_sound (a := ⟨0x3f800000#32, 0#32⟩) ⟨one, zero⟩ a h
    obtain ⟨_, _, _, b, h⟩ := addW_sound hy i1 h
    obtain ⟨_, _, _, d, h⟩ := mulD_sound d b h
    obtain ⟨_, _, _, r, h⟩ := divD_sound g d h
    rw [pos_code0 hf]
    exact ⟨_, _, _, 0, r, rfl, h⟩
  | 1 =>
    rw [show Nat.ble 1 1 = true from rfl, show Nat.beq 1 0 = false from rfl] at h; simp only [Bool.cond_true, Bool.cond_false] at h
    obtain ⟨_, _, _, a, h⟩ := addW_sound hy i0 h
    obtain ⟨_, _, _, d, h⟩ := mulD_sound (a := ⟨0x3f800000#32, 0#32⟩) ⟨one, zero⟩ a h
    obtain ⟨_, _, _, r, h⟩ := divD_sound g d h
    rw [pos_code1 hf]
    exact ⟨_, _, _, 0, r, rfl, h⟩
  | n+2 =>
    rw [show Nat.ble (n+2) 1 = false from rfl, Bool.cond_false] at h
    rw [pos_code (by omega) hn hf]
    exact loopK_sound hy (by omega) g h

/-! ### The other branches -/

/-- `asif_tgamma_sinpi_half_df`. -/
noncomputable def sineK (v : Int) (ve : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  forceInt (Int.ofNat v.natAbs) fun a => cond (decide (a ≤ 2^147))
    (mulW 2241915495515993670335938605166943104936181760 (-62386978077221029657910921413051547648) 150 v ve fun zh zl ze => mulD zh zl ze zh zl ze fun qh ql qe =>
      mixK sinHighC sinLowC 114601170135528250681975717035507712 qh ql qe fun h l e => mulD h l e qh ql qe fun h l e => addW h l e (2^149) 149 fun h l e =>
      mulD zh zl ze h l e k)
    (addV (2^148) (-a) 148 fun u ue => mulW 2241915495515993670335938605166943104936181760 (-62386978077221029657910921413051547648) 150 u ue fun zh zl ze =>
      mulD zh zl ze zh zl ze fun qh ql qe => mixK cosHighC cosLowC 1489815083016103173186135731952680960 qh ql qe fun h l e =>
      mulD h l e qh ql qe fun h l e => addW h l e (-2^148) 148 fun h l e => mulD h l e qh ql qe fun h l e => addW h l e (2^149) 149 fun h l e =>
      cond (decide (v < 0)) (negK h l fun h l => k h l e) (k h l e))

theorem sineK_sound {r : W} {v : Int} {ve : Nat} {k : Int → Int → Nat → Bool} (hr : Is r v) (h : sineK v ve k = true) :
    ∃ s l e, IsD (asif_tgamma_sinpi_half_df r) s l ∧ k s l e = true := by
  obtain ⟨-, s0, c0, p1, p2, one, -, half, nhalf, -, -, zero⟩ := words_all
  have c := coefs_all
  simp only [Bool.and_eq_true] at c
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have m := mag_is hr
  have cl : fle (fabsf r) 0x3e800000#32 = decide (Int.ofNat v.natAbs ≤ 2^147) := by
    rw [Bool.eq_iff_iff, fle_iff m.fin q.1, q.2, m.eq, decide_eq_true_eq]
  have cs : flt r 0#32 = decide (v < 0) := by rw [flt_eq hr.fin zero.fin, zero.eq, hr.eq]
  unfold sineK at h
  rw [forceInt_eq] at h
  revert h cl
  cases decide (Int.ofNat v.natAbs ≤ 2^147) <;> intro h cl
  · rw [Bool.cond_false] at h
    obtain ⟨_, _, u, h⟩ := addV_sound half m.neg h
    obtain ⟨_, _, _, z, h⟩ := mulW_sound (a := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) ⟨p1, p2⟩ u.fin u.eq h
    obtain ⟨_, _, _, z2, h⟩ := mulD_sound z z h
    obtain ⟨_, _, _, a, h⟩ := mixK_sound z2 c.1.2 c.2 c0 h
    obtain ⟨_, _, _, a, h⟩ := mulD_sound a z2 h
    obtain ⟨_, _, _, a, h⟩ := addW_sound a nhalf h
    obtain ⟨_, _, _, a, h⟩ := mulD_sound a z2 h
    obtain ⟨_, _, _, a, h⟩ := addW_sound a one h
    rw [cos_code r cl _ _ _ rfl rfl rfl, cs]
    revert h
    cases decide (v < 0) <;> intro h
    · exact ⟨_, _, _, a, h⟩
    · rw [Bool.cond_true, negK_eq] at h
      exact ⟨_, _, _, a.neg, h⟩
  · rw [Bool.cond_true] at h
    obtain ⟨_, _, _, z, h⟩ := mulW_sound (a := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) ⟨p1, p2⟩ hr.fin hr.eq h
    obtain ⟨_, _, _, z2, h⟩ := mulD_sound z z h
    obtain ⟨_, _, _, a, h⟩ := mixK_sound z2 c.1.1.1.2 c.1.1.2 s0 h
    obtain ⟨_, _, _, a, h⟩ := mulD_sound a z2 h
    obtain ⟨_, _, _, a, h⟩ := addW_sound a one h
    rw [sin_code r cl _ _ rfl rfl]
    exact mulD_sound z a h

/-- The quotient of `minus x`, `x = -k + m*2^-149`. -/
noncomputable def minusK (v : Int) (ve kk : Nat) (m : Int) (k : Int → Int → Nat → Nat → Bool) : Bool :=
  forceNat (length m.natAbs) fun me => sineK m me fun sh sl se => forceInt (cond (kk % 2 == 1) (-sh) sh) fun sh => forceInt (cond (kk % 2 == 1) (-sl) sl) fun sl =>
    forceInt (-v) fun w => twoP (Nat.add ve 2) (2^149) w fun yh yl ye => posK yh yl ye fun gh gl ge c => mulD sh sl se gh gl ge fun h l e =>
    divD 2241915495515993670335938605166943104936181760 (-62386978077221029657910921413051547648) 150 h l e fun h l e => k h l e c

theorem minusK_sound (F : Floors) {x : W} {v m : Int} {ve kk : Nat} {k : Int → Int → Nat → Nat → Bool} (hx : Is x v) (hr : Is (fsub x (floorf (fadd x 0x3f000000#32))) m)
    (odd : ((toInt (floorf (fadd x 0x3f000000#32)) &&& 1#32) != 0) = (kk % 2 == 1))
    (h : minusK v ve kk m k = true) :
    ∃ r s t e c, IsD r s t ∧ minus x = asif_mc_scale_df_pow2 r (-BitVec.ofNat 32 (64*c)) ∧ k s t e c = true := by
  obtain ⟨-, -, -, p1, p2, one, -⟩ := words_all
  unfold minusK at h
  rw [forceNat_eq] at h
  obtain ⟨_, _, _, s, h⟩ := sineK_sound hr h
  rw [forceInt_eq, forceInt_eq, forceInt_eq] at h
  obtain ⟨_, _, _, y, h⟩ := twoP_sound one hx.neg h
  obtain ⟨_, _, _, c, g, sc, h⟩ := posK_sound F y h
  have s' : IsD (cond (kk % 2 == 1) ⟨fneg (asif_tgamma_sinpi_half_df (fsub x (floorf (fadd x 0x3f000000#32)))).hi,
      fneg (asif_tgamma_sinpi_half_df (fsub x (floorf (fadd x 0x3f000000#32)))).lo⟩ (asif_tgamma_sinpi_half_df (fsub x (floorf (fadd x 0x3f000000#32))))) _ _ :=
    (by cases (kk % 2 == 1) <;> first | exact s | exact s.neg : IsD _ (cond (kk % 2 == 1) _ _) (cond (kk % 2 == 1) _ _))
  obtain ⟨_, _, _, p, h⟩ := mulD_sound s' g h
  obtain ⟨_, _, _, q, h⟩ := divD_sound (a := ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) ⟨p1, p2⟩ p h
  refine ⟨_, _, _, _, c, q, ?_, h⟩
  unfold minus
  dsimp only
  rw [odd, sc]

noncomputable def nearPlusK (v : Int) (ve : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  twoP 149 (-2^148) v fun th tl te => polyK th tl te fun gh gl ge => twoP 150 (2^149) v fun ah al ae => mulW ah al ae v ve fun dh dl de =>
    divD gh gl ge dh dl de k

theorem nearPlusK_sound {x : W} {v : Int} {ve : Nat} {k : Int → Int → Nat → Bool} (hx : Is x v) (h : nearPlusK v ve k = true) :
    ∃ r s t e, IsD r s t ∧ nearPlus x = fadd r.hi r.lo ∧ k s t e = true := by
  obtain ⟨-, -, -, -, -, one, -, -, nhalf, -⟩ := words_all
  unfold nearPlusK at h
  obtain ⟨_, _, _, t, h⟩ := twoP_sound nhalf hx h
  obtain ⟨_, _, _, g, h⟩ := polyK_sound t h
  obtain ⟨_, _, _, a, h⟩ := twoP_sound one hx h
  obtain ⟨_, _, _, d, h⟩ := mulW_sound a hx.fin hx.eq h
  obtain ⟨_, _, _, q, h⟩ := divD_sound g d h
  exact ⟨_, _, _, _, q, rfl, h⟩

noncomputable def nearMinusK (v : Int) (ve : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  twoP 149 (2^148) v fun th tl te => polyK th tl te fun gh gl ge => twoP 150 (2^149) v fun ah al ae => twoP 151 (2^150) v fun bh bl be =>
    mulD ah al ae bh bl be fun dh dl de => mulW dh dl de v ve fun dh dl de => divD gh gl ge dh dl de k

theorem nearMinusK_sound {x : W} {v : Int} {ve : Nat} {k : Int → Int → Nat → Bool} (hx : Is x v) (h : nearMinusK v ve k = true) :
    ∃ r s t e, IsD r s t ∧ nearMinus x = fadd r.hi r.lo ∧ k s t e = true := by
  obtain ⟨-, -, -, -, -, one, two, half, -⟩ := words_all
  unfold nearMinusK at h
  obtain ⟨_, _, _, t, h⟩ := twoP_sound half hx h
  obtain ⟨_, _, _, g, h⟩ := polyK_sound t h
  obtain ⟨_, _, _, a, h⟩ := twoP_sound one hx h
  obtain ⟨_, _, _, b, h⟩ := twoP_sound two hx h
  obtain ⟨_, _, _, d, h⟩ := mulD_sound a b h
  obtain ⟨_, _, _, d, h⟩ := mulW_sound d hx.fin hx.eq h
  obtain ⟨_, _, _, q, h⟩ := divD_sound g d h
  exact ⟨_, _, _, _, q, rfl, h⟩

/-! ### The reference value -/

/-- An input, for the reference value: `-k + M/2^g` and `-k - M/2^g` near a pole, `k + 2 + M/2^g` above 2, `M/2^g` from 1 to 2. -/
structure Spot where
  kind : Nat
  neg : Bool
  k : Nat
  g : Nat
  M : Nat

/-- The input in units of `2^-g`. -/
def Spot.num (s : Spot) : Int :=
  cond (Nat.beq s.kind 0) (cond s.neg (-((s.k*2^s.g + s.M : Nat) : Int)) (-((s.k*2^s.g : Nat) : Int) + s.M)) (cond (Nat.beq s.kind 1) ((s.k+2)*2^s.g + s.M : Nat) s.M)

/-- The argument of the reference polynomial in units of `2^-g`. -/
def Spot.arg (s : Spot) : Int :=
  cond (Nat.beq s.kind 0) (cond s.neg (2^(s.g-1) - (s.M:Int)) ((s.M:Int) - 2^(s.g-1))) (cond (Nat.beq s.kind 1) ((s.M:Int) - 2^(s.g-1)) ((s.M:Int) - 3*2^(s.g-1)))

/-- A polynomial at `t/2^g`, times `2^(g*(l.length-1))`. -/
def homo (t : Int) (g : Nat) : List Int → Int
  | [] => 0
  | c::l => c*2^(g*l.length) + t*homo t g l

/-- The factors `M (M + 2^g)` or `M (2^g - M) (2^(g+1) - M)`, and `j*2^g -+ M` for `j = 1, ..., k`. -/
def poleProd (neg : Bool) (g M : Nat) : Nat → Nat
  | 0 => M * cond neg ((2^g - M)*(2^(g+1) - M)) (2^g + M)
  | k+1 => poleProd neg g M k * cond neg ((k+1)*2^g + M) ((k+1)*2^g - M)

def upProd (g M : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => upProd g M k * ((k+2)*2^g + M)

/-- Numerator and denominator of the reference value. -/
def Spot.top (s : Spot) : Nat :=
  let r := (homo s.arg s.g GammaPoly.refR).toNat
  cond (Nat.beq s.kind 0) (r*2^(s.g*(s.k + cond s.neg 3 2))) (cond (Nat.beq s.kind 1) (r*upProd s.g s.M s.k) (r*2^s.g))
def Spot.bottom (s : Spot) : Nat :=
  2^(100 + 24*s.g)*cond (Nat.beq s.kind 0) (poleProd s.neg s.g s.M s.k) (cond (Nat.beq s.kind 1) (2^(s.g*s.k)) s.M)

/-- The input lies where the reference value is proved. -/
def Spot.fits (s : Spot) : Bool :=
  Nat.ble 1 s.g && Nat.ble s.g 149 && cond (Nat.beq s.kind 0) (Nat.blt 0 s.M && Nat.blt s.M (2^s.g))
    (cond (Nat.beq s.kind 1) (Nat.ble s.M (2^s.g)) (Nat.beq s.kind 2 && Nat.ble (2^s.g) s.M && Nat.ble s.M (2*2^s.g)))

/-- The sign of the gamma function. -/
def Spot.minus (s : Spot) : Bool := Nat.beq s.kind 0 && (s.neg ^^ (s.k % 2 == 1))

/-- `S/2^(149+e)` and `X/Z*(1 -+ 2^-59)` lie strictly between two midpoints of the grid of the result, and in one binade. -/
noncomputable def cellF (S : Nat) (e : Int) (X Z : Nat) : Bool :=
  forceNat (Nat.log2 S) fun H => forceNat (Nat.max (H-24) (e-1).toNat) fun t => forceNat ((S/2^t + 1)/2*2) fun c =>
  forceNat (X*2^(149+e).toNat) fun Y => forceNat (Z*2^(-(149+e)).toNat*2^59) fun D =>
    Nat.ble 24 H && Nat.blt (c*2^t) (S + 2^t) && Nat.blt S ((c+1)*2^t) && Nat.ble (2^H) S && Nat.blt S (2^(H+1)) && Nat.blt 0 D &&
    Nat.blt (c*2^t*D) (Y*(2^59-1) + 2^t*D) && Nat.blt (Y*(2^59+1)) ((c+1)*2^t*D) && Nat.ble (2^H*D) (Y*(2^59-1)) && Nat.blt (Y*(2^59+1)) (2^(H+1)*D)

/-- The value `v` in units of `2^(-149-e)` against the reference. -/
noncomputable def pairOk (s : Spot) (v e : Int) : Bool :=
  (decide (v < 0) == s.minus) && forceNat v.natAbs fun S => Nat.blt 0 S && forceNat s.top fun X => forceNat s.bottom fun Z => cellF S e X Z

/-- The same for a pair that is normalized and scaled by `2^-e`. -/
noncomputable def scaledOk (s : Spot) (h l : Int) (e : Int) : Bool :=
  addV h l 250 (fun p _ => decide (p = h ∧ h ≠ 0)) && forceNat (h + l).natAbs (fun S => Nat.ble (2^80) S && Nat.ble S (2^230)) && pairOk s (h + l) e

/-- The word of an integer with at most 24 bits after its first one. -/
def wordOf (v : Int) : W :=
  let n := v.natAbs
  let s := Nat.log2 n - 23
  BitVec.ofNat 32 (s*2^23 + n/2^s + cond (decide (v < 0)) (2^31) 0)

def Spot.word (s : Spot) : W := wordOf (s.num*2^(149-s.g))

/-- `branchSmall`, each word evaluated once. -/
noncomputable def smallF {α : Type} (x : W) (k : W → α) : α :=
  mulF x 0x5f800000#32 fun xs => divF 0x3f800000#32 xs fun q => negF q fun nq => fmaF nq xs 0x3f800000#32 fun r =>
  dfMulWordF ⟨0x3f13c468#32, 0x32127677#32⟩ x fun eg => dfNegF eg fun eg => twoSumF r eg.hi fun a => dfAddF a ⟨eg.lo, 0#32⟩ fun a =>
  mulF 0x3f7d32c6#32 x fun c => twoProdF c x fun c => dfAddF a c fun num =>
  forceWord (q &&& 0x7fffffff#32) fun mag => forceWord ((((((mag >>> 23) &&& 255#32) - 127#32) - 24#32) + 127#32) <<< 23) fun up =>
  mulF up 0x3f000000#32 fun half => forceWord (cond ((mag &&& 0x7fffff#32) == 0#32) half up) fun dn => forceWord (fabsf xs) fun xa =>
  mulF up xa fun u => negF u fun u => dfAddWordF num u fun dup => mulF dn xa fun d => dfAddWordF num d fun ddn =>
  forceWord (mag + (64#32 <<< 23)) fun res => forceWord ((q &&& 0x80000000#32) |||
    cond (flt 0#32 dup.hi || (feq dup.hi 0#32 && flt 0#32 dup.lo)) (res + 1#32)
      (cond (flt ddn.hi 0#32 || (feq ddn.hi 0#32 && flt ddn.lo 0#32)) (res - 1#32) res)) k

theorem smallF_eq {α : Type} (x : W) (k : W → α) : smallF x k = k (branchSmall x) := by
  simp only [smallF, mulF_eq, divF_eq, negF_eq, fmaF_eq, dfMulWordF_eq, dfNegF_eq, twoSumF_eq, dfAddF_eq, twoProdF_eq, dfAddWordF_eq, forceWord_eq]
  rfl

/-- The result of the code, by plain evaluation. -/
noncomputable def direct (s : Spot) (x : W) : Bool := forceWord (as_if_tgammaf_cr x) fun y => wordK y fun w _ => pairOk s w 0

/-- **One input.** The branches first compare their pair before its last rounding. For a pair on a midpoint `direct` decides. -/
noncomputable def pointOk (s : Spot) : Bool :=
  s.fits && forceWord s.word fun x => wordK x fun v ve => decide (v = s.num*2^(149-s.g) ∧ v ≠ 0) &&
    cond (hardInputs.contains x) (direct s x)
      (cond (Nat.blt (x.toNat % 2^31) 0x32800000) (Nat.ble 0x25000000 (x.toNat % 2^31) && smallF x fun y => wordK y fun w _ => pairOk s w 0)
      (cond (Nat.blt x.toNat (2^31))
        (Nat.ble 0x32800000 x.toNat && Nat.blt x.toNat 0x420c2910 && cond (Nat.blt x.toNat 0x3f000000) (nearPlusK v ve fun h l _ => pairOk s (h+l) 0)
          (posK v 0 ve fun h l _ m => Nat.blt m 4 && scaledOk s h l (-(64*m : Nat))))
        (Nat.ble 0xb2800000 x.toNat && Nat.blt x.toNat 0xc2280000 && cond (Nat.blt x.toNat 0xbf000000) (nearMinusK v ve fun h l _ => pairOk s (h+l) 0)
          (forceInt (v + (s.k:Int)*2^149) fun m => Nat.ble s.k 42 && decide (-2^148 ≤ m ∧ m < 2^148 ∧ m ≠ 0 ∧ v ≤ -2^148) &&
            minusK v ve s.k m fun h l _ m => Nat.blt m 4 && scaledOk s h l (64*m : Nat)))) || direct s x)

end AsIf.Tgamma
