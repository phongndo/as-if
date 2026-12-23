import AsIf.MathCore.BesselJWaves
import AsIf.MathCore.SinpiReduce
import AsIf.MathCore.InvsoftplusLog
import AsIf.MathCore.RsqrtTools
import AsIf.MathCore.Compare
import AsIf.MathCore.DigammaParts
import AsIf.MathCore.DigammaMain

/-!
The code of `as_if_digammaf_cr` on one input, with the evaluator of `BesselJRun.lean`.
-/

namespace AsIf.Digamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.BesselJ.Run
open AsIf.BesselI (evalT)
open AsIf.Invsoftplus (lnAt lnRest lnTable lnBody sigOf expOf ln_eq)


set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r : DF} {a w x : W} {v h l : Int} {e : Nat} {k : Int → Int → Nat → Bool}

/-! ### Polynomials -/

/-- Horner's scheme as in `evalT`, from the coefficient before the last one down. -/
def scheme (x : DF) : List DF → DF → DF
  | [], r => r
  | c::cs, r => scheme x cs (asif_df_add c (asif_df_mul r x))

theorem scheme_append (x c : DF) : ∀ (cs : List DF) (r : DF), scheme x (cs ++ [c]) r = asif_df_add c (asif_df_mul (scheme x cs r) x)
  | [], _ => rfl
  | d::cs, r => by rw [List.cons_append, scheme, scheme, scheme_append x c cs]

def evalD (x : DF) : List DF → DF
  | [] => DF.mk 0#32 0#32
  | c::cs => scheme x cs c

theorem evalT_rev (u : DF) : ∀ T : List DF, evalT T u = evalD u T.reverse
  | [] => rfl
  | [c] => rfl
  | c::d::l => by
    have ih := evalT_rev u (d::l)
    change asif_df_add c (asif_df_mul (evalT (d::l) u) u) = _
    rw [ih, show (c::d::l).reverse = (d::l).reverse ++ [c] from List.reverse_cons]
    cases e : (d::l).reverse with
    | nil => simp at e
    | cons a m => rw [List.cons_append, evalD, evalD, scheme_append]

noncomputable def schemeK (xh xl : Int) (xe : Nat) : List Coef → Int → Int → Nat → (Int → Int → Nat → Bool) → Bool
  | [], h, l, e, k => k h l e
  | c::cs, h, l, e, k => mulD h l e xh xl xe fun h l e => addD c.h c.l c.e h l e fun h l e => schemeK xh xl xe cs h l e k

theorem schemeK_sound {v : DF} {xh xl : Int} {xe : Nat} (hv : IsD v xh xl) : ∀ {ws : List DF} {cs : List Coef},
    Coefs ws cs → ∀ {r : DF} {h l : Int} {e : Nat} {k : Int → Int → Nat → Bool}, IsD r h l →
    schemeK xh xl xe cs h l e k = true → ∃ s t e, IsD (scheme v ws r) s t ∧ k s t e = true
  | _, _, .nil, _, _, _, _, _, hr, run => ⟨_, _, _, hr, run⟩
  | _, _, .cons hc rest, _, _, _, _, _, hr, run => by
    unfold schemeK at run
    obtain ⟨_, _, _, h1, run⟩ := mulD_sound hr hv run
    obtain ⟨_, _, _, h2, run⟩ := addD_sound hc h1 run
    exact schemeK_sound hv rest h2 run

noncomputable def evalK (C : List Coef) (xh xl : Int) (xe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  match C with
  | [] => false
  | c::cs => schemeK xh xl xe cs c.h c.l c.e k

theorem evalK_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {u : DF} {xh xl : Int} {xe : Nat} (hu : IsD u xh xl)
    (h : evalK C xh xl xe k = true) : ∃ s t e, IsD (evalT T u) s t ∧ k s t e = true := by
  rw [evalT_rev]
  cases C with
  | nil => exact absurd h Bool.false_ne_true
  | cons c cs =>
    cases e : T.reverse with
    | nil => rw [e] at ok; simp [coefsOk] at ok
    | cons w ws =>
      rw [e] at ok
      cases coefsOk_sound ok with
      | cons a b => exact schemeK_sound hu b a h

/-! The coefficients, from the highest power down. -/

def C12 : List Coef := [
  ⟨152782954767207234500689405476339712, 327171526678288902299582464, 116⟩,
  ⟨-401997358344376107802634520488837120, 1341598639915515601515184128, 118⟩,
  ⟨796505278486278807772551331352412160, 24025174069044081809566990336, 119⟩,
  ⟨-2443613458648876227141226551698259968, 55145566829971802333001023488, 120⟩,
  ⟨7354645745024639629883061431676436480, -170125009265710596331417894912, 122⟩,
  ⟨-22503097672239885884700796915038552064, -438257596948647316899103768576, 124⟩,
  ⟨68608054527479480052437688182439411712, -642377241362068587530223091712, 125⟩,
  ⟨-204613795577533323986011194366386765824, -6438411900833309227293335355392, 127⟩,
  ⟨612369512550072573887038155020585402368, 13707248245343922995613264773120, 128⟩,
  ⟨-1839542507932294336718669831005083271168, -69518109016745863730437535301632, 130⟩,
  ⟨5524667463117573648394897592870215090176, 174121527770655698530730143383552, 132⟩,
  ⟨-16597736378293083642274705677331510329344, -498590138285622505753420702416896, 133⟩,
  ⟨49918009884096779409996568909139582910464, -996146441895936808304766273716224, 135⟩,
  ⟨-150395075814741906583835710334720591003648, 4869391959717609394935671317069824, 136⟩,
  ⟨454498525531000246888169754260771042230272, -18996064870890192494919296405733376, 138⟩,
  ⟨-1380909709489029186958179982591104653459456, -8996012468223754912650218704994304, 139⟩,
  ⟨4236638754062292921066225690630355234586624, -74333679366860472468506486119596032, 141⟩,
  ⟨-13238161769228771664188665002151191810932736, 268416992746873006502745557413396480, 143⟩,
  ⟨42914213572963730761147022592416903138902016, -369105747062498010918505952734871552, 144⟩,
  ⟨-151155320206946863190634015642445278739431424, 5309206885878826256255580904863301632, 146⟩,
  ⟨678696158294522323589255959050476725720842240, -5944083385253180216235123648684359680, 148⟩]

def C24 : List Coef := [
  ⟨-1032710893147580562427662090983440384, -8183240123620597796989566976, 119⟩,
  ⟨3213350076322785571699722375638548480, 28766765305865489348927946752, 121⟩,
  ⟨-4741397659898097172163673863353270272, -47315817088243170393660063744, 121⟩,
  ⟨13746261132007694068137281928338341888, -25467512296807508938250518528, 123⟩,
  ⟨-51228600292567261348341129144424202240, -1933095052922909824652201164800, 125⟩,
  ⟨155418719813032980940210228609524170752, -1014268059802012977053864820736, 126⟩,
  ⟨-458486749192709728470527815830074294272, -1700975553159257853620035518464, 128⟩,
  ⟨1386387071233542864425758245964543426560, 64519210424045929010060895191040, 130⟩,
  ⟨-4215701756785982623457977228202610786304, 70990870807233189576231587151872, 131⟩,
  ⟨12855135293032253056164459586350076657664, 400219476830130966960310050619392, 133⟩,
  ⟨-39440455880220345866488180509669198921728, 368728719425163235859292538011648, 134⟩,
  ⟨122105261764763581035997583524671235555328, -2337975569846933025917432720523264, 136⟩,
  ⟨-383057131517171397646524259851442868715520, 1897672174829134860677892886495232, 138⟩,
  ⟨1226049995682101240559331296743733529149440, 30649199267076323341894644739866624, 139⟩,
  ⟨-4051781355153489939476652112998342363971584, -110616825456767154276565188545085440, 141⟩,
  ⟨14146332871244891305864478907560652196282368, -584500341819852923489245335843241984, 143⟩,
  ⟨-54989641128247621975008319791430225214046208, -2492450014935318821891237416861171712, 145⟩,
  ⟨281834361660905579928899128891813550209630208, 6179172992017306043430891748230955008, 147⟩,
  ⟨658520901830371612325128344419499046405668864, 4736872464167932450257681007085879296, 148⟩]

def C46 : List Coef := [
  ⟨-27784301482920289182230446100971520, -1179259765795289473797324800, 114⟩,
  ⟨147634362143819337937383947828723712, -4408170912481637673870557184, 116⟩,
  ⟨-648177442139492428371253292519391232, -3126417937559813548090064896, 118⟩,
  ⟨3284834795145555769994223714444509184, 80076941776429396145672814592, 121⟩,
  ⟨-17054102834809442030596619683433021440, 596944902366586112172883968000, 123⟩,
  ⟨88418203435317324069316145682698993664, -1272854421418760572779225939968, 126⟩,
  ⟨-462339514591380985177579139895360749568, -16559798177235292015891415302144, 128⟩,
  ⟨2448874445690485621836335949884069773312, -15011142441644198979767659134976, 130⟩,
  ⟨-13198365586494624668013932383072759578624, -170373741672971665084740225990656, 133⟩,
  ⟨72917548433819725131953828924236459147264, 1147542021167896406421432656986112, 135⟩,
  ⟨-418159550583358929132652109675208743321600, 20688228631450125214904132390879232, 138⟩,
  ⟨2548568214697794331251204051959665460772864, -19301990803098592095353742479589376, 140⟩,
  ⟨-17408758162627489986338633264943283195346944, -30949483906525699464416375504633856, 143⟩,
  ⟨157941337506323880822290464368414422839853056, 1453016612198402930418763121691721728, 146⟩,
  ⟨1074801507226473821045333707456819080497987584, -23619991657185372876395103195012005888, 149⟩]

def C610 : List Coef := [
  ⟨-507253715264151594111084716477120512, 6599895574453545214458986496, 118⟩,
  ⟨2091655973923209360847973641890037760, -27587828874600323856151347200, 120⟩,
  ⟨-6731883865524016801236272306213355520, 259362303098280872869713936384, 122⟩,
  ⟨27975499678003543994703610771331350528, -685910206779209028625451974656, 124⟩,
  ⟨-120084480512391360248771422803514621952, -4904657384894786110377007513600, 126⟩,
  ⟨507439358891603217622245704171438211072, -14145696625898478246179001860096, 128⟩,
  ⟨-2165800967816160718397473742585658867712, 62935169429714715777993489252352, 130⟩,
  ⟨9387912863960675588160956898685159997440, 84223240901374290085728518930432, 132⟩,
  ⟨-41485828824070248572643242010909060628480, -604758274563562833553052212920320, 134⟩,
  ⟨188303505564625112547318753923730931449856, -10128692322878758230845082744913920, 137⟩,
  ⟨-889077821854415900405697451331769713295360, -33914427052896620916376821766815744, 139⟩,
  ⟨4471319273630102958090884442351091190857728, 159539096711529868756810069069266944, 141⟩,
  ⟨-25261669678997304064054339497389963626938368, 382514440128655878809343721205661696, 144⟩,
  ⟨190019501024185559069135191080051638307651584, -3988249676435099466081839084646432768, 147⟩,
  ⟨1438409805046883965006043315009775713139032064, 19320402239644469413445418190488207360, 150⟩]
theorem coefs_same : coefsOk T12.reverse C12 = true ∧ coefsOk T24.reverse C24 = true ∧ coefsOk T46.reverse C46 = true ∧
    coefsOk T610.reverse C610 = true := by decide +kernel

/-! ### Words -/

theorem zero_is : Is 0x00000000#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
theorem one_is : Is 0x3f800000#32 (2^149) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

/-- The word with the value `v`. -/
noncomputable def findK (v : Int) (k : W → Bool) : Bool :=
  forceNat v.toNat fun n => forceNat (Nat.sub (length n) 23) fun e => forceNat (Nat.add (Nat.mul e 8388608) (Nat.shiftRight n e)) fun c =>
  forceWord (BitVec.ofNat 32 c) fun w => and (and (Nat.blt c 2139095040) (Nat.blt 0 n)) (and (decide (val w = v)) (k w))

theorem findK_sound {k : W → Bool} (ha : Is a v) (h : findK v k = true) : k a = true := by
  unfold findK at h
  simp only [forceNat_eq, forceWord_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  generalize Nat.add _ _ = c at *
  have f : finite (BitVec.ofNat 32 c) := by
    unfold finite
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := c) (by omega)]
    change c % 2^31 < 0x7f800000
    omega
  rw [word_eq ha.fin f (by rw [ha.eq, h3]) (by rw [ha.eq]; omega)]
  exact h4

/-! ### The logarithm -/

noncomputable def fmaK (U : Nat) (a b c : Int) (k : Int → Nat → Bool) : Bool :=
  forceInt (a*b + c*2^149) fun x => rnd 149 U x fun _ p e => forceNat (Nat.sub e 149) fun e => k p e

theorem fmaK_sound {a b c : W} {x y z : Int} {U : Nat} {k : Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (hc : Is c z)
    (h : fmaK U x y z k = true) : ∃ p e, Is (fmaf a b c) p ∧ k p e = true := by
  unfold fmaK at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  rw [forceNat_eq] at h
  exact ⟨_, _, fma_is ha.fin ha.eq hb.fin hb.eq hc sm, h⟩

theorem ln_consts : Is 0x3e124925#32 101946268322064548481017704916588144988520448 ∧ Is (fneg 0x3e2aaaab#32) (-118937311270104645514632825197610088779481088) ∧
    Is 0x3e4ccccd#32 142724771397360781361693993591040810086825984 ∧ Is (fneg 0x3e800000#32) (-178405961588244985132285746181186892047843328) ∧
    Is 0x3eaaaaab#32 237874622540209291029265650395220177558962176 ∧ Is 0xb22aaaab#32 (-7089216188794651360191871237612371968) ∧
    Is (fneg 0x3f000000#32) (-356811923176489970264571492362373784095686656) ∧ Is 0x3f800000#32 713623846352979940529142984724747568191373312 ∧
    Is (fneg 0x3f800000#32) (-713623846352979940529142984724747568191373312) ∧ Is 0x3f317218#32 494646358439118383336582547474078384059842560 ∧
    Is 0xb102e308#32 (-1359206664829713270019802594384281600) ∧ Is 0xa4ca86c4#32 (-62678893627570706642278285312) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

/-- `lnBody`. -/
noncomputable def bodyK (zh zl : Int) (ze : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  fmaK 298 zh 101946268322064548481017704916588144988520448 (-118937311270104645514632825197610088779481088) fun t _ =>
  fmaK 298 zh t 142724771397360781361693993591040810086825984 fun t _ =>
  fmaK 298 zh t (-178405961588244985132285746181186892047843328) fun t _ =>
  mulV zh ze t 147 fun t te =>
  addW 237874622540209291029265650395220177558962176 (-7089216188794651360191871237612371968) 147 t te fun ph pl pe =>
  mulD ph pl pe zh zl ze fun ph pl pe =>
  addW ph pl pe (-356811923176489970264571492362373784095686656) 148 fun ph pl pe =>
  mulD ph pl pe zh zl ze fun ph pl pe =>
  addW ph pl pe 713623846352979940529142984724747568191373312 149 fun ph pl pe =>
  mulD ph pl pe zh zl ze k

theorem bodyK_sound {z : DF} {zh zl : Int} {ze : Nat} (hz : IsD z zh zl)
    (h : bodyK zh zl ze k = true) : ∃ s t e, IsD (lnBody z) s t ∧ k s t e = true := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, -⟩ := ln_consts
  unfold bodyK at h
  obtain ⟨_, _, t1, h⟩ := fmaK_sound hz.hi c0 c1 h
  obtain ⟨_, _, t2, h⟩ := fmaK_sound hz.hi t1 c2 h
  obtain ⟨_, _, t3, h⟩ := fmaK_sound hz.hi t2 c3 h
  obtain ⟨_, _, t4, h⟩ := mulV_sound hz.hi.fin hz.hi.eq t3.fin t3.eq h
  obtain ⟨_, _, _, p0, h⟩ := addW_sound (a := DF.mk 0x3eaaaaab#32 0xb22aaaab#32) ⟨c4, c5⟩ t4 h
  obtain ⟨_, _, _, p1, h⟩ := mulD_sound p0 hz h
  obtain ⟨_, _, _, p2, h⟩ := addW_sound p1 c6 h
  obtain ⟨_, _, _, p3, h⟩ := mulD_sound p2 hz h
  obtain ⟨_, _, _, p4, h⟩ := addW_sound p3 c7 h
  exact mulD_sound p4 hz h

/-- `lnRest`. -/
noncomputable def lnK (zh zl : Int) (ze : Nat) (j : Nat) (e : W) (k : Int → Int → Nat → Bool) : Bool :=
  bodyK zh zl ze fun ph pl pe => forceWord (ASIF_LOG2_HI.getD j 0) fun a => forceWord (ASIF_LOG2_LO.getD j 0) fun b =>
  wordK a fun ah ae => wordK b fun al _ => wordK e fun wv we => addW ah al ae wv we fun bh bl be =>
  mulD bh bl be 494646358439118383336582547474078384059842560 (-1359206664829713270019802594384281600) 148 fun mh ml me =>
  fmaK (Nat.add me 130) bh (-62678893627570706642278285312) ml fun ml _ => addD mh ml me ph pl pe k

theorem lnK_sound {z : DF} {zh zl : Int} {ze j : Nat} {e : W} (hz : IsD z zh zl)
    (h : lnK zh zl ze j e k = true) : ∃ s t e', IsD (lnRest z j e) s t ∧ k s t e' = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l1, l2, l3⟩ := ln_consts
  unfold lnK at h
  obtain ⟨_, _, _, p, h⟩ := bodyK_sound hz h
  simp only [forceWord_eq] at h
  obtain ⟨_, a, h⟩ := wordK_sound h
  obtain ⟨_, b, h⟩ := wordK_sound h
  obtain ⟨_, w, h⟩ := wordK_sound h
  obtain ⟨_, _, _, bs, h⟩ := addW_sound (a := DF.mk (ASIF_LOG2_HI.getD j 0) (ASIF_LOG2_LO.getD j 0)) ⟨a, b⟩ w h
  obtain ⟨_, _, _, m, h⟩ := mulD_sound (b := DF.mk 0x3f317218#32 0xb102e308#32) bs ⟨l1, l2⟩ h
  obtain ⟨_, _, m', h⟩ := fmaK_sound bs.hi l3 m.lo h
  exact addD_sound (a := lnTable _ e) ⟨m.hi, m'⟩ p h

/-- `asif_lgamma_log_df_pos` for a pair in the normal range. -/
noncomputable def logK (h l : Int) (u : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  findK h fun y => and (Bool.not (BitVec.ult y 0x800000#32)) (forceWord ((y >>> 23) - 127#32) fun e => forceWord ((127#32 - e) <<< 23) fun s =>
  wordK s fun sv se => mulV h u sv se fun mh me => mulV l (Nat.sub u 24) sv se fun ml _ => findK mh fun m =>
  forceNat (((m &&& 0x7fffff#32) + 0x10000#32) >>> 17).toNat fun j => forceWord (ASIF_LOG2_INVC.getD j 0) fun c =>
  wordK c fun cv ce => mulW mh ml me cv ce fun h l u =>
  addW h l u (-713623846352979940529142984724747568191373312) 149 fun h l u => forceWord (ofInt e) fun e => lnK h l u j e k)

theorem logK_sound {u : Nat} (hr : IsD r h l) (H : logK h l u k = true) :
    ∃ s t e, IsD (asif_lgamma_log_df_pos r) s t ∧ k s t e = true := by
  obtain ⟨-, -, -, -, -, -, -, -, one, -⟩ := ln_consts
  rw [ln_eq]
  unfold logK at H
  have H := findK_sound hr.hi H
  simp only [Bool.and_eq_true, Bool.not_eq_true', forceWord_eq] at H
  obtain ⟨c, H⟩ := H
  obtain ⟨_, s, H⟩ := wordK_sound H
  obtain ⟨_, _, mh, H⟩ := mulV_sound hr.hi.fin hr.hi.eq s.fin s.eq H
  obtain ⟨_, _, ml, H⟩ := mulV_sound hr.lo.fin hr.lo.eq s.fin s.eq H
  have H := findK_sound mh H
  rw [forceNat_eq] at H
  obtain ⟨_, i, H⟩ := wordK_sound H
  obtain ⟨_, _, _, p, H⟩ := mulW_sound (a := DF.mk _ _) ⟨mh, ml⟩ i.fin i.eq H
  obtain ⟨_, _, _, z, H⟩ := addW_sound p one H
  have res := lnK_sound z H
  unfold sigOf expOf
  rw [c, Bool.cond_false, Bool.cond_false]
  exact res

/-! ### `asif_digamma_ge1_df` -/

theorem quotients : fdiv (fneg 0x3f800000#32) 0x41400000#32 = 0xbdaaaaab#32 ∧ fdiv 0x442cc000#32 0x46fff000#32 = 0x3caccacd#32 ∧
    fdiv (fneg 0x3f800000#32) 0x43040000#32 = 0xbbf83e10#32 ∧ fdiv 0x3f800000#32 0x43700000#32 = 0x3b888889#32 ∧
    fdiv (fneg 0x3f800000#32) 0x437c0000#32 = 0xbb820821#32 := by decide +kernel

/-- The terms after `-1/(2x)`, from the square of `1/x`. -/
noncomputable def tailK (qh ql : Int) (qe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  wordK 0xbdaaaaab#32 fun c5 _ => wordK 0x3caccacd#32 fun c4 _ => wordK 0xbbf83e10#32 fun c3 _ => wordK 0x3b888889#32 fun c2 _ =>
  wordK 0xbb820821#32 fun c1 _ => fmaK 294 qh c5 c4 fun p _ => fmaK 293 qh p c3 fun p _ => fmaK 292 qh p c2 fun p _ => fmaK 291 qh p c1 fun p pe =>
  mulW qh ql qe p pe fun h l e => pairK ⟨0x3c088889#32, 0xaf888889#32⟩ fun ch cl ce => addD ch cl ce h l e fun h l e =>
  mulD h l e qh ql qe fun h l e => pairK ⟨0xbdaaaaab#32, 0x312aaaab#32⟩ fun ch cl ce => addD ch cl ce h l e fun h l e =>
  mulD h l e qh ql qe k

/-- The code for the series. -/
def tailOf (q : DF) : DF :=
  asif_df_mul (asif_df_add ⟨0xbdaaaaab#32, 0x312aaaab#32⟩ (asif_df_mul (asif_df_add ⟨0x3c088889#32, 0xaf888889#32⟩ (asif_df_mul_f q
    (fmaf q.hi (fmaf q.hi (fmaf q.hi (fmaf q.hi (fdiv (fneg 0x3f800000#32) 0x41400000#32) (fdiv 0x442cc000#32 0x46fff000#32))
      (fdiv (fneg 0x3f800000#32) 0x43040000#32)) (fdiv 0x3f800000#32 0x43700000#32)) (fdiv (fneg 0x3f800000#32) 0x437c0000#32)))) q)) q

theorem tailK_sound {qe : Nat} (hq : IsD r h l) (H : tailK h l qe k = true) : ∃ s t e, IsD (tailOf r) s t ∧ k s t e = true := by
  obtain ⟨e5, e4, e3, e2, e1⟩ := quotients
  unfold tailOf
  rw [e5, e4, e3, e2, e1]
  unfold tailK at H
  obtain ⟨_, c5, H⟩ := wordK_sound H
  obtain ⟨_, c4, H⟩ := wordK_sound H
  obtain ⟨_, c3, H⟩ := wordK_sound H
  obtain ⟨_, c2, H⟩ := wordK_sound H
  obtain ⟨_, c1, H⟩ := wordK_sound H
  obtain ⟨_, _, p1, H⟩ := fmaK_sound hq.hi c5 c4 H
  obtain ⟨_, _, p2, H⟩ := fmaK_sound hq.hi p1 c3 H
  obtain ⟨_, _, p3, H⟩ := fmaK_sound hq.hi p2 c2 H
  obtain ⟨_, _, p4, H⟩ := fmaK_sound hq.hi p3 c1 H
  obtain ⟨_, _, _, i1, H⟩ := mulW_sound hq p4.fin p4.eq H
  obtain ⟨_, _, _, a, H⟩ := pairK_sound H
  obtain ⟨_, _, _, i2, H⟩ := addD_sound a i1 H
  obtain ⟨_, _, _, i3, H⟩ := mulD_sound i2 hq H
  obtain ⟨_, _, _, b, H⟩ := pairK_sound H
  obtain ⟨_, _, _, i4, H⟩ := addD_sound b i3 H
  exact mulD_sound i4 hq H

/-- `asif_digamma_ge1_df`. -/
noncomputable def ge1K (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  cond (decide (h < 2*2^149))
    (wordK (fneg 0x3fbb16c3#32) fun r1 _ => wordK (fneg 0x3255af90#32) fun r2 _ => wordK (fneg 0xa511e563#32) fun r3 e3 =>
      addW h l e r1 149 fun dh dl de => addW dh dl de r2 123 fun dh dl de => addD dh dl de r3 0 e3 fun dh dl de =>
      mulW h l e (2*2^149) 150 fun uh ul ue => addW uh ul ue (-3*2^149) 150 fun uh ul ue =>
      evalK C12 uh ul ue fun ph pl pe => mulD dh dl de ph pl pe k)
    <|
  cond (decide (h < 4*2^149)) (addW h l e (-3*2^149) 150 fun uh ul ue => evalK C24 uh ul ue k)
    <|
  cond (decide (h < 6*2^149)) (addW h l e (-5*2^149) 151 fun uh ul ue => evalK C46 uh ul ue k)
    <|
  cond (decide (h < 10*2^149)) (mulW h l e (2^148) 148 fun uh ul ue => addW uh ul ue (-4*2^149) 151 fun uh ul ue => evalK C610 uh ul ue k)
    <|
  and (decide (h < 2^48*2^149)) (logK h l e fun nh nl ne => divD (2^149) 0 149 h l e fun ih il ie =>
    mulV (-2^148) 148 ih ie fun gh ge => mulV (-2^148) 148 il (Nat.sub ie 24) fun gl _ => addD nh nl ne gh gl ge fun rh rl re =>
    cond (decide (h < 2^24*2^149)) (mulD ih il ie ih il ie fun qh ql qe => tailK qh ql qe fun th tl te => addD rh rl re th tl te k)
      (k rh rl re))

theorem words_is : Is 0x40000000#32 (2*2^149) ∧ Is (fneg 0x40400000#32) (-3*2^149) ∧ Is (fneg 0x40a00000#32) (-5*2^149) ∧
    Is (fneg 0x40800000#32) (-4*2^149) ∧ Is 0x3f000000#32 (2^148) ∧ Is (fneg 0x3f000000#32) (-2^148) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

theorem limits : (finite 0x40000000#32 ∧ val 0x40000000#32 = 2*2^149) ∧ (finite 0x40800000#32 ∧ val 0x40800000#32 = 4*2^149) ∧
    (finite 0x40c00000#32 ∧ val 0x40c00000#32 = 6*2^149) ∧ (finite 0x41200000#32 ∧ val 0x41200000#32 = 10*2^149) ∧
    (finite 0x57800000#32 ∧ val 0x57800000#32 = 2^48*2^149) ∧ (finite 0x4b800000#32 ∧ val 0x4b800000#32 = 2^24*2^149) := by
  unfold finite; decide +kernel

theorem ge1K_sound (hr : IsD r h l) (H : ge1K h l e k = true) : ∃ s t e, IsD (asif_digamma_ge1_df r) s t ∧ k s t e = true := by
  obtain ⟨t12, t24, t46, t610⟩ := coefs_same
  obtain ⟨w2, m3, m5, m4, half, mhalf⟩ := words_is
  obtain ⟨l2, l4, l6, l10, l48, l24⟩ := limits
  have fl {c : W} {n : Int} (g : finite c ∧ val c = n) : flt r.hi c = decide (h < n) := by rw [flt_eq hr.hi.fin g.1, g.2, hr.hi.eq]
  have fl48 : fle 0x57800000#32 r.hi = !decide (h < 2^48*2^149) := by
    rw [Bool.eq_iff_iff, fle_iff l48.1 hr.hi.fin, l48.2, hr.hi.eq]; simp
  have e12 (u : DF) := (eval_eq u).1
  have e24 (u : DF) := (eval_eq u).2.1
  have e46 (u : DF) := (eval_eq u).2.2.1
  have e610 (u : DF) := (eval_eq u).2.2.2
  unfold asif_digamma_ge1_df
  dsimp only
  rw [fl l2, fl l4, fl l6, fl l10, fl48, fl l24, e12, e24, e46, e610]
  unfold ge1K at H
  revert H; cases decide (h < 2*2^149) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    revert H; cases decide (h < 4*2^149) <;> intro H
    · rw [Bool.cond_false] at H ⊢
      revert H; cases decide (h < 6*2^149) <;> intro H
      · rw [Bool.cond_false] at H ⊢
        revert H; cases decide (h < 10*2^149) <;> intro H
        · rw [Bool.cond_false] at H ⊢
          rw [Bool.and_eq_true] at H
          rw [H.1, Bool.not_true, Bool.cond_false]
          obtain ⟨_, _, _, n, H⟩ := logK_sound hr H.2
          obtain ⟨_, _, _, i, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0x00000000#32⟩) ⟨one_is, zero_is⟩ hr H
          obtain ⟨_, _, g1, H⟩ := mulV_sound mhalf.fin mhalf.eq i.hi.fin i.hi.eq H
          obtain ⟨_, _, g2, H⟩ := mulV_sound mhalf.fin mhalf.eq i.lo.fin i.lo.eq H
          obtain ⟨_, _, _, s, H⟩ := addD_sound (b := DF.mk _ _) n ⟨g1, g2⟩ H
          revert H; cases decide (h < 2^24*2^149) <;> intro H
          · rw [Bool.cond_false] at H ⊢; exact ⟨_, _, _, s, H⟩
          · rw [Bool.cond_true] at H ⊢
            obtain ⟨_, _, _, q, H⟩ := mulD_sound i i H
            obtain ⟨_, _, _, t, H⟩ := tailK_sound q H
            exact addD_sound s t H
        · rw [Bool.cond_true] at H ⊢
          obtain ⟨_, _, _, u, H⟩ := mulW_sound hr half.fin half.eq H
          obtain ⟨_, _, _, u, H⟩ := addW_sound u m4 H
          exact evalK_sound t610 u H
      · rw [Bool.cond_true] at H ⊢
        obtain ⟨_, _, _, u, H⟩ := addW_sound hr m5 H
        exact evalK_sound t46 u H
    · rw [Bool.cond_true] at H ⊢
      obtain ⟨_, _, _, u, H⟩ := addW_sound hr m3 H
      exact evalK_sound t24 u H
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, r1, H⟩ := wordK_sound H
    obtain ⟨_, r2, H⟩ := wordK_sound H
    obtain ⟨_, r3, H⟩ := wordK_sound H
    obtain ⟨_, _, _, d1, H⟩ := addW_sound hr r1 H
    obtain ⟨_, _, _, d2, H⟩ := addW_sound d1 r2 H
    obtain ⟨_, _, _, d3, H⟩ := addD_sound (b := DF.mk _ _) d2 ⟨r3, zero_is⟩ H
    obtain ⟨_, _, _, u, H⟩ := mulW_sound hr w2.fin w2.eq H
    obtain ⟨_, _, _, u, H⟩ := addW_sound u m3 H
    obtain ⟨_, _, _, p, H⟩ := evalK_sound t12 u H
    exact mulD_sound d3 p H

/-! ### `asif_digamma_pos_df` -/

noncomputable def posK (x : W) (k : Int → Bool) : Bool :=
  wordK x fun v e => cond (decide (v < 2^149))
    (addW v 0 e (2^149) 149 fun h l u => ge1K h l u fun ph pl pe => divD (2^149) 0 149 v 0 e fun ih il ie => negK ih il fun ih il =>
      addD ph pl pe ih il ie fun h l _ => addV h l 200 fun p _ => k p)
    (ge1K v 0 e fun h l _ => addV h l 200 fun p _ => k p)

theorem posK_sound {k : Int → Bool} (H : posK x k = true) :
    ∃ p, Is (fadd (asif_digamma_pos_df ⟨x, 0#32⟩).hi (asif_digamma_pos_df ⟨x, 0#32⟩).lo) p ∧ k p = true := by
  unfold posK at H
  obtain ⟨_, i, H⟩ := wordK_sound H
  have hx : IsD ⟨x, 0#32⟩ (val x) 0 := ⟨i, zero_is⟩
  unfold asif_digamma_pos_df
  dsimp only
  rw [flt_eq i.fin one_is.fin, one_is.eq]
  revert H; cases decide (val x < 2^149) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, _, s, H⟩ := ge1K_sound hx H
    obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
    exact ⟨_, p, H⟩
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, a, H⟩ := addW_sound hx one_is H
    obtain ⟨_, _, _, g, H⟩ := ge1K_sound a H
    obtain ⟨_, _, _, d, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0x00000000#32⟩) ⟨one_is, zero_is⟩ hx H
    rw [negK_eq] at H
    obtain ⟨_, _, _, s, H⟩ := addD_sound g d.neg H
    obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
    exact ⟨_, p, H⟩

/-! ### Below 0 -/

/-- `x - rint x`. -/
theorem rint_is (f : finite x) (small : (val x).natAbs ≤ 2^173) :
    Is (fneg (rintf x)) (-(nearestInt (val x) (2^149)*2^149)) := by
  have b := nearestInt_bounds (val x) (d := 2^149) (Nat.pow_pos (by decide))
  have shape : rintf x = store (nearestInt (val x) (2^149)*2^149) (decide (F.sign ≤ x.toNat)) := by
    unfold rintf integral ofInteger
    exact ite_eq_left f
  generalize nearestInt (val x) (2^149) = n at *
  have cast : ((2^149 : Nat) : Int) = 2^149 := by decide +kernel
  rw [cast] at b
  have fit : EFT.Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ x.toNat))).exact fit
  rw [← shape] at r
  exact Is.neg ⟨r.1, r.2, by omega⟩

/-- The magnitude of a word. -/
theorem mag_is (h : Is a v) : Is (fabsf a) (Int.ofNat v.natAbs) := by
  unfold fabsf
  have b := (val_code (a &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (a &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← (val_code a).1, h.eq] at c
  refine ⟨?_, ?_, ?_⟩
  · have f := h.fin
    unfold finite at *
    rw [mag_eq]
    change a.toNat % 2^31 % 2^31 < F.inf
    rw [Nat.mod_mod]; exact f
  · change _ = ((v.natAbs : Nat) : Int); omega
  · change ((v.natAbs : Nat) : Int).natAbs ≤ _; rw [Int.natAbs_natCast]; exact h.small

open AsIf.Sincos in
/-- `asif_mc_sincos_reduced`, like `sincosR`, but with the index as the code rounds it. The middle between two cells is allowed. -/
noncomputable def sincosE (h l : Int) (e : Nat) (k : Int → Int → Nat → Int → Int → Nat → Bool) : Bool :=
  and (decide ((h*2^11).natAbs ≤ 51*2^154)) (wordK 0x41a2f983#32 fun c ce => mulV h e c ce fun w _ =>
  and (Nat.ble w.natAbs (Nat.pow 2 173)) (forceInt (nearestInt w (2^149)) fun n =>
  pairK ⟨stepHi n, stepLo n⟩ fun jh jl je => addD h l e jh jl je fun dh dl de => mulD dh dl de dh dl de fun qh ql qe =>
  sinD dh dl de qh ql qe fun yh yl ye => cosD qh ql qe fun xh xl xe =>
  pairK ⟨sinHi n, sinLo n⟩ fun sh sl se => pairK ⟨cosHi n, cosLo n⟩ fun ch cl ce =>
  combD sh sl se ch cl ce yh yl ye xh xl xe fun Sh Sl Se => negK sh sl fun nh nl =>
  combD ch cl ce nh nl se yh yl ye xh xl xe fun Ch Cl Ce => k Sh Sl Se Ch Cl Ce))

open AsIf.Sincos in
theorem sincosE_sound (hr : IsD r h l) {k : Int → Int → Nat → Int → Int → Nat → Bool} (ok : sincosE h l e k = true) :
    ∃ sh sl se ch cl ce, IsD (asif_mc_sincos_reduced r).1 sh sl ∧ IsD (asif_mc_sincos_reduced r).2 ch cl ∧ k sh sl se ch cl ce = true := by
  unfold sincosE at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨small, ok⟩ := ok
  obtain ⟨_, c, ok⟩ := wordK_sound ok
  obtain ⟨w, _, i, ok⟩ := mulV_sound hr.hi.fin hr.hi.eq c.fin c.eq ok
  rw [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at ok
  obtain ⟨top, ok⟩ := ok
  obtain ⟨m, ix⟩ := nearest_spec hr.hi.fin (in_iff.mpr (by rw [hr.hi.eq]; omega))
  have u : m = nearestInt w (2^149) := by
    have a := (rint_is i.fin (by rw [i.eq]; exact top)).eq
    have b := neg_val (rintf (fmul r.hi 0x41a2f983#32))
    have v := ix.value
    change val (rintf (fmul r.hi 0x41a2f983#32)) = _ at v
    change val (fneg _) = _ at b
    rw [i.eq] at a
    omega
  rw [← u] at ok
  clear u top i c small
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  obtain ⟨_, _, _, hj, ok⟩ := pairK_sound ok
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

/-- `π*cot (π*r)` of the code for `r > 0`. -/
noncomputable def cotK (v : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  pairK ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ fun ph pl pe => cond (decide (v ≤ 2^147))
    (mulW ph pl pe v e fun h l e => sincosE h l e fun sh sl se ch cl ce => divD ch cl ce sh sl se fun h l e => mulD ph pl pe h l e k)
    (addV (2^148) (-v) 148 fun v e => mulW ph pl pe v e fun h l e => sincosE h l e fun sh sl se ch cl ce =>
      divD sh sl se ch cl ce fun h l e => mulD ph pl pe h l e k)

noncomputable def leftK (x : W) (k : Int → Bool) : Bool :=
  wordK x fun v e => and (Nat.ble v.natAbs (Nat.pow 2 173)) (forceInt (-(nearestInt v (2^149)*2^149)) fun n => addV v n e fun r e' =>
  forceInt (Int.ofNat r.natAbs) fun m => cotK m e' fun th tl te => forceInt (-v) fun w => twoP (Nat.add e 2) (2^149) w fun h l u =>
  ge1K h l u fun ph pl pe => forceInt (cond (decide (r < 0)) th (-th)) fun th => forceInt (cond (decide (r < 0)) tl (-tl)) fun tl =>
  addD ph pl pe th tl te fun h l _ => addV h l 200 fun p _ => k p)

set_option simprocs false in
theorem leftK_sound {k : Int → Bool} (H : leftK x k = true) : ∃ p, Is (fadd (left x).hi (left x).lo) p ∧ k p = true := by
  unfold leftK at H
  obtain ⟨e, i, H⟩ := wordK_sound H
  simp only [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at H
  obtain ⟨sm, H⟩ := H
  obtain ⟨r, _, hr, H⟩ := addV_sound i (rint_is i.fin sm) H
  have hr : Is (fsub x (rintf x)) r := hr
  have m := mag_is hr
  unfold cotK at H
  obtain ⟨_, _, _, hp, H⟩ := pairK_sound H
  unfold left cotOf
  dsimp only
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have cl : fle (fabsf (fsub x (rintf x))) 0x3e800000#32 = decide (Int.ofNat r.natAbs ≤ 2^147) := by
    rw [Bool.eq_iff_iff, fle_iff m.fin q.1, q.2, m.eq, decide_eq_true_eq]
  have cs : flt (fsub x (rintf x)) 0#32 = decide (r < 0) := by rw [flt_eq hr.fin zero_is.fin, zero_is.eq, hr.eq]
  rw [cl, cs]
  -- The last steps are the same in all cases.
  have last {t : DF} {th tl : Int} {te : Nat} (ht : IsD t th tl) (H : (twoP (Nat.add e 2) (2^149) (-val x) fun h l u =>
      ge1K h l u fun ph pl pe =>
      addD ph pl pe (cond (decide (r < 0)) th (-th)) (cond (decide (r < 0)) tl (-tl)) te fun h l _ => addV h l 200 fun p _ => k p) = true) :
      ∃ p, Is (fadd (asif_df_add (asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
        ⟨fneg (flip (decide (r < 0)) t).hi, fneg (flip (decide (r < 0)) t).lo⟩).hi (asif_df_add (asif_digamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
        ⟨fneg (flip (decide (r < 0)) t).hi, fneg (flip (decide (r < 0)) t).lo⟩).lo) p ∧ k p = true := by
    obtain ⟨_, _, _, a, H⟩ := twoP_sound one_is i.neg H
    obtain ⟨_, _, _, g, H⟩ := ge1K_sound a H
    have f : IsD ⟨fneg (flip (decide (r < 0)) t).hi, fneg (flip (decide (r < 0)) t).lo⟩ (cond (decide (r < 0)) th (-th))
        (cond (decide (r < 0)) tl (-tl)) := by
      unfold flip
      revert H; cases decide (r < 0) <;> intro H
      · exact ht.neg
      · have := ht.neg.neg; rwa [Int.neg_neg, Int.neg_neg] at this
    obtain ⟨_, _, _, s, H⟩ := addD_sound g f H
    obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
    exact ⟨_, p, H⟩
  revert H; cases decide (Int.ofNat r.natAbs ≤ 2^147) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, b, H⟩ := addV_sound words_is.2.2.2.2.1 m.neg H
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp b.fin b.eq H
    obtain ⟨_, _, _, _, _, _, s, c, H⟩ := sincosE_sound a H
    obtain ⟨_, _, _, d, H⟩ := divD_sound s c H
    obtain ⟨_, _, _, t, H⟩ := mulD_sound hp d H
    exact last t H
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp m.fin m.eq H
    obtain ⟨_, _, _, _, _, _, s, c, H⟩ := sincosE_sound a H
    obtain ⟨_, _, _, d, H⟩ := divD_sound c s H
    obtain ⟨_, _, _, t, H⟩ := mulD_sound hp d H
    exact last t H

end AsIf.Digamma
