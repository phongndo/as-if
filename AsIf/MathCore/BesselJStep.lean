import AsIf.MathCore.BesselJTable
import AsIf.MathCore.BesselJPack
import AsIf.MathCore.SincosPoint

/-!
The parts of the branch `x ≥ 8` on one input, with the evaluator of `BesselJRun.lean`: words, polynomials, quotients and
the inverse square root.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r : DF} {x y : Int}

/-! ### Words -/

theorem is_val {w : W} (h : (val w).natAbs ≤ 2^274) : Is w (val w) := by
  refine ⟨?_, rfl, h⟩
  have top : value F.n (252*2^23) = 2^274 := by decide +kernel
  rw [val_mag, ← top] at h
  exact Nat.lt_of_le_of_lt (value_le.mp h) (by decide)

noncomputable def wordK (w : W) (k : Int → Nat → Bool) : Bool :=
  forceInt (val w) fun x => and (Nat.ble x.natAbs (Nat.pow 2 274)) (forceNat (length x.natAbs) fun e => k x e)

theorem wordK_sound {w : W} {k : Int → Nat → Bool} (h : wordK w k = true) : ∃ e, Is w (val w) ∧ k (val w) e = true := by
  unfold wordK at h
  rw [forceInt_eq, Bool.and_eq_true, Nat.ble_eq, forceNat_eq] at h
  exact ⟨_, is_val h.1, h.2⟩

noncomputable def pairK (r : DF) (k : Int → Int → Nat → Bool) : Bool := wordK r.hi fun h e => wordK r.lo fun l _ => k h l e

theorem pairK_sound {k : Int → Int → Nat → Bool} (h : pairK r k = true) : ∃ h l e, IsD r h l ∧ k h l e = true := by
  unfold pairK at h
  obtain ⟨e, i, h⟩ := wordK_sound h
  obtain ⟨_, j, h⟩ := wordK_sound h
  exact ⟨_, _, e, ⟨i, j⟩, h⟩

/-- A pair with the opposite sign. -/
noncomputable def negK (h l : Int) (k : Int → Int → Bool) : Bool := forceInt (-h) fun h => forceInt (-l) fun l => k h l

theorem negK_eq (h l : Int) (k : Int → Int → Bool) : negK h l k = k (-h) (-l) := by
  unfold negK; rw [forceInt_eq, forceInt_eq]

/-! ### Polynomials -/

def evalR (x : DF) : List DF → DF
  | [] => DF.mk 0#32 0#32
  | c::cs => horner x cs c

theorem horner_append (x c : DF) : ∀ (cs : List DF) (r : DF), horner x (cs ++ [c]) r = asif_df_add (asif_df_mul (horner x cs r) x) c
  | [], _ => rfl
  | d::cs, r => by rw [List.cons_append, horner, horner, horner_append x c cs]

theorem evalJ_rev (u : DF) : ∀ T : List DF, evalJ T u = evalR u T.reverse
  | [] => rfl
  | [c] => rfl
  | c::d::l => by
    rw [evalJ, evalJ_rev u (d::l), show (c::d::l).reverse = (d::l).reverse ++ [c] from List.reverse_cons]
    cases e : (d::l).reverse with
    | nil => simp at e
    | cons a m => rw [List.cons_append, evalR, evalR, horner_append]

/-- The literal coefficients are the words of the table. -/
def coefsOk : List DF → List Coef → Bool
  | [], [] => true
  | w::ws, c::cs => decide (val w.hi = c.h ∧ val w.lo = c.l ∧ (val w.hi).natAbs ≤ 2^274 ∧ (val w.lo).natAbs ≤ 2^274) && coefsOk ws cs
  | _, _ => false

theorem coefsOk_sound : ∀ {ws : List DF} {cs : List Coef}, coefsOk ws cs = true → Coefs ws cs
  | [], [], _ => .nil
  | w::ws, c::cs, h => by
    unfold coefsOk at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    refine .cons ⟨?_, ?_⟩ (coefsOk_sound h5)
    · rw [← h1]; exact is_val h3
    · rw [← h2]; exact is_val h4
  | [], _::_, h => by simp [coefsOk] at h
  | _::_, [], h => by simp [coefsOk] at h

noncomputable def polyR (C : List Coef) (xh xl : Int) (xe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  match C with
  | [] => false
  | c::cs => polyD xh xl xe cs c.h c.l c.e k

theorem polyR_sound {T : List DF} {C : List Coef} (ok : coefsOk T.reverse C = true) {u : DF} {xh xl : Int} {xe : Nat} (hu : IsD u xh xl)
    {k : Int → Int → Nat → Bool} (h : polyR C xh xl xe k = true) : ∃ s t e, IsD (evalJ T u) s t ∧ k s t e = true := by
  rw [evalJ_rev]
  cases C with
  | nil => exact absurd h Bool.false_ne_true
  | cons c cs =>
    cases e : T.reverse with
    | nil => rw [e] at ok; simp [coefsOk] at ok
    | cons w ws =>
      rw [e] at ok
      cases coefsOk_sound ok with
      | cons a b => exact polyD_sound hu b a h

/-- The tables, from the highest power down. -/
def CP0 : List Coef := [
  ⟨-145518643388518108783243750985957376, 3909267355813813445332041728, 116⟩,
  ⟨1052623307232290618395047492021387264, -19403770600986568893128507392, 119⟩,
  ⟨-3636318495459387335548667231429722112, 56419203237501194256070475776, 121⟩,
  ⟨8376805665313870581944716087705731072, -242180407108076092767040700416, 122⟩,
  ⟨-15843156781230621786687667005839900672, -311068608197710575550741872640, 123⟩,
  ⟨30362047151125620990348985047745298432, 1244519240269314264610845491200, 124⟩,
  ⟨-72829919216117989857864004326628786176, -2230289820630597669529625559040, 125⟩,
  ⟨258314618776689687442327253970063458304, -1301071656742930728688749117440, 127⟩,
  ⟨-1558492565499306553134663993072975609856, 11581723331778219283049089073152, 130⟩,
  ⟨19539651538038263331685963786121065267200, -235159476718913113701173543567360, 133⟩,
  ⟨-784010573385842219819615095522793959194624, 4837299060540408009335316152320, 139⟩,
  ⟨713623846352979940529142984724747568191373312, -56344245114318604377593479168, 149⟩]

def CQ0 : List Coef := [
  ⟨1119596299112523519720946877031514112, -6314978676259329474958458880, 119⟩,
  ⟨-7981730313072040720788954315069849600, -52977448097456139431424557056, 122⟩,
  ⟨26928519158961844310960650666540793856, 634298972361812457641866166272, 124⟩,
  ⟨-59576916144466302588601907575940710400, 1985804974236744915812624629760, 125⟩,
  ⟨105045824240438981741220222023231340544, -412905553595895695090795937792, 126⟩,
  ⟨-179397426166468537259723262890780655616, -8774309249825072250323180978176, 127⟩,
  ⟨363970274226681663958184297997711441920, -7129652714898381511436007374848, 128⟩,
  ⟨-1036640445213710043902479676348689285120, 33521728603403915821940394164224, 129⟩,
  ⟨4703283419731034636634953136529962172416, -19716267224474500352173999652864, 131⟩,
  ⟨-39567791768379053979250262401646992556032, -628109266725219368001539258974208, 134⟩,
  ⟨816677680610252312312099057836243707494400, -40419668319845490781404230844416, 139⟩,
  ⟨-89202980794122492566142873090593446023921664, 144703481012530030563435741184, 146⟩]

def CP1 : List Coef := [
  ⟨155086741373276698626192277271216128, -468185337460008282224590848, 116⟩,
  ⟨-1122937588410237589630279406049034240, 34181142650768369502593744896, 119⟩,
  ⟨3885633994171924410145381708522848256, 28123040641119596531268190208, 121⟩,
  ⟨-8977603596689638993866472585080864768, -284622146967820947724869566464, 122⟩,
  ⟨17072036287850870791939593543679475712, -632857781669104367836969566208, 123⟩,
  ⟨-33035461419778145843094260266129424384, 698513636238010167343380955136, 124⟩,
  ⟨80509427681939018178812728133801738240, 2389444149204226341236459438080, 125⟩,
  ⟨-292759971335246471851601359514837712896, -9652050445619183569933187416064, 127⟩,
  ⟨1841855351664217944000453383963730247680, 38479794517620546827312158474240, 130⟩,
  ⟨-25122409120334909997881953439298512486400, 249368204319194659483263376031744, 134⟩,
  ⟨1306684288976403699699358492537989931991040, -5130028962964804125013256962048, 139⟩,
  ⟨713623846352979940529142984724747568191373312, -21871283826741305149019389952, 149⟩]

def CQ1 : List Coef := [
  ⟨-1190174647756130533993378073045630976, 18998775729049185249956724736, 119⟩,
  ⟨8492037640175817090999569402480820224, 256705707499143656736877969408, 122⟩,
  ⟨-28690074321352196908327302368201801728, -208606232582534200198585909248, 124⟩,
  ⟨63629524124962339204340383908148281344, 1930964774513021396217722044416, 125⟩,
  ⟨-112691947860052399412651128654787510272, -1829954488812395573811615891456, 126⟩,
  ⟨193987841186180213850905229417642983424, -688309622299689163879950057472, 127⟩,
  ⟨-398727387703256178193544896742003048448, -3403117115271534017079075143680, 128⟩,
  ⟨1158621696107415701065957798197969551360, -33473705234145544292604366028800, 129⟩,
  ⟨-5426869253712855536304618561885272276992, 124751531206112155298480099688448, 131⟩,
  ⟨48360637556644701745922760370649636536320, -2082357199697517619766871619272704, 135⟩,
  ⟨-1143348752854353237236938680970741190492160, 42771133006616431384316767895552, 139⟩,
  ⟨267608942382367477698428619271780338071764992, -162739662544218895224557010944, 147⟩]

theorem coefs_ok : coefsOk TP0.reverse CP0 = true ∧ coefsOk TQ0.reverse CQ0 = true ∧ coefsOk TP1.reverse CP1 = true ∧
    coefsOk TQ1.reverse CQ1 = true := by decide +kernel

/-! ### Quotients and roots -/

/-- `asif_df_div`. -/
noncomputable def divD (ah al : Int) (ae : Nat) (bh bl : Int) (be : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  divV 2139095040 ah bh fun q1 e1 => mulW bh bl be q1 e1 fun ph pl pe => negK ph pl fun ph pl =>
  addD ah al ae ph pl pe fun rh rl re => divV 2139095040 rh bh fun q2 e2 => mulW bh bl be q2 e2 fun ph pl pe => negK ph pl fun ph pl =>
  addD rh rl re ph pl pe fun sh _ _ => divV 2139095040 sh bh fun q3 e3 =>
  fastP (Nat.add e1 1) q1 q2 fun s t e => addW s t e q3 e3 k

theorem divD_sound {a b : DF} {ah al bh bl : Int} {ae be : Nat} {k : Int → Int → Nat → Bool} (ha : IsD a ah al) (hb : IsD b bh bl)
    (h : divD ah al ae bh bl be k = true) : ∃ s t e, IsD (asif_df_div a b) s t ∧ k s t e = true := by
  unfold divD at h
  obtain ⟨q1, _, i1, h⟩ := divV_sound F_inf.symm ha.hi hb.hi h
  obtain ⟨_, _, _, p1, h⟩ := mulW_sound hb i1.fin i1.eq h
  rw [negK_eq] at h
  obtain ⟨_, _, _, r1, h⟩ := addD_sound ha p1.neg h
  obtain ⟨q2, _, i2, h⟩ := divV_sound F_inf.symm r1.hi hb.hi h
  obtain ⟨_, _, _, p2, h⟩ := mulW_sound hb i2.fin i2.eq h
  rw [negK_eq] at h
  obtain ⟨_, _, _, r2, h⟩ := addD_sound r1 p2.neg h
  obtain ⟨q3, _, i3, h⟩ := divV_sound F_inf.symm r2.hi hb.hi h
  obtain ⟨_, _, _, s, h⟩ := fastP_sound i1 i2 h
  exact addW_sound s i3 h

/-- The value of `sqrtf` of a positive word. -/
noncomputable def sqrtV (a : W) (k : Int → Nat → Bool) : Bool :=
  forceNat a.toNat fun m => and (and (Nat.blt 0 m) (Nat.blt m 2139095040))
    (forceNat (rootBy 2139095039 m) fun c => forceNat (value F.n c) fun v => and (Nat.ble v (Nat.pow 2 274))
      (forceInt (Int.ofNat v) fun v => k v (Nat.add (Nat.div c 8388608) 22)))

theorem last_le {m : Nat} (h : m < 2139095040) : m ≤ F.last := by
  have e := F.endpoint
  rw [F_inf] at e
  omega

theorem sqrtf_code {a : W} (pos : 0 < a.toNat) (fin : a.toNat < 2139095040) : sqrtf a = BitVec.ofNat 32 (rootBy 2139095039 a.toNat) := by
  rw [rootBy_eq (last_le fin)]
  exact sqrtf_pos pos (by rw [F_inf]; exact fin)

/-- A word with the code `c`. -/
theorem is_code {w : W} {c : Nat} (e : w = BitVec.ofNat 32 c) (top : value F.n c ≤ 2^274) : Is w (Int.ofNat (value F.n c)) := by
  have v : value F.n (252*2^23) = 2^274 := by decide +kernel
  rw [← v] at top
  have le : c ≤ 252*2^23 := value_le.mp top
  have l31 : c < 2^31 := Nat.lt_of_le_of_lt le (by decide)
  have tn : w.toNat = c := by rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le (by decide))
  have vl : val w = Int.ofNat (value F.n c) := by
    rw [val_signed, tn, ite_eq_right (Nat.not_le.mpr l31), Nat.mod_eq_of_lt l31]; rfl
  refine ⟨?_, vl, by rw [← v]; exact top⟩
  unfold finite
  rw [tn, F_inf, F_sign, Nat.mod_eq_of_lt l31]
  exact Nat.lt_of_le_of_lt le (by decide)

theorem sqrtV_sound {a : W} {k : Int → Nat → Bool} (h : sqrtV a k = true) : ∃ v e, Is (sqrtf a) v ∧ k v e = true := by
  unfold sqrtV at h
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨pos, fin⟩, h⟩ := h
  rw [Nat.blt_eq] at pos fin
  have w := sqrtf_code pos fin
  rw [forceNat_eq] at h
  generalize rootBy 2139095039 a.toNat = c at w h
  rw [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at h
  exact ⟨_, _, is_code w h.1, h.2⟩

/-- `asif_bessel_inv_sqrt_norm`. -/
noncomputable def isqR (a : W) (k : Int → Int → Nat → Bool) : Bool :=
  wordK a fun x xe => sqrtV a fun q _ => divV 2139095040 (2^149) q fun s se =>
  prodP (Nat.add (Nat.add se se) 2) s s fun ph pl _ e => mulW ph pl (Nat.sub e 149) x xe fun ph pl pe => negK ph pl fun ph pl =>
  addW ph pl pe (2^149) 149 fun rh rl re => mulV (2^148) 148 s se fun t te => mulW rh rl re t te fun ch cl ce =>
  addV ch cl (Nat.add ce 2) fun c _ => fastP (Nat.add se 1) s c k

theorem isqR_sound {a : W} {k : Int → Int → Nat → Bool} (h : isqR a k = true) : ∃ s t e, IsD (asif_bessel_inv_sqrt_norm a) s t ∧ k s t e = true := by
  have one : Is 0x3f800000#32 (2^149) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  have half : Is 0x3f000000#32 (2^148) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  unfold isqR at h
  obtain ⟨_, hx, h⟩ := wordK_sound h
  obtain ⟨q, _, hq, h⟩ := sqrtV_sound h
  obtain ⟨s, _, hs, h⟩ := divV_sound F_inf.symm one hq h
  obtain ⟨_, _, _, h2, h⟩ := prodP_sound hs.fin hs.eq hs.fin hs.eq h
  obtain ⟨_, _, _, h3, h⟩ := mulW_sound h2 hx.fin hx.eq h
  rw [negK_eq] at h
  obtain ⟨_, _, _, h4, h⟩ := addW_sound h3.neg one h
  obtain ⟨_, _, h5, h⟩ := mulV_sound half.fin half.eq hs.fin hs.eq h
  obtain ⟨_, _, _, h6, h⟩ := mulW_sound h4 h5.fin h5.eq h
  obtain ⟨_, _, h7, h⟩ := addV_sound h6.hi h6.lo h
  exact fastP_sound hs h7 h

end AsIf.BesselJ.Run
