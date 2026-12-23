import AsIf.MathCore.ErfInvWalk

/-!
The correction of the inverse error functions on numbers instead of words, as for `lambert_w0f`: the finite word with
the value `v` in units of `2^-149` is the number `v + 2^280`. This is about ten times faster in the kernel.
-/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Grid Alg Packed
open Erf (headSum segSum segNo segT headT horner row_eq rowSum)
open Erfc (tailArg tailRatio)
open Mills (tailT)
open Sweep (forceNat forceNat_eq)
open Lam (Is Two B isWord is_word wordOk withK withK_sound addK addK_sound mulK mulK_sound twoSumK twoSumK_sound prodK prodK_sound
  dfAddK dfAddK_sound dfAddWK dfAddWK_sound dfMulK dfMulK_sound dfMulWK dfMulWK_sound dfNegK dfNegK_sound dfDivK dfDivK_sound expK expK_sound)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Constants and tables -/

/-- The numbers of 1, 2, -3/16 and of the pair `halfSpi`. -/
def oneN : Nat := 1942668892225729070919461906823518906643120462898492501192341552723629032773399871488
def twoN : Nat := 1942668892225729070919461906823518906643834086744845481132870695708353780341591244800
def shiftN : Nat := 1942668892225729070919461906823518906642273034580948337512963195429268395036172615680
def spiH : Nat := 1942668892225729070919461906823518906643039271738421644600545731206904942523001602048
def spiL : Nat := 1942668892225729070919461906823518906642406839033140571119024414965319802510242742272

theorem zero_is : Is B 0x00000000#32 := is_word (by decide +kernel)
theorem one_is : Is oneN 0x3f800000#32 := is_word (by decide +kernel)
theorem two_is : Is twoN 0x40000000#32 := is_word (by decide +kernel)
theorem shift_is : Is shiftN (fneg 0x3e400000#32) := is_word (by decide +kernel)
theorem spi_is : Two spiH spiL halfSpi := ⟨is_word (by decide +kernel), is_word (by decide +kernel)⟩

/-- `headT` in numbers. -/
def headN : List (Nat × Nat) := [
  (1942668892225729070919461906823518906643212077375350400645563644666718843302796328960,
    1942668892225729070919461906823518906642406839010295913866107234265991529393438064640),
  (1942668892225729070919461906823518906642138426299003542719787318729427012137164734464,
    1942668892225729070919461906823518906642406839044819742870372347672824091343547531264),
  (1942668892225729070919461906823518906642487362881270462001303735136716604070294454272,
    1942668892225729070919461906823518906642406839051145307639743160275170676493869121536),
  (1942668892225729070919461906823518906642387666711490470217423546775738359648679362560,
    1942668892225729070919461906823518906642406839052756018203976298372188033639570735104),
  (1942668892225729070919461906823518906642410567007302648619493158533767209815096950784,
    1942668892225729070919461906823518906642406839051982723845664685987549899724540608512),
  (1942668892225729070919461906823518906642406229023138505950655950356380539269073076224,
    1942668892225729070919461906823518906642406839052139500741193879118580311948672368640),
  (1942668892225729070919461906823518906642406925081867904085557239607595016569785155584,
    1942668892225729070919461906823518906642406839052142053724784103945345368070207569920),
  (1942668892225729070919461906823518906642406828400839581820871830417721284942379352064,
    1942668892225729070919461906823518906642406839052139442597149797189911396591771582464),
  (1942668892225729070919461906823518906642406840226915264182514105624037415373433208832,
    1942668892225729070919461906823518906642406839052139515609964149301313450384121921536),
  (1942668892225729070919461906823518906642406838935348954765078089896157955878671089664,
    1942668892225729070919461906823518906642406839052139517364800974501861877624841699328),
  (1942668892225729070919461906823518906642406839062706287135164963500910266836238467072,
    1942668892225729070919461906823518906642406839052139521259417795126665297430801547264)]
/-- `tailT` in numbers. -/
def tailN : List (Nat × Nat) := [
  (1942668892225729070919461906823518906642793361411589541145377739864537960032585646080,
    1942668892225729070919461906823518906642406839062397973592954554344681143921088135168),
  (1942668892225729070919461906823518906642160939550540215468999287325142001637918769152,
    1942668892225729070919461906823518906642406839050480439477905356578723772874736271360),
  (1942668892225729070919461906823518906640985861317255854852647284044127675971947986944,
    1942668892225729070919461906823518906642406839072995895158934217414802410775148232704),
  (1942668892225729070919461906823518906638321765230524900282042380355292457119785156608,
    1942668892225729070919461906823518906642406839040727482779101172041406798135075799040),
  (1942668892225729070919461906823518906636285600277179367830354949084698006652717105152,
    1942668892225729070919461906823518906642406838929931300053437088557546981640412069888),
  (1942668892225729070919461906823518906642142914219337919179505975277741690834649088000,
    1942668892225729070919461906823518906642406839060862155945025143812100718391076061184),
  (1942668892225729070919461906823518906657442327047157537327757632755148201248365215744,
    1942668892225729070919461906823518906642406838422289816808928680213691431136283066368),
  (1942668892225729070919461906823518906651794578255037926782547846258948145754922811392,
    1942668892225729070919461906823518906642406838978334302087493225657034353353240346624),
  (1942668892225729070919461906823518906595995139019862684838377882319963776749255262208,
    1942668892225729070919461906823518906642406841188171915363055156848468951289376538624),
  (1942668892225729070919461906823518906610160881618584394406756966081593249968804593664,
    1942668892225729070919461906823518906642406838759995952626830515803157106604204097536),
  (1942668892225729070919461906823518906829599011133676293681061627391841248455256178688,
    1942668892225729070919461906823518906642406829468490695503627473904872567461315084288),
  (1942668892225729070919461906823518906691276172673194660683703152266585120758416015360,
    1942668892225729070919461906823518906642406838190219054031415169469658852444724002816),
  (1942668892225729070919461906823518905903681848844780660932184688244200438018273705984,
    1942668892225729070919461906823518906642406872082351853424533200527447002701811941376),
  (1942668892225729070919461906823518906765631751786661549016441694167948056573308305408,
    1942668892225729070919461906823518906642406842597348951064368355016027895110928695296)]
/-- `segT 0` in numbers. -/
def segN0 : List (Nat × Nat) := [
  (1942668892225729070919461906823518906642914336684588959257629381823489935463426293760,
    1942668892225729070919461906823518906642406839038333497999907556023862842700955910144),
  (1942668892225729070919461906823518906642865649976771124549740508776016942576122724352,
    1942668892225729070919461906823518906642406839070046837873165665448078086424974327808),
  (1942668892225729070919461906823518906642062730848031994812087008477839335694780071936,
    1942668892225729070919461906823518906642406839049340415940108105313369757748077527040),
  (1942668892225729070919461906823518906642425956175328399385010996405021119655943602176,
    1942668892225729070919461906823518906642406839051554650795631371429561971628801261568),
  (1942668892225729070919461906823518906642514372863264667272656765887179467806656692224,
    1942668892225729070919461906823518906642406839056128485249360737812253867682111160320),
  (1942668892225729070919461906823518906642368843771712391206021035307296299383525474304,
    1942668892225729070919461906823518906642406839051720160051301001173213805608704147456),
  (1942668892225729070919461906823518906642387662157555356658301766207295371128218845184,
    1942668892225729070919461906823518906642406839051881499984339439641798032533378564096),
  (1942668892225729070919461906823518906642419994852283675198519281538213367306308812800,
    1942668892225729070919461906823518906642406839052711856069664116116223873070705672192),
  (1942668892225729070919461906823518906642408482630427103838751897956087082426218577920,
    1942668892225729070919461906823518906642406839052096470936208310468672617037791494144),
  (1942668892225729070919461906823518906642404007909160572023774744858463536430020820992,
    1942668892225729070919461906823518906642406839052080607304057286391724711214458077184),
  (1942668892225729070919461906823518906642406957943255300051447377468282911169961787392,
    1942668892225729070919461906823518906642406839052140949715001788771791649732435116032),
  (1942668892225729070919461906823518906642407274318272873114452925968615410633113862144,
    1942668892225729070919461906823518906642406839052158103707298834253710177680320626688)]
/-- `segT 1` in numbers. -/
def segN1 : List (Nat × Nat) := [
  (1942668892225729070919461906823518906643065442600049758787066851750431564242318524416,
    1942668892225729070919461906823518906642406839043555317173271098886924795751126007808),
  (1942668892225729070919461906823518906642575626166991420339163360409213546447281061888,
    1942668892225729070919461906823518906642406839050432180811836293028052169319147110400),
  (1942668892225729070919461906823518906642195855158574647392623721401017708652617793536,
    1942668892225729070919461906823518906642406839054272420713383019628915979647149146112),
  (1942668892225729070919461906823518906642526396591826283105352666463706678585009897472,
    1942668892225729070919461906823518906642406839050931463302441721972893629985236975616),
  (1942668892225729070919461906823518906642402443554689226712025541033424266625432944640,
    1942668892225729070919461906823518906642406839052089542755260848266548933093106909184),
  (1942668892225729070919461906823518906642373169539523561863852356320187694481775001600,
    1942668892225729070919461906823518906642406839051837158259589878177146631798764077056),
  (1942668892225729070919461906823518906642422040132742333457003086880329406551947214848,
    1942668892225729070919461906823518906642406839051650616937442886793908540454717095936),
  (1942668892225729070919461906823518906642409426656457385259660558445510087653688606720,
    1942668892225729070919461906823518906642406839052165008337674989090759511944065974272),
  (1942668892225729070919461906823518906642402773553483758260487353687728376534758588416,
    1942668892225729070919461906823518906642406839052224121628438758484153992390991937536),
  (1942668892225729070919461906823518906642407464838266120710912691354467607381519892480,
    1942668892225729070919461906823518906642406839052152360462749935389019542778957266944),
  (1942668892225729070919461906823518906642407398218978968590792007635759260985366413312,
    1942668892225729070919461906823518906642406839052148681871310747211904018348112871424),
  (1942668892225729070919461906823518906642406615239201124292340308147051991453497556992,
    1942668892225729070919461906823518906642406839052140525376004146345435099024525885440)]

/-- The numbers belong to the pairs of the table. -/
noncomputable def areTwo : List (Nat × Nat) → List DF → Bool
  | [], [] => true
  | c::l, d::t => (isWord c.1 d.hi && isWord c.2 d.lo) && areTwo l t
  | _, _ => false

theorem tables_two : areTwo headN headT = true ∧ areTwo tailN tailT = true ∧ areTwo segN0 (segT 0) = true ∧
    areTwo segN1 (segT 1) = true := by decide +kernel

/-! ### Horner's scheme -/

variable {Y ah al : Nat} {y m e : W} {u : DF} {f : Nat → Nat → Bool}

/-- `Erf.horner` on numbers. `g` multiplies by the argument. -/
noncomputable def hornerK (g : Nat → Nat → (Nat → Nat → Bool) → Bool) : List (Nat × Nat) → (Nat → Nat → Bool) → Bool
  | [], k => k B B
  | [c], k => k c.1 c.2
  | c::d::l, k => hornerK g (d::l) fun h l => g h l fun h l => dfAddK c.1 c.2 h l k

theorem hornerK_sound {g : Nat → Nat → (Nat → Nat → Bool) → Bool} {G : DF → DF}
    (hg : ∀ {h l : Nat} {p : DF} {k : Nat → Nat → Bool}, Two h l p → g h l k = true → ∃ a b, Two a b (G p) ∧ k a b = true) :
    ∀ {l : List (Nat × Nat)} {t : List DF} {k : Nat → Nat → Bool}, areTwo l t = true → hornerK g l k = true →
      ∃ a b, Two a b (horner G t) ∧ k a b = true
  | [], [], _, _, h => ⟨B, B, ⟨zero_is, zero_is⟩, h⟩
  | [c], [_], _, t, h => by
    simp only [areTwo, Bool.and_eq_true] at t
    exact ⟨_, _, ⟨is_word t.1.1, is_word t.1.2⟩, h⟩
  | c::d::l, [_], _, t, _ => by simp [areTwo] at t
  | [_], _::_::_, _, t, _ => by simp [areTwo] at t
  | [], _::_, _, t, _ => by simp [areTwo] at t
  | _::_, [], _, t, _ => by simp [areTwo] at t
  | c::d::l, a::b::t, k, h, r => by
    rw [areTwo, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨_, _, p, r⟩ := hornerK_sound hg (l := d::l) (t := b::t) h.2 r
    obtain ⟨_, _, p, r⟩ := hg p r
    exact dfAddK_sound ⟨is_word h.1.1, is_word h.1.2⟩ p r

/-! ### The parts of the correction -/

theorem erfcx_ratio (h : flt y 0x41200000#32 = true) : asif_eval_erfcx_pos_df y = tailRatio y := by
  unfold asif_eval_erfcx_pos_df
  rw [h, Bool.cond_true]
  dsimp only
  rw [Erfc.tail_loop]
  rfl

/-- Pass the numbers of a pair of words. -/
noncomputable def pairK (r : DF) (k : Nat → Nat → Bool) : Bool :=
  (wordOk r.hi && wordOk r.lo) && withK r.hi fun a => withK r.lo fun b => k a b

theorem pairK_sound (h : pairK u f = true) : ∃ a b, Two a b u ∧ f a b = true := by
  unfold pairK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨_, a, r⟩ := withK_sound h.1.1 h.2
  obtain ⟨_, b, r⟩ := withK_sound h.1.2 r
  exact ⟨_, _, ⟨a, b⟩, r⟩

/-- The sum of a pair as a word. -/
noncomputable def outK (h l : Nat) (k : W → Bool) : Bool :=
  addK h l fun s => !Nat.beq s B && forceWord (Exp.storeFast ((s:Int)-(B:Int)) false) k

theorem outK_sound {k : W → Bool} (hu : Two ah al u) (h : outK ah al k = true) : k (fadd u.hi u.lo) = true := by
  obtain ⟨s, i, h⟩ := addK_sound hu.hi hu.lo h
  rw [Bool.and_eq_true, forceWord_eq, Exp.storeFast_eq, i.eq, Int.add_sub_cancel, Bool.not_eq_true'] at h
  have ne : s ≠ B := fun e => by rw [e, Nat.beq_refl] at h; exact absurd h.1 (by decide)
  have h := h.2
  have v := i.eq
  rwa [word_of_store i.fin fun z => by exfalso; omega] at h

/-- `erfcx y` for `y < 10`. -/
noncomputable def erfcxK (Y : Nat) (k : Nat → Nat → Bool) : Bool :=
  twoSumK Y twoN fun s e => dfDivK oneN B s e fun h l => dfAddWK h l shiftN fun uh ul =>
  hornerK (fun h l k => dfMulK h l uh ul k) tailN fun h l => dfDivK h l Y B k

theorem erfcxK_sound (hy : Is Y y) (h : erfcxK Y f = true) : ∃ a b, Two a b (tailRatio y) ∧ f a b = true := by
  obtain ⟨_, _, p, h⟩ := twoSumK_sound hy two_is h
  obtain ⟨_, _, p, h⟩ := dfDivK_sound (u := ⟨0x3f800000#32, 0x00000000#32⟩) ⟨one_is, zero_is⟩ p h
  obtain ⟨_, _, arg, h⟩ := dfAddWK_sound p shift_is h
  obtain ⟨_, _, p, h⟩ := hornerK_sound (G := fun p => asif_df_mul p (tailArg y)) (fun p h => dfMulK_sound p arg h) tables_two.2.1 h
  exact dfDivK_sound p (v := ⟨y, 0x00000000#32⟩) ⟨hy, zero_is⟩ h

/-- `erf y` for `y < 3/2`. -/
noncomputable def erfK (y : W) (Y : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (flt y 0x3f000000#32) (prodK Y Y fun qh ql => hornerK (fun h l k => dfMulK h l qh ql k) headN fun h l => dfMulWK h l Y k)
    (mulF y 0x40000000#32 fun d => forceNat (cond (BitVec.slt 6#32 (cond (BitVec.slt (toInt d - 1#32) 0#32) 0#32 (toInt d - 1#32))) 6#32
        (cond (BitVec.slt (toInt d - 1#32) 0#32) 0#32 (toInt d - 1#32))).toNat fun s => Nat.ble s 1 && forceWord (fsub y (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) fun u =>
      wordOk u && withK u fun U => hornerK (fun h l k => dfMulWK h l U k) (cond (Nat.beq s 0) segN0 segN1) k)

theorem erfK_sound (hy : Is Y y) (h : erfK y Y f = true) : ∃ a b, Two a b (erfOf y) ∧ f a b = true := by
  unfold erfK at h
  unfold erfOf
  revert h
  cases flt y 0x3f000000#32 with
  | true =>
    intro h
    rw [Bool.cond_true] at h ⊢
    obtain ⟨_, _, q, h⟩ := prodK_sound hy hy h
    obtain ⟨_, _, p, h⟩ := hornerK_sound (G := fun p => asif_df_mul p (asif_df_2prod y y)) (fun p h => dfMulK_sound p q h) tables_two.1 h
    exact dfMulWK_sound p hy h
  | false =>
    intro h
    rw [Bool.cond_false] at h ⊢
    rw [mulF_eq, forceNat_eq] at h
    change (Nat.ble (segNo y).toNat 1 && forceWord (fsub y (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 (segNo y).toNat))) fun u =>
      wordOk u && withK u fun U => hornerK (fun h l k => dfMulWK h l U k) (cond (Nat.beq (segNo y).toNat 0) segN0 segN1) f) = true at h
    rw [Bool.and_eq_true, forceWord_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨le, ok, h⟩ := h
    obtain ⟨_, a, h⟩ := withK_sound ok h
    have t : areTwo (cond (Nat.beq (segNo y).toNat 0) segN0 segN1) (segT (segNo y).toNat) = true := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with e | e <;> rw [e]
      · exact tables_two.2.2.1
      · exact tables_two.2.2.2
    have r := hornerK_sound (G := fun p => asif_df_mul_f p (fsub y (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 (segNo y).toNat))))
      (fun p h => dfMulWK_sound p a h) t h
    rw [← row_eq (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq] at r
    exact r

/-- `exp (y^2)`. The exponent is a word. -/
noncomputable def expSqK (Y : Nat) (k : Nat → Nat → W → Bool) : Bool :=
  prodK Y Y fun p e => expK p e fun h l q => forceWord (BitVec.ofInt 32 ((q:Int)-(2722258935367507707706996859454145691648:Nat))) (k h l)

theorem expSqK_sound {k : Nat → Nat → W → Bool} (hy : Is Y y) (h : expSqK Y k = true) :
    ∃ a b, Two a b (expSq y).1 ∧ k a b (expSq y).2 = true := by
  obtain ⟨_, _, p, h⟩ := prodK_sound hy hy h
  obtain ⟨_, _, q, t, eq, h⟩ := expK_sound p h
  rw [forceWord_eq, eq, Int.add_sub_cancel, BitVec.ofInt_toInt] at h
  exact ⟨_, _, t, h⟩

noncomputable def liftK (h l : Nat) (e : W) (k : Nat → Nat → Bool) : Bool :=
  forceWord (powWord e) fun p => wordOk p && withK p fun P => mulK h P fun h => mulK l P fun l => k h l

theorem liftK_sound (hu : Two ah al u) (h : liftK ah al e f = true) : ∃ a b, Two a b (lift u e) ∧ f a b = true := by
  unfold liftK at h
  rw [forceWord_eq, Bool.and_eq_true] at h
  obtain ⟨_, p, h⟩ := withK_sound h.1 h.2
  obtain ⟨_, a, h⟩ := mulK_sound hu.hi p h
  obtain ⟨_, b, h⟩ := mulK_sound hu.lo p h
  exact ⟨_, _, ⟨a, b⟩, h⟩

noncomputable def halleyK (h l Y : Nat) (k : Nat → Nat → Bool) : Bool :=
  dfMulWK h l Y fun a b => dfAddWK a b oneN fun a b => dfMulK h l a b fun a b => dfAddWK a b Y k

theorem halleyK_sound (hu : Two ah al u) (hy : Is Y y) (h : halleyK ah al Y f = true) :
    ∃ a b, Two a b (halley u y) ∧ f a b = true := by
  obtain ⟨_, _, p, h⟩ := dfMulWK_sound hu hy h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound p one_is h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound hu p h
  exact dfAddWK_sound p hy h

/-! ### The correction -/

noncomputable def nearK (y : W) (Y : Nat) (m e : W) (k : Nat → Nat → Bool) : Bool :=
  forceWord (fneg (fmul m (powWord e))) fun q => wordOk q && withK q fun Q =>
  erfK y Y fun h l => dfNegK h l fun h l => dfAddWK h l oneN fun h l => dfAddWK h l Q fun dh dl =>
  expSqK Y fun h l n => dfMulK h l dh dl fun h l => dfMulK spiH spiL h l fun h l => liftK h l n k

theorem nearK_sound (hy : Is Y y) (h : nearK y Y m e f = true) : ∃ a b, Two a b (nearD y m e) ∧ f a b = true := by
  unfold nearK at h
  rw [forceWord_eq, Bool.and_eq_true] at h
  obtain ⟨_, q, h⟩ := withK_sound h.1 h.2
  obtain ⟨_, _, p, h⟩ := erfK_sound hy h
  obtain ⟨_, _, p, h⟩ := dfNegK_sound p h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound p one_is h
  obtain ⟨_, _, p, h⟩ := dfAddWK_sound p q h
  obtain ⟨_, _, x, h⟩ := expSqK_sound hy h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound x p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound spi_is p h
  exact liftK_sound p h

noncomputable def farK (Y : Nat) (m e : W) (k : Nat → Nat → Bool) : Bool :=
  wordOk m && withK m fun M => expSqK Y fun h l n => dfMulWK h l M fun h l => forceWord (e+n) fun n => liftK h l n fun h l =>
  dfNegK h l fun ph pl => erfcxK Y fun h l => dfAddK h l ph pl fun h l => dfMulK spiH spiL h l k

theorem farK_sound (hy : Is Y y) (small : flt y 0x41200000#32 = true) (h : farK Y m e f = true) :
    ∃ a b, Two a b (farD y m e) ∧ f a b = true := by
  unfold farK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, q, h⟩ := withK_sound h.1 h.2
  obtain ⟨_, _, p, h⟩ := expSqK_sound hy h
  obtain ⟨_, _, p, h⟩ := dfMulWK_sound p q h
  rw [forceWord_eq] at h
  obtain ⟨_, _, p, h⟩ := liftK_sound p h
  obtain ⟨_, _, p, h⟩ := dfNegK_sound p h
  obtain ⟨_, _, x, h⟩ := erfcxK_sound hy h
  obtain ⟨_, _, p, h⟩ := dfAddK_sound x p h
  unfold farD
  rw [erfcx_ratio small]
  exact dfMulK_sound spi_is p h

/-- The result of the tail for the first value `y`. -/
noncomputable def tailK (y m e : W) (k : Nat → Nat → Bool) : Bool :=
  (wordOk y && flt y 0x41200000#32) && withK y fun Y =>
  cond (flt y 0x3fc00000#32) (nearK y Y m e fun h l => halleyK h l Y k) (farK Y m e fun h l => halleyK h l Y k)

theorem tailK_sound (h : tailK y m e f = true) : ∃ a b, Two a b (halley (tailD y m e) y) ∧ f a b = true := by
  unfold tailK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨_, i, r⟩ := withK_sound h.1.1 h.2
  unfold tailD
  revert r
  cases flt y 0x3fc00000#32 with
  | true =>
    intro r
    obtain ⟨_, _, p, r⟩ := nearK_sound i r
    exact halleyK_sound p i r
  | false =>
    intro r
    obtain ⟨_, _, p, r⟩ := farK_sound i h.1.2 r
    exact halleyK_sound p i r

/-- The result of the center for the first value `y`. -/
noncomputable def centerK (X : DF) (y : W) (k : Nat → Nat → Bool) : Bool :=
  wordOk y && withK y fun Y => pairK X fun Xh Xl => erfK y Y fun h l => dfNegK h l fun h l => dfAddK Xh Xl h l fun dh dl =>
  expSqK Y fun h l n => dfMulK h l dh dl fun h l => dfMulK spiH spiL h l fun h l => liftK h l n fun h l => halleyK h l Y k

theorem centerK_sound {X : DF} (h : centerK X y f = true) : ∃ a b, Two a b (halley (midD X y) y) ∧ f a b = true := by
  unfold centerK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, i, h⟩ := withK_sound h.1 h.2
  obtain ⟨_, _, x, h⟩ := pairK_sound h
  obtain ⟨_, _, p, h⟩ := erfK_sound i h
  obtain ⟨_, _, p, h⟩ := dfNegK_sound p h
  obtain ⟨_, _, p, h⟩ := dfAddK_sound x p h
  obtain ⟨_, _, q, h⟩ := expSqK_sound i h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound q p h
  obtain ⟨_, _, p, h⟩ := dfMulK_sound spi_is p h
  obtain ⟨_, _, p, h⟩ := liftK_sound p h
  exact halleyK_sound p i h

end AsIf.ErfInv
