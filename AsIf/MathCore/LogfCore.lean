import AsIf.MathCore.LogfExact

/-!
The arithmetic of `logf` after the reduction. For a reduced argument `z` the program `body` computes a
double word near `log(1+z)`. The program `tail` adds `(T+e)*log 2` for a table entry and an exponent.
-/

namespace AsIf.Logf
open Model Model.Model MathCore Program EFT.Lane LogTools

set_option maxRecDepth 100000

/-- The coefficients of `log(1+z)`, in units of `2^-100`. -/
def coeffs : List Int := [
  0, 1267650600228229401496703205376, -633825300114114700748351602688,
  422550200076076467165567735125, -316912650057057350374175801344, 253530120045645880299340641075,
  -211275100038038233582783867563, 181092942889747057356671886482,
  -158456325028528675187087900672, 140850066692025489055189245042,
  -126765060022822940149670320538, 115240963657111763772427564125]

/-- `-log (I/256)` for the 65 table centers `I`, in units of `2^-100`. -/
def centers : List Int := [
  0, 19963414163270036054256140654, 40246256474942693924483083943, 55674243259058230942216528061,
  76541390997175768088589469961, 97757795872550767122630473399, 113906429545632485659512862361,
  130263438430858957408431501423, 146834270475946070473497664716, 169271150009787467764752465806,
  186363327157936878158669375810, 203689117596030146684335797188, 215372615971883639243387281296,
  233102284006099916916749169645, 251083445067671834131347668703, 269323336735352305041942133931,
  281630720790898596767108551726, 300318783083798174264984092294, 312932325962286164443686730944,
  332091138003825790538572322628, 345026460450034283736604390409, 358095139086064444129539880403,
  371299952240466181669825554335, 391368718624883765278597117297, 404926608293343764878366690391,
  418631072581869736752438459083, 432485315401937385134761653319, 446492646876285437320478809344,
  460656488086029317800062027158, 474980376085989992308058967217, 489467969206631234661752757373,
  504123052662487168142705727550, 511514622294347141427381271164, 526428330784299834740018375026,
  541519587592092862503514564179, 556792671143874358674654170113, 564498777551415301354396955278,
  580052967790284710197270887744, 587902222591657204517190924890, 603748061422685791139926775740,
  611745883537469269787010404999, 627894517210550988323892793961, 636046639197745562955458218439,
  652509865402589102696427401193, 660822358140864573137877596316, 677612677780687235397570337392,
  686091977624964071064000957882, 694628377561601104215181957441, 711875590556605321100378501480,
  720588000111033032738844285421, 729360703636802141907767212896, 747090371671018419581129101245,
  756049070443284836232480723745, 765071532732590336795727600303, 774158672722883272071189934813,
  783311424400270807706322065531, 792530742129094241094909674915, 811172998694686508274362415793,
  820597953637072775206236727822, 830093508150652040902630062122, 839660727904391063261942573665,
  849300702879559546061636110267, 859014548114952786400984322009, 868803404480888239096589333998,
  878668439483319573618263538048]

/-- `log 2`, in units of `2^-100`. -/
def ln2 : Int := 878668439483319573618263538048

/-- Registers 0 and 1 hold `z`, 108 and 110 the result. Written by `lean_trace.py`. -/
def body : List Op := [
  .const 0x3de38e39#32, .const 0xbe000000#32, .fused 0 2 3,                  -- 2
  .const 0x3e124925#32, .fused 0 4 5, .const 0xbe2aaaab#32, .fused 0 6 7,    -- 5
  .const 0x3e4ccccd#32, .const 0xb14ccccd#32, .mul 0 8, .twoSum 9 11,        -- 9
  .add 13 10, .add 12 14, .sub 15 12, .sub 14 16, .const 0xbe800000#32,      -- 14
  .const 0x00000000#32, .mul 15 0, .neg 20, .fused 15 0 21,                  -- 19
  .fused 17 0 22, .fused 15 1 23, .add 20 24, .sub 25 20, .sub 24 26,        -- 23
  .twoSum 18 25, .twoSum 19 27, .add 29 30, .add 28 32, .sub 33 28,          -- 28
  .sub 32 34, .add 35 31, .add 33 36, .sub 37 33, .sub 36 38,                -- 35
  .const 0x3eaaaaab#32, .const 0xb22aaaab#32, .mul 37 0, .neg 42,            -- 40
  .fused 37 0 43, .fused 39 0 44, .fused 37 1 45, .add 42 46, .sub 47 42,    -- 44
  .sub 46 48, .twoSum 40 47, .twoSum 41 49, .add 51 52, .add 50 54,          -- 49
  .sub 55 50, .sub 54 56, .add 57 53, .add 55 58, .sub 59 55, .sub 58 60,    -- 56
  .const 0xbf000000#32, .mul 59 0, .neg 63, .fused 59 0 64,                  -- 62
  .fused 61 0 65, .fused 59 1 66, .add 63 67, .sub 68 63, .sub 67 69,        -- 66
  .twoSum 62 68, .twoSum 19 70, .add 72 73, .add 71 75, .sub 76 71,          -- 71
  .sub 75 77, .add 78 74, .add 76 79, .sub 80 76, .sub 79 81, .mul 0 0,      -- 78
  .neg 83, .fused 0 0 84, .fused 1 0 85, .fused 0 1 86, .add 83 87,          -- 84
  .sub 88 83, .sub 87 89, .mul 80 88, .neg 91, .fused 80 88 92,              -- 89
  .fused 82 88 93, .fused 80 90 94, .add 91 95, .sub 96 91, .sub 95 97,      -- 94
  .twoSum 0 96, .twoSum 1 98, .add 100 101, .add 99 103, .sub 104 99,        -- 99
  .sub 103 105, .add 106 102, .add 104 107, .sub 108 104, .sub 107 109]      -- 106

/-- Registers 0 to 4 hold the result of `body`, the table entry and the exponent. -/
def tail : List Op := [
  .twoSum 2 4, .add 6 3, .add 5 7, .sub 8 5, .sub 7 9,                       -- 5
  .const 0x3f317218#32, .const 0xb102e308#32, .mul 8 11, .neg 13,            -- 11
  .fused 8 11 14, .fused 10 11 15, .fused 8 12 16, .add 13 17,               -- 15
  .sub 18 13, .sub 17 19, .twoSum 18 0, .twoSum 20 1, .add 22 23,            -- 19
  .add 21 25, .sub 26 21, .sub 25 27, .add 28 24, .add 26 29, .sub 30 26,    -- 26
  .sub 29 31, .const 0xa4ca86c4#32, .mul 8 33, .twoSum 30 34, .add 36 32,    -- 32
  .add 35 37, .sub 38 35, .sub 37 39]

/-- `body` with its fast two-sums and products, for evaluation. -/
def bodyM : List Macro := [
  .op (.const 0x3de38e39#32), .op (.const 0xbe000000#32), .op (.fused 0 2 3),
  .op (.const 0x3e124925#32), .op (.fused 0 4 5), .op (.const 0xbe2aaaab#32), .op (.fused 0 6 7),
  .op (.const 0x3e4ccccd#32), .op (.const 0xb14ccccd#32), .op (.mul 0 8), .op (.twoSum 9 11),
  .op (.add 13 10), .fast 12 14, .op (.const 0xbe800000#32), .op (.const 0x00000000#32),
  .prod 15 0, .op (.fused 17 0 22), .op (.fused 15 1 23), .fast 20 24, .op (.twoSum 18 25),
  .op (.twoSum 19 27), .op (.add 29 30), .fast 28 32, .op (.add 35 31), .fast 33 36,
  .op (.const 0x3eaaaaab#32), .op (.const 0xb22aaaab#32), .prod 37 0, .op (.fused 39 0 44),
  .op (.fused 37 1 45), .fast 42 46, .op (.twoSum 40 47), .op (.twoSum 41 49), .op (.add 51 52),
  .fast 50 54, .op (.add 57 53), .fast 55 58, .op (.const 0xbf000000#32), .prod 59 0,
  .op (.fused 61 0 65), .op (.fused 59 1 66), .fast 63 67, .op (.twoSum 62 68),
  .op (.twoSum 19 70), .op (.add 72 73), .fast 71 75, .op (.add 78 74), .fast 76 79, .prod 0 0,
  .op (.fused 1 0 85), .op (.fused 0 1 86), .fast 83 87, .prod 80 88, .op (.fused 82 88 93),
  .op (.fused 80 90 94), .fast 91 95, .op (.twoSum 0 96), .op (.twoSum 1 98), .op (.add 100 101),
  .fast 99 103, .op (.add 106 102), .fast 104 107]

theorem body_macros : expand 2 bodyM = body := rfl

/-- `tail` with its exact residuals. -/
def tailM : List Macro := [
  .op (.twoSum 2 4), .op (.add 6 3), .fast 5 7,
  .op (.const 0x3f317218#32), .op (.const 0xb102e308#32), .prod 8 11, .op (.fused 10 11 15),
  .op (.fused 8 12 16), .fast 13 17, .op (.twoSum 18 0), .op (.twoSum 20 1), .op (.add 22 23),
  .fast 21 25, .op (.add 28 24), .fast 26 29, .op (.const 0xa4ca86c4#32), .op (.mul 8 33),
  .op (.twoSum 30 34), .op (.add 36 32), .fast 35 37]

theorem tail_macros : expand 5 tailM = tail := rfl

/-- `z = z.hi + z.lo` with `|z.hi| ≤ 77/2^13` and `|z.lo| ≤ 2^-30`. -/
def small : List (Int × Nat) := [(0, 77*2^147), (0, 2^130)]

/-- The polynomial is met within `gap`. -/
noncomputable def bodyOk (T gap : Nat) (ms : List Model) : Bool :=
  Nat.ble (at' ms 108).size (78*2^147) && Nat.ble (at' ms 110).size (2^130) &&
  gapOk T gap ms 108 110 (horner T ((at' ms 0).add (at' ms 1)) coeffs)

noncomputable def tailOk (T gap : Nat) (ms : List Model) : Bool :=
  gapOk T gap ms 38 40 (((at' ms 0).add (at' ms 1)).add
    ((((at' ms 2).add (at' ms 3)).add (at' ms 4)).mul T (Model.const (ln2*2^60))))

/-- The inputs of `tail` for the exponent `e`. The table entry is at least `1/50` for `e = 0`
and at most `49/50` for `e = -1`, because other inputs near 1 take another path. -/
def wide (e : Int) : List (Int × Nat) :=
  [(0, 78*2^147), (0, 2^130), if e = 0 then (51*2^160/100, 49*2^160/100+1) else
    if e = -1 then (49*2^160/100, 49*2^160/100) else (2^159, 2^159), (0, 2^135), (e*2^160, 0)]

end AsIf.Logf
