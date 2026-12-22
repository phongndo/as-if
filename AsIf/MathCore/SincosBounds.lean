import AsIf.MathCore.SincosOps
import AsIf.MathCore.SincosStage

/-!
Kernel computations for the stages of `asif_mc_sincos_reduced`. All numbers are in units of
`2^-160`. `n` is the table index with its sign, between -16 and 16.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane

/-- `(-1)^i/i!` at odd degrees. -/
def sinCoeffs : List Int := [
  0, 1461501637330902918203684832716283019655932542976, 0,
  -243583606221817153033947472119380503275988757163, 0,
  12179180311090857651697373605969025163799437858, 0,
  -289980483597401372659461276332595837233319949, 0,
  4027506716630574620270295504619386628240555, 0, -36613697423914314729729959132903514802187, 0,
  234703188614835350831602302133996889758, 0, -1117634231499215956340963343495223285, 0,
  4108949380511823368900600527555968, 0, -12014471872841588797954972302795, 0,
  28605885411527592376083267388, 0, -56533370378513028411231754]

/-- `(-1)^i/i!` at even degrees. -/
def cosCoeffs : List Int := [
  1461501637330902918203684832716283019655932542976, 0,
  -730750818665451459101842416358141509827966271488, 0,
  60895901555454288258486868029845125818997189291, 0,
  -2029863385181809608616228934328170860633239643, 0,
  36247560449675171582432659541574479654164994, 0, -402750671663057462027029550461938662824055,
  0, 3051141451992859560810829927741959566849, 0, -16764513472488239345114450152428349268, 0,
  69852139468700997271310208968451455, 0, -228274965583990187161144473753109, 0,
  600723593642079439897748615140, 0, -1300267518705799653458330336, 0]

/-- The same coefficients as polynomials in the square, without the factor `x` of the sine. -/
def sinHalf : List Int := [
  1461501637330902918203684832716283019655932542976,
  -243583606221817153033947472119380503275988757163,
  12179180311090857651697373605969025163799437858,
  -289980483597401372659461276332595837233319949, 4027506716630574620270295504619386628240555,
  -36613697423914314729729959132903514802187, 234703188614835350831602302133996889758,
  -1117634231499215956340963343495223285, 4108949380511823368900600527555968,
  -12014471872841588797954972302795, 28605885411527592376083267388, -56533370378513028411231754]

def cosHalf : List Int := [
  1461501637330902918203684832716283019655932542976,
  -730750818665451459101842416358141509827966271488,
  60895901555454288258486868029845125818997189291,
  -2029863385181809608616228934328170860633239643, 36247560449675171582432659541574479654164994,
  -402750671663057462027029550461938662824055, 3051141451992859560810829927741959566849,
  -16764513472488239345114450152428349268, 69852139468700997271310208968451455,
  -228274965583990187161144473753109, 600723593642079439897748615140,
  -1300267518705799653458330336]

/-- The value of the pair for `π/64` in the C function. -/
def turn : Int := 71741293860128498979677086312192694140308291584

/-- The magnitudes of `step k` for `|k| = n`. -/
def stepTable : List (W × W) := [
  (0x00000000#32, 0x00000000#32), (0xbd490fdb#32, 0x30bbbd2e#32), (0xbdc90fdb#32,
  0x313bbd2e#32), (0xbe16cbe4#32, 0x2fccde28#32), (0xbe490fdb#32, 0x31bbbd2e#32),
  (0xbe7b53d1#32, 0xb1955386#32), (0xbe96cbe4#32, 0x304cde28#32), (0xbeafeddf#32,
  0xb21bba78#32), (0xbec90fdb#32, 0x323bbd2e#32), (0xbee231d6#32, 0x3099a69e#32),
  (0xbefb53d1#32, 0xb2155386#32), (0xbf0a3ae6#32, 0xb29eedf0#32), (0xbf16cbe4#32,
  0x30ccde28#32), (0xbf235ce2#32, 0x32b889b5#32), (0xbf2feddf#32, 0xb29bba78#32),
  (0xbf3c7edd#32, 0x31000ad9#32), (0xbf490fdb#32, 0x32bbbd2e#32)]

def exactly (w : W) : Range := (val w * 2^11, 0)

/-- The words of a table entry, with the sign of `n`. -/
def signed (n : Int) (w : W) : W := cond (decide (n < 0)) (fneg w) w

def stepHi (n : Int) : W := signed n (stepTable.getD n.natAbs (0, 0)).1
def stepLo (n : Int) : W := signed n (stepTable.getD n.natAbs (0, 0)).2
def sinHi (n : Int) : W := signed n (ASIF_SIN64_HI.getD n.natAbs 0)
def sinLo (n : Int) : W := signed n (ASIF_SIN64_LO.getD n.natAbs 0)
def cosHi (n : Int) : W := ASIF_COS64_HI.getD n.natAbs 0
def cosLo (n : Int) : W := ASIF_COS64_LO.getD n.natAbs 0

/-- Half the width of a cell. -/
def halfCell : Nat := 35870821154636113010331836403895352135478411264

/-- A bound for the low part of the argument. -/
def lowPart (n : Int) : Nat := (100*n.natAbs+51)*71741293860128498979677086312192694140308291584/(100*2^24)+1

/-! Uniform ranges: `d`, its square, its sine and its cosine, and the error of each stage. -/

def dHi : Range := (0, 1609*2^144)
def dLo : Range := (0, 101*2^124)
def qHi : Range := (0, 159*2^142)
def qLo : Range := (0, 159*2^118)
def sHi : Range := (0, 805*2^145)
def sLo : Range := (0, 101*2^124)
def cHi : Range := (2^160, 5*2^146)
def cLo : Range := (0, 129*2^129)
def squareErr : Range := (0, 119*2^98)
def sinErr : Range := (0, 63*2^104)
def cosErr : Range := (0, 129*2^108)

/-- Errors of the subtraction and of the two combinations, in units of `2^-56`. -/
def addErr (n : Int) : Range := (0, [
  64, 100, 137, 142, 211, 243, 221, 333, 359, 299, 422, 547, 378, 623, 603, 457, 653].getD n.natAbs 0 * 2^104)
def sumErr (n : Int) : Range := (0, [
  114, 373, 584, 907, 1053, 1274, 1693, 1831, 1990, 2243, 2414, 2693, 2867, 2946, 3185, 3552,
  3556].getD n.natAbs 0 * 2^104)
def difErr (n : Int) : Range := (0, [
  4614, 4726, 4725, 4614, 5060, 4646, 4750, 4545, 4796, 4600, 4590, 4185, 4195, 4031, 3998,
  3581, 3556].getD n.natAbs 0 * 2^104)

def T : Nat := 2^90

abbrev v (i : Nat) : Ex := .var i

/-- The sum of registers `i` and `j`. -/
abbrev pair (i j : Nat) : Ex := .add (.var i) (.var j)

noncomputable def addCheck (n : Int) : Bool :=
  analyze T addOps [(n*turn, halfCell), (0, lowPart n), exactly (stepHi n), exactly (stepLo n)]
    [(v 13, dHi), (v 15, dLo),
      (.sub (pair 13 15) (.sub (pair 0 1) (.const (n*turn))), addErr n)]

noncomputable def squareCheck : Bool :=
  analyze T squareOps [dHi, dLo]
    [(v 7, qHi), (v 9, qLo), (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), squareErr)]

noncomputable def sinCheck : Bool :=
  analyze T sinOps [dHi, dLo, qHi, qLo]
    [(v 61, sHi), (v 63, sLo),
      (.sub (pair 61 63) (.mul (pair 0 1) (.poly sinHalf (pair 2 3))), sinErr)]

noncomputable def cosCheck : Bool :=
  analyze T cosOps [qHi, qLo]
    [(v 52, cHi), (v 54, cLo), (.sub (pair 52 54) (.poly cosHalf (pair 0 1)), cosErr)]

/-- `a*x + b*y` in registers 0 to 7. -/
abbrev target : Ex := .add (.mul (pair 0 1) (pair 6 7)) (.mul (pair 2 3) (pair 4 5))

noncomputable def sumCheck (n : Int) : Bool :=
  analyze T combineOps [exactly (sinHi n), exactly (sinLo n), exactly (cosHi n), exactly (cosLo n),
    sHi, sLo, cHi, cLo] [(.sub (pair 33 35) target, sumErr n)]

noncomputable def difCheck (n : Int) : Bool :=
  analyze T combineOps [exactly (cosHi n), exactly (cosLo n), exactly (fneg (sinHi n)),
    exactly (fneg (sinLo n)), sHi, sLo, cHi, cLo] [(.sub (pair 33 35) target, difErr n)]

/-- Variables: `d`, then the errors of the subtraction, square, sine, cosine and combination. -/
def errors (n : Int) (e : Range) : List Range :=
  [(0, dHi.2 + dLo.2), addErr n, squareErr, sinErr, cosErr, e]

abbrev sq : Ex := .add (.mul (v 0) (v 0)) (v 2)
abbrev sinOf : Ex := .add (.mul (v 0) (.poly sinHalf sq)) (v 3)
abbrev cosOf : Ex := .add (.poly cosHalf sq) (v 4)

/-- The argument. -/
abbrev arg (n : Int) : Ex := .sub (.add (.const (n*turn)) (v 0)) (v 1)

abbrev entry (h l : W) : Ex := .const (val h * 2^11 + val l * 2^11)

/-- `2^160 * 27/2^48 * (|n|*π/64 - w + 1/8)`: the smallest bound in the cell. -/
def sinRadius (n : Int) : Nat := 27*(n.natAbs*turn.toNat - halfCell + 2^157)/2^48

noncomputable def sinTotal (n : Int) : Bool :=
  relate T (errors n (sumErr n)) [(.sub (.add (.add (.mul (entry (sinHi n) (sinLo n)) cosOf)
    (.mul (entry (cosHi n) (cosLo n)) sinOf)) (v 5)) (.poly sinCoeffs (arg n)), (0, sinRadius n))]

noncomputable def cosTotal (n : Int) : Bool :=
  relate T (errors n (difErr n)) [(.sub (.add (.sub (.mul (entry (cosHi n) (cosLo n)) cosOf)
    (.mul (entry (sinHi n) (sinLo n)) sinOf)) (v 5)) (.poly cosCoeffs (arg n)), (0, 29*2^112))]

end AsIf.Sincos
