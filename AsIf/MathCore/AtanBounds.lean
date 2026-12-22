import AsIf.MathCore.AtanOps
import AsIf.MathCore.SincosCells

/-!
Kernel computations for the stages of the arctangent core. All numbers are in units of `2^-160`.
`n` is the table index, between 0 and 8. For `n = 0` the argument lies in a binade
`[2^-i, 2^(1-i)]`, and the errors are relative.
-/

set_option Elab.async false

namespace AsIf.Atan
open MathCore Stage Program EFT.Lane Sincos

/-- `(-1)^i/(2*i+1)`: the arctangent of `u` is `u` times this polynomial in `u^2`. -/
def atanHalf : List Int := [
  1461501637330902918203684832716283019655932542976,
  -487167212443634306067894944238761006551977514325,
  292300327466180583640736966543256603931186508595,
  -208785948190128988314812118959469002807990363282,
  162389070814544768689298314746253668850659171442,
  -132863785211900265291244075701480274514175685725,
  112423202871607916784898833285867924588917887921,
  -97433442488726861213578988847752201310395502865,
  85970684548876642247275578395075471744466620175,
  -76921138806889627273878149090330685245049081209,
  69595316063376329438270706319823000935996787761,
  -63543549449169692095812384031142739985040545347]

/-- Smaller terms are dropped. -/
def cut : Nat := 2^98
def cut2 : Nat := 2^94

/-! ### The series for table indices from 1 on: `u`, its square, and the results. -/

def uHi : Range := (0, 91344549231468886469703475035963708989792845824)
def uLo : Range := (0, 2^133)
def qHi : Range := (0, 257*2^144)
def qLo : Range := (0, 257*2^120)
def aHi : Range := (0, 257*2^148)
def aLo : Range := (0, 257*2^124)
def qErr : Range := (0, 321*2^100)
def aErr : Range := (0, 396*2^103)
/-- The error of the series against the polynomial of the exact `u`. -/
def sErr : Range := (0, 397*2^103)

abbrev ofSquare (e : Ex) : Ex := .mul (v 0) (.poly atanHalf e)
/-- Variables: `u`, then the errors of its square and of the series. -/
abbrev seriesError : Ex := .sub (.add (ofSquare (.add (.mul (v 0) (v 0)) (v 1))) (v 2)) (ofSquare (.mul (v 0) (v 0)))

noncomputable def squareCheck : Bool :=
  analyze cut2 squareOps [uHi, uLo]
    [(v 7, qHi), (v 9, qLo), (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), qErr)]
noncomputable def seriesCheck : Bool :=
  analyze cut seriesOps [uHi, uLo, qHi, qLo]
    [(v 87, aHi), (v 89, aLo), (.sub (pair 87 89) (.mul (pair 0 1) (.poly atanHalf (pair 2 3))), aErr)]
noncomputable def seriesTotal : Bool := relate cut [(0, uHi.2 + uLo.2), qErr, aErr] [(seriesError, sErr)]

/-! ### The series in one binade. -/

def nHi (i : Nat) : Range := near 1 i 1 159
def nLo (i : Nat) : Range := lin i 260 129
def nqHi (i : Nat) : Range := quad i 257 154
def nqLo (i : Nat) : Range := quad i 257 130
def nqErr (i : Nat) : Range := quad i 388 109
def naHi (i : Nat) : Range := near 1 i 258 151
def naLo (i : Nat) : Range := lin i 257 129
def naErr (i : Nat) : Range := lin i 325 108
def nsErr (i : Nat) : Range := lin i 326 108

noncomputable def nearSquare (i : Nat) : Bool :=
  analyze (tiny2 i) squareOps [nHi i, nLo i]
    [(v 7, nqHi i), (v 9, nqLo i), (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), nqErr i)]
/-- Registers 83 and 86 are the operands of the last normalization. -/
noncomputable def nearSeries (i : Nat) : Bool :=
  analyze (tiny i) seriesOps [nHi i, nLo i, nqHi i, nqLo i]
    [(v 87, naHi i), (v 89, naLo i),
      (.sub (pair 87 89) (.mul (pair 0 1) (.poly atanHalf (pair 2 3))), naErr i),
      (v 83, near 1 i 258 151), (v 86, lin i 257 129)]
noncomputable def nearTotal (i : Nat) : Bool :=
  relate (tiny i) [((nHi i).1, (nHi i).2 + (nLo i).2), nqErr i, naErr i] [(seriesError, nsErr i)]
noncomputable def nearCheck (i : Nat) : Bool := nearSquare i && nearSeries i && nearTotal i

/-! ### Each table index. The argument lies in a cell around `n/8`. -/

def row (n : Nat) (l : List (Nat × Nat)) : Nat := let p := l.getD n (0, 0); p.1*2^p.2

def center (n : Nat) : Int := (n*2^157 : Nat)
def cell (n : Nat) : Range := (center n, 2^156 + 2^136)
/-- The low word of the argument. -/
def tLo (n : Nat) : Nat := row n [
  (0, 0), (391, 125), (326, 126), (456, 126), (293, 127), (358, 127), (423, 127), (488, 127),
  (261, 128)]
/-- The numerator: its words and its error. -/
def mHi (n : Nat) : Nat := row n [
  (0, 0), (257, 148), (257, 148), (257, 148), (257, 148), (257, 148), (257, 148), (257, 148),
  (257, 148)]
def mLo (n : Nat) : Nat := row n [
  (0, 0), (257, 124), (257, 124), (257, 124), (257, 124), (257, 124), (257, 124), (257, 124),
  (257, 124)]
def mErr (n : Nat) : Nat := row n [
  (0, 0), (324, 103), (455, 103), (293, 104), (358, 104), (423, 104), (488, 104), (277, 105),
  (294, 105)]
/-- The denominator: its words, its error, and the operands of the last normalization. -/
def dHi (n : Nat) : Nat := row n [
  (0, 0), (257, 145), (257, 146), (385, 146), (257, 147), (321, 147), (385, 147), (449, 147),
  (257, 148)]
def dLo (n : Nat) : Nat := row n [
  (0, 0), (263, 128), (277, 128), (299, 128), (329, 128), (367, 128), (413, 128), (467, 128),
  (265, 129)]
def dErr (n : Nat) : Nat := row n [
  (0, 0), (276, 106), (322, 106), (393, 106), (491, 106), (308, 107), (383, 107), (471, 107),
  (284, 108)]
def dBig (n : Nat) : Nat := row n [
  (0, 0), (257, 145), (257, 146), (385, 146), (257, 147), (321, 147), (385, 147), (449, 147),
  (257, 148)]
def dSmall (n : Nat) : Nat := row n [
  (0, 0), (269, 128), (297, 128), (341, 128), (401, 128), (477, 128), (285, 129), (339, 129),
  (401, 129)]
/-- The error of the quotient. -/
def uErr (n : Nat) : Nat := row n [
  (0, 0), (339, 105), (363, 105), (378, 105), (383, 105), (381, 105), (374, 105), (363, 105),
  (342, 105)]
/-- The result: its words, the error of the last sum, and the operands of its last normalization. -/
def oHi (n : Nat) : Nat := row n [
  (259, 148), (258, 148), (258, 148), (258, 148), (258, 148), (258, 148), (258, 148),
  (258, 148), (258, 148)]
def oLo (n : Nat) : Nat := row n [
  (390, 125), (384, 125), (316, 126), (432, 126), (270, 127), (319, 127), (362, 127),
  (401, 127), (435, 127)]
def oErr (n : Nat) : Nat := row n [
  (0, 0), (426, 104), (345, 105), (456, 105), (289, 106), (374, 106), (383, 106), (431, 106),
  (490, 106)]
def oBig (n : Nat) : Nat := row n [
  (0, 0), (258, 148), (258, 148), (258, 148), (258, 148), (258, 148), (258, 148), (258, 148),
  (258, 148)]
def oSmall (n : Nat) : Nat := row n [
  (0, 0), (384, 125), (316, 126), (432, 126), (270, 127), (319, 127), (362, 127), (401, 127),
  (435, 127)]
/-- The same for `π/2` minus the result. -/
def fHi (n : Nat) : Nat := row n [
  (260, 148), (259, 148), (259, 148), (259, 148), (259, 148), (259, 148), (259, 148),
  (259, 148), (259, 148)]
def fLo (n : Nat) : Nat := row n [
  (419, 128), (387, 128), (356, 128), (327, 128), (300, 128), (276, 128), (508, 127),
  (469, 127), (435, 127)]
def fErr (n : Nat) : Nat := row n [
  (478, 107), (446, 107), (423, 107), (401, 107), (381, 107), (363, 107), (346, 107),
  (332, 107), (319, 107)]
def fBig (n : Nat) : Nat := row n [
  (260, 148), (259, 148), (259, 148), (259, 148), (259, 148), (259, 148), (259, 148),
  (259, 148), (259, 148)]
def fSmall (n : Nat) : Nat := row n [
  (419, 128), (387, 128), (356, 128), (327, 128), (300, 128), (276, 128), (508, 127),
  (469, 127), (435, 127)]

def hiWord (n : Nat) : W := ASIF_ATAN8_HI.getD n 0
def loWord (n : Nat) : W := ASIF_ATAN8_LO.getD n 0
def halfHi : W := 0x3fc90fdb#32
def halfLo : W := 0xb33bbd2e#32

noncomputable def numCheck (n : Nat) : Bool :=
  analyze cut numOps [cell n, (0, tLo n), (-center n, 0)]
    [(v 6, (0, mHi n)), (v 8, (0, mLo n)), (.sub (pair 6 8) (.add (pair 0 1) (v 2)), (0, mErr n))]
def denCenter (n : Nat) : Int := (2^160 + n*n*2^154 : Nat)
noncomputable def denCheck (n : Nat) : Bool :=
  analyze cut denOps [cell n, (0, tLo n), (center n, 0)]
    [(v 14, (denCenter n, dHi n)), (v 16, (0, dLo n)),
      (.sub (pair 14 16) (.add (.const (2^160)) (.mul (pair 0 1) (v 2))), (0, dErr n)),
      (v 11, (denCenter n, dBig n)), (v 13, (0, dSmall n))]
noncomputable def addCheck (n : Nat) : Bool :=
  analyze cut addOps [exactly (hiWord n), exactly (loWord n), aHi, aLo]
    [(v 13, (val (hiWord n) * 2^11, oHi n)), (v 15, (0, oLo n)),
      (.sub (pair 13 15) (.add (pair 0 1) (pair 2 3)), (0, oErr n)),
      (v 9, (val (hiWord n) * 2^11, oBig n)), (v 12, (0, oSmall n))]
def halfCenter (n : Nat) : Int := val halfHi * 2^11 - val (hiWord n) * 2^11
noncomputable def flipCheck (n : Nat) : Bool :=
  analyze cut addOps [exactly halfHi, exactly halfLo, (-(val (hiWord n) * 2^11), oHi n), (0, oLo n)]
    [(v 13, (halfCenter n, fHi n)), (v 15, (0, fLo n)),
      (.sub (pair 13 15) (.add (pair 0 1) (pair 2 3)), (0, fErr n)),
      (v 9, (halfCenter n, fBig n)), (v 12, (0, fSmall n))]

/-- Sizes that need no analysis: the low word is at most `260/2^32` of the high word, and the
operands of the normalizations are in order. -/
def sizes (n : Nat) : Bool :=
  Nat.ble (260*min (n*2^157 + 2^156 + 2^136) (2^160+2^140)) (tLo n*2^32) &&
  Nat.blt (dBig n + dSmall n) (denCenter n).natAbs && Nat.blt (oBig n + oSmall n) (val (hiWord n) * 2^11).natAbs &&
  Nat.ble (2^160 + dHi n) (denCenter n).natAbs && Nat.ble (mLo n*2^15) (mHi n) && Nat.ble (2^140) (mHi n) &&
  Nat.ble (mHi n) (2^160)

theorem size_check : (List.range' 1 8).all sizes = true := by decide +kernel

theorem square_check : squareCheck = true := by decide +kernel
theorem series_check : seriesCheck = true := by decide +kernel
theorem series_total : seriesTotal = true := by decide +kernel

theorem num_check : (List.range' 1 8).all numCheck = true := by decide +kernel
theorem den_check : (List.range' 1 8).all denCheck = true := by decide +kernel
theorem add_check : (List.range' 1 8).all addCheck = true := by decide +kernel
theorem flip_check : (List.range 9).all flipCheck = true := by decide +kernel
theorem flip_order : ((List.range 9).all fun n => Nat.blt (fBig n + fSmall n) (halfCenter n).natAbs) = true := by
  decide +kernel

theorem near_0 : (List.range' 5 9).all nearCheck = true := by decide +kernel
theorem near_1 : (List.range' 14 9).all nearCheck = true := by decide +kernel
theorem near_2 : (List.range' 23 9).all nearCheck = true := by decide +kernel
theorem near_3 : (List.range' 32 9).all nearCheck = true := by decide +kernel

theorem near_check {i : Nat} (h : 5 ≤ i) (h' : i ≤ 40) : nearCheck i = true := by
  have a0 := List.all_eq_true.mp near_0 i
  have a1 := List.all_eq_true.mp near_1 i
  have a2 := List.all_eq_true.mp near_2 i
  have a3 := List.all_eq_true.mp near_3 i
  simp only [List.mem_range'_1] at a0 a1 a2 a3
  by_cases h0 : i < 14
  · exact a0 (by omega)
  by_cases h1 : i < 23
  · exact a1 (by omega)
  by_cases h2 : i < 32
  · exact a2 (by omega)
  · exact a3 (by omega)

end AsIf.Atan
