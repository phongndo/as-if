import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 71, 72, 73. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S71

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8665512, 8717185, 8895887, 9060503, 9163031, 9194292, 9284291, 9322009, 9335022, 9351965, 10023779, 10206299, 10546690,
    10705474, 10779445, 10785996, 11345935, 11470548, 12254026, 12471479, 12652937, 12671902, 13007944, 13024640, 13194548,
    13217171, 13633824, 14876779, 15009423, 15104755, 16119899, 16158862, 16206804, 16373697, 16703371]

def sC : List Nat := [8432586, 8680589, 9100609, 9247221, 9394912, 9504784, 9517433, 9522720, 9625490, 9822225, 9824028, 9910909, 10230330,
    10244729, 10940351, 11593162, 11789268, 11920398, 12209684, 12258686, 12300092, 12403944, 12814993, 12918467, 13399947,
    13496423, 13586660, 13744527, 14348674, 14456511, 14946874, 15159833, 15302437, 15641104, 15772403, 15841140, 16166645,
    16604974]

theorem lo : tailF 71 false 10 4447848 36917 sS sC = true := by decide +kernel
theorem a0 : arcF 71 10 80 4447848 36917 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 71 80 640 4078678 36917 3 8 11 sS sC = true := by decide +kernel
theorem a2 : arcF 71 640 5120 17808 36917 4 9 8 sS sC = true := by decide +kernel
theorem a3 : arcF 71 5120 20480 17808 36917 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 71 20480 61440 17808 1301 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 71 61440 102400 17808 1301 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 71 102400 149504 17808 1301 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 71 149504 190464 17808 1301 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 71 190464 231424 17808 1301 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 71 231424 257024 17808 36917 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 71 257024 261504 17808 36917 4 9 8 sS sC = true := by decide +kernel
theorem a11 : arcF 71 261504 262064 4078678 36917 3 8 11 sS sC = true := by decide +kernel
theorem a12 : arcF 71 262064 262134 4447848 36917 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 71 true 10 4447848 36917 sS sC = true := by decide +kernel
theorem ps : skipOk false 71 sS = true := by decide +kernel
theorem pc : skipOk true 71 sC = true := by decide +kernel

end S71

namespace S72

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8432416, 8657543, 8899338, 8978662, 8998642, 9411621, 9617886, 9665762, 9785139, 10109491, 10139755, 10732544,
    11305085, 11392649, 11483377, 11757294, 12705075, 12801145, 12836441, 13287194, 13315429, 13515955, 13574279, 13585678,
    13776733, 14172963, 14368986, 14401016, 14817566, 14834722, 15173921, 15533478, 15657410, 15857263, 15919379, 16058972,
    16342404, 16423056, 16467722, 16471301, 16512051, 16718852]

def sC : List Nat := [9179368, 9299056, 9733414, 9763251, 9836004, 9842667, 9887949, 9969346, 10135700, 10208258, 10365784, 10988423,
    11091172, 11285847, 11510200, 11880257, 12041627, 12080975, 12132797, 12442016, 12448518, 12943193, 12950932, 13110971,
    13135822, 13239650, 13494307, 13593204, 13608085, 13706620, 14050224, 14378659, 14463094, 14928736, 15379566, 15647676,
    15703657, 15833496, 15861153, 16023056, 16345620, 16593618, 16662025]

theorem lo : tailF 72 false 10 2223924 36917 sS sC = true := by decide +kernel
theorem a0 : arcF 72 10 80 2223924 36917 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 72 80 640 2150090 36917 4 7 11 sS sC = true := by decide +kernel
theorem a2 : arcF 72 640 2560 8904 36917 4 8 8 sS sC = true := by decide +kernel
theorem a3 : arcF 72 2560 20480 8904 36917 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 72 20480 61440 8904 1301 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 72 61440 102400 8904 1301 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 72 102400 149504 8904 1301 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 72 149504 190464 8904 1301 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 72 190464 231424 8904 1301 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 72 231424 257024 8904 36917 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 72 257024 261504 8904 36917 4 8 8 sS sC = true := by decide +kernel
theorem a11 : arcF 72 261504 262064 2150090 36917 4 7 11 sS sC = true := by decide +kernel
theorem a12 : arcF 72 262064 262134 2223924 36917 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 72 true 10 2223924 36917 sS sC = true := by decide +kernel
theorem ps : skipOk false 72 sS = true := by decide +kernel
theorem pc : skipOk true 72 sC = true := by decide +kernel

end S72

namespace S73

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8576680, 8785098, 9167702, 9259661, 9294595, 9352394, 9380678, 9564741, 9709042, 10108509, 10355467, 10912933,
    11034874, 11166549, 11738298, 12360054, 12670685, 12841767, 12925132, 12945289, 12966756, 13061097, 13171096, 13243750,
    13391620, 13792504, 13855058, 14181927, 14255258, 14642780, 14981915, 15059528, 15533847, 15661050, 15961205, 16029633,
    16676259]

def sC : List Nat := [8406696, 8938578, 9587189, 9651357, 9855059, 10166309, 10235610, 10287456, 10482705, 10487568, 10652210, 11110002,
    11254076, 11384685, 11642010, 12201680, 12834167, 12931268, 13121403, 13241833, 13614853, 14036905, 14648780, 14895257,
    14902360, 14940686, 14952512, 15012577, 15027463, 15100279, 15698863, 15991458, 16068644, 16366229, 16487782, 16570226,
    16664482]

theorem lo : tailF 73 false 10 1111962 36917 sS sC = true := by decide +kernel
theorem a0 : arcF 73 10 40 1111962 36917 6 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 73 40 160 1111962 36917 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 73 160 1280 1038128 36917 4 7 10 sS sC = true := by decide +kernel
theorem a3 : arcF 73 1280 5120 4452 36917 5 8 7 sS sC = true := by decide +kernel
theorem a4 : arcF 73 5120 20480 4452 36917 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 73 20480 61440 4452 10205 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 73 61440 102400 4452 5753 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 73 102400 149504 4452 5753 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 73 149504 190464 4452 5753 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 73 190464 231424 4452 5753 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 73 231424 257024 4452 36917 7 7 5 sS sC = true := by decide +kernel
theorem a11 : arcF 73 257024 260864 4452 36917 5 8 7 sS sC = true := by decide +kernel
theorem a12 : arcF 73 260864 261984 1038128 36917 4 7 10 sS sC = true := by decide +kernel
theorem a13 : arcF 73 261984 262104 1111962 36917 5 5 12 sS sC = true := by decide +kernel
theorem a14 : arcF 73 262104 262134 1111962 36917 6 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 73 true 10 1111962 36917 sS sC = true := by decide +kernel
theorem ps : skipOk false 73 sS = true := by decide +kernel
theorem pc : skipOk true 73 sC = true := by decide +kernel

end S73
end AsIf.Sinf
