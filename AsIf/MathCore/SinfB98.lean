import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 98, 99, 100. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S98

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8394093, 8422130, 8422667, 8629457, 8664393, 8677528, 9050124, 10474972, 11215413, 11262555, 11295342, 11708902,
    11729432, 11935718, 12152034, 12198828, 12213913, 12239311, 12340154, 12386046, 12666557, 12987844, 13228449, 13481994,
    13771023, 13927017, 14067181, 14500490, 14572139, 14939121, 15304518, 15417677, 15708287, 15831619, 15841018, 15948704,
    16047881, 16184492, 16244922, 16542924]

def sC : List Nat := [8740987, 9024758, 9799204, 10467501, 10674490, 11053187, 12000267, 12348735, 12362618, 12887595, 13054699, 13136656,
    13385431, 13408248, 13661751, 13677293, 13863218, 13915403, 13953144, 14002600, 14169646, 14721919, 14973266, 15370018,
    15491595, 15556457, 16023931, 16434981, 16609604]

theorem lo : tailF 98 false 10 402671 321205 sS sC = true := by decide +kernel
theorem a0 : arcF 98 10 40 1126547 2976970 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 98 40 320 1126547 723876 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 98 320 1280 81466 321205 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 98 1280 5120 81466 76807 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 98 5120 30720 4659 72148 8 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 98 30720 71680 4659 2263 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 98 71680 112640 4659 2263 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 98 112640 159744 4659 2263 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 98 159744 200704 4659 2263 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 98 200704 241664 4659 2263 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 98 241664 259584 4659 76807 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 98 259584 261824 81466 321205 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 98 261824 262104 1126547 723876 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 98 262104 262134 1126547 2976970 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 98 true 10 402671 321205 sS sC = true := by decide +kernel
theorem ps : skipOk false 98 sS = true := by decide +kernel
theorem pc : skipOk true 98 sC = true := by decide +kernel

end S98

namespace S99

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8487169, 8908284, 8934646, 9029950, 9120672, 10115934, 10152131, 10302914, 10311442, 10424507, 10432034, 10791414,
    11098155, 11456509, 12623616, 12656446, 12779166, 13430431, 13500528, 13696342, 14575158, 14599118, 14709530, 14802287,
    14986176, 15137775, 15184611, 15621553, 15654420, 15676922, 15684404, 15731621, 15964957, 16016413, 16349581, 16504504]

def sC : List Nat := [8767516, 8919074, 9875343, 10005886, 10327188, 10338502, 10734615, 11053165, 11352930, 11671549, 11726638, 11729037,
    11921445, 12129051, 12496666, 12643357, 12805003, 13133281, 13494655, 13508510, 13619335, 13684689, 13982762, 14141100,
    14471023, 14487830, 14601358, 14725068, 14902332, 15039298, 15210690, 15380865, 15568168, 15723248]

theorem lo : tailF 99 false 10 40733 36074 sS sC = true := by decide +kernel
theorem a0 : arcF 99 10 80 5592002 1488485 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 99 80 640 1126547 361938 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 99 640 2560 40733 280472 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 99 2560 30720 40733 36074 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 99 30720 61440 4659 3461 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 99 61440 102400 4659 3461 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 99 102400 149504 4659 3461 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 99 149504 190464 4659 3461 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 99 190464 231424 4659 3461 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 99 231424 259584 40733 36074 8 5 6 sS sC = true := by decide +kernel
theorem a10 : arcF 99 259584 261504 40733 280472 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 99 261504 262064 1126547 361938 5 6 11 sS sC = true := by decide +kernel
theorem a12 : arcF 99 262064 262134 5592002 1488485 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 99 true 10 40733 36074 sS sC = true := by decide +kernel
theorem ps : skipOk false 99 sS = true := by decide +kernel
theorem pc : skipOk true 99 sC = true := by decide +kernel

end S99

namespace S100

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8659263, 9236309, 9475615, 9719316, 9797024, 9900823, 10080657, 10144111, 10190921, 10213737, 11049927, 11360411,
    11498887, 11536310, 11608764, 11715235, 11722873, 11850600, 12542330, 12554960, 12705803, 13146678, 13288344, 13307885,
    13342390, 13410432, 13693817, 13962368, 14128010, 14272984, 14444906, 15038693, 15048085, 15331327, 15367815, 15416783,
    15445326, 15524346, 15578526, 15797488, 16113824, 16211858, 16578291]

def sC : List Nat := [8459674, 8485343, 9228093, 9506923, 9586130, 9658545, 9820784, 9978144, 10268474, 10409910, 10558274, 10583095,
    10657508, 10835433, 10943303, 11083237, 11364900, 11521354, 11611258, 11688971, 11736290, 11938257, 12277458, 12341425,
    12421583, 12689028, 12708015, 13150535, 13210903, 13308315, 13499993, 13596071, 13632413, 13763786, 13801065, 13842838,
    14262793, 14359804, 14820020, 14899888, 15678889, 16051194, 16114918, 16489077]

theorem lo : tailF 100 false 10 1307516 180969 sS sC = true := by decide +kernel
theorem a0 : arcF 100 10 80 4284486 1488485 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 100 80 640 1307516 180969 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 100 640 2560 40733 180969 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 100 2560 30720 40733 18037 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 100 30720 71680 4659 18037 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 100 71680 112640 4659 18037 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 100 112640 149504 4659 18037 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 100 149504 190464 4659 18037 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 100 190464 231424 4659 18037 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 100 231424 259584 40733 18037 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 100 259584 261504 40733 180969 6 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 100 261504 262064 1307516 180969 5 6 11 sS sC = true := by decide +kernel
theorem a12 : arcF 100 262064 262134 4284486 1488485 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 100 true 10 1307516 180969 sS sC = true := by decide +kernel
theorem ps : skipOk false 100 sS = true := by decide +kernel
theorem pc : skipOk true 100 sC = true := by decide +kernel

end S100
end AsIf.Sinf
