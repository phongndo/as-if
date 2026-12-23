import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 131, 132, 133. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S131

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8660961, 8669603, 9006189, 9331157, 10387496, 10740365, 11430492, 11691171, 11998717, 12268394, 12381671, 12905955,
    12917558, 13320835, 13400523, 13745273, 13799299, 13944358, 13961527, 14158414, 14455951, 14815330, 14849410, 14887691,
    15067263, 15123382, 15167499, 15872894, 16196071, 16631405, 16773137]

def sC : List Nat := [8579676, 8660374, 8745181, 8873137, 9240178, 9731280, 9863360, 9934340, 9970752, 9990839, 10354377, 10469766, 10624847,
    10679002, 10886624, 11194478, 11754604, 11789759, 12450083, 12619094, 12777859, 13154038, 13193760, 13504680, 13745835,
    13835375, 14285843, 14522145, 14713911, 14727894, 15500212, 15591530, 15653661, 16019031, 16581195, 16744097]

theorem lo : tailF 131 false 10 37427 11859 sS sC = true := by decide +kernel
theorem a0 : arcF 131 10 80 797826 3153877 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 131 80 320 37427 760399 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 131 320 1280 37427 535837 7 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 131 1280 20480 37427 11859 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 131 20480 40960 1850 11859 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 131 40960 81920 1850 11859 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 131 81920 122880 1850 11859 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 131 122880 159744 1850 11859 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 131 159744 200704 1850 11859 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 131 200704 241664 1850 11859 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 131 241664 260864 37427 11859 8 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 131 260864 261824 37427 535837 7 4 9 sS sC = true := by decide +kernel
theorem a12 : arcF 131 261824 262064 37427 760399 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 131 262064 262134 797826 3153877 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 131 true 10 37427 11859 sS sC = true := by decide +kernel
theorem ps : skipOk false 131 sS = true := by decide +kernel
theorem pc : skipOk true 131 sC = true := by decide +kernel

end S131

namespace S132

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8580870, 9141937, 9217681, 9226540, 9289104, 9492748, 10046692, 10234288, 10283481, 10650584, 10769344, 10854076,
    10894719, 10910144, 11206241, 11406076, 11590945, 11728348, 11835806, 11935170, 12302152, 12340462, 12604559, 13092134,
    13268585, 13459275, 13548765, 13677399, 13825553, 13972097, 14261960, 14492597, 14630753, 14733600, 14786581, 14873664,
    14909115, 14910607, 15039088, 16142738, 16181288, 16214385]

def sC : List Nat := [8463302, 8568586, 8710046, 8866317, 9257903, 9266649, 9368610, 9666089, 9772846, 9816908, 10281116, 10499241, 10522869,
    10675023, 10739285, 11273032, 11486815, 11554376, 11583165, 12045993, 12741927, 12812472, 12917972, 12993763, 13280419,
    13493010, 13757897, 13855590, 13897120, 13912170, 14337815, 14409359, 14414823, 14734778, 14759937, 14859941, 14884525,
    15074668, 15251184, 15298364, 15397095, 15479265, 15763633, 15780622, 15819149, 16002711, 16144217, 16218414, 16220540,
    16237063, 16385152, 16620903]

theorem lo : tailF 132 false 10 398913 361486 sS sC = true := by decide +kernel
theorem a0 : arcF 132 10 40 398913 3153877 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 132 40 160 398913 1957138 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 132 160 1280 398913 361486 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 132 1280 10240 37427 24643 7 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 132 10240 30720 12784 24643 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 132 30720 71680 12784 11859 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 132 71680 112640 12784 11859 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 132 112640 159744 12784 11859 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 132 159744 200704 12784 11859 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 132 200704 241664 12784 11859 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 132 241664 260864 37427 24643 7 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 132 260864 261984 398913 361486 6 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 132 261984 262104 398913 1957138 6 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 132 262104 262134 398913 3153877 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 132 true 10 398913 361486 sS sC = true := by decide +kernel
theorem ps : skipOk false 132 sS = true := by decide +kernel
theorem pc : skipOk true 132 sC = true := by decide +kernel

end S132

namespace S133

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9257764, 9393904, 9701391, 9890321, 10351347, 10514368, 10730082, 10750019, 11046364, 11119699, 11125802, 11441738,
    11626572, 11733653, 11815251, 12383313, 12785250, 12792542, 12909532, 13068973, 13279035, 13291483, 13423563, 13652266,
    13927984, 14119785, 14450680, 14510978, 14549071, 14894680, 14932044, 15163343, 15184804, 15284577, 16517334, 16651275,
    16746618]

def sC : List Nat := [8408309, 8650014, 8713951, 8715640, 8838171, 10656248, 10691825, 10758663, 10899478, 10904388, 11721737, 11874149,
    12596066, 12618348, 12833251, 12938830, 13184829, 13298095, 13952905, 13978457, 14000963, 14293884, 14976030, 15314462,
    15550448, 15717420, 16118436, 16426031]

theorem lo : tailF 133 false 10 398913 180743 sS sC = true := by decide +kernel
theorem a0 : arcF 133 10 40 4930272 3153877 6 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 133 40 160 398913 978569 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 133 160 1280 398913 180743 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 133 1280 10240 37427 143316 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 133 10240 40960 6392 31035 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 133 40960 81920 6392 5467 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 133 81920 122880 6392 5467 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 133 122880 169984 6392 5467 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 133 169984 210944 6392 5467 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 133 210944 251904 6392 31035 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 133 251904 260864 37427 143316 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 133 260864 261984 398913 180743 6 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 133 261984 262104 398913 978569 5 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 133 262104 262134 4930272 3153877 6 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 133 true 10 398913 180743 sS sC = true := by decide +kernel
theorem ps : skipOk false 133 sS = true := by decide +kernel
theorem pc : skipOk true 133 sC = true := by decide +kernel

end S133
end AsIf.Sinf
