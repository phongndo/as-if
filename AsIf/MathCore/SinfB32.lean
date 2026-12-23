import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 32, 33, 34. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S32

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8597088, 8861782, 8928363, 9711503, 9860404, 10227695, 10461244, 10517919, 10763898, 10895040, 11109369, 11617708,
    11895257, 11923026, 12610388, 12656899, 12723806, 12755696, 13087719, 13090922, 13100916, 13352037, 13398899, 13580725,
    14068166, 14143253, 14355975, 14476425, 14704447, 14836980, 14876220, 14954434, 15717260, 15822015, 15850448, 16070034,
    16216235, 16449203, 16522780, 16692161]

def sC : List Nat := [8467765, 8506180, 8542107, 8826862, 8872773, 8882188, 9368504, 9391068, 9736664, 9789113, 9950104, 10028188, 10060615,
    10340793, 10378998, 10635984, 10901495, 11279735, 11404437, 12435693, 12522327, 12823524, 12939041, 13195595, 13407841,
    13613270, 13864789, 14049563, 14122946, 14390918, 14876377, 15389787, 15430176, 15973994, 15985528, 16224246, 16276525,
    16451933]

theorem lo : tailF 32 false 10 625378 520675 sS sC = true := by decide +kernel
theorem a0 : arcF 32 10 80 625378 4272943 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 32 80 640 625378 520675 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 32 640 5120 104703 101863 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 32 5120 20480 2840 101863 8 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 32 20480 61440 2840 2463 9 5 3 sS sC = true := by decide +kernel
theorem a5 : arcF 32 61440 102400 2840 2463 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 32 102400 149504 2840 2463 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 32 149504 190464 2840 2463 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 32 190464 231424 2840 2463 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 32 231424 257024 2840 84823 8 5 5 sS sC = true := by decide +kernel
theorem a10 : arcF 32 257024 261504 104703 101863 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 32 261504 262064 625378 520675 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 32 262064 262134 625378 4272943 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 32 true 10 625378 520675 sS sC = true := by decide +kernel
theorem ps : skipOk false 32 sS = true := by decide +kernel
theorem pc : skipOk true 32 sC = true := by decide +kernel

end S32

namespace S33

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8520067, 8593511, 8740297, 9054413, 9134824, 9324864, 9369725, 10113629, 10297648, 10356793, 10569838, 10679937,
    10924545, 11030912, 11097990, 11290598, 11309193, 11994714, 12025650, 12075071, 12075268, 12121407, 12565629, 13546139,
    13911592, 13939268, 14048830, 14299938, 14316394, 14561024, 14574064, 14932164, 15648304, 15906318, 16095334]

def sC : List Nat := [8477450, 8510628, 8925497, 9000495, 9026157, 9107432, 9506472, 10391198, 10830762, 10872581, 11139390, 11373786,
    11532332, 11770646, 11806326, 11961765, 12044880, 12089157, 12096801, 12502816, 12623131, 12694395, 12787515, 12823825,
    13253584, 13318000, 13347586, 13501271, 13643930, 13742387, 14131835, 14560589, 14685129, 15254940, 15285940, 15646097,
    15866708, 15879478, 16130262, 16156143, 16171698, 16191013, 16436480, 16608088, 16744594]

theorem lo : tailF 33 false 10 312689 207986 sS sC = true := by decide +kernel
theorem a0 : arcF 33 10 40 312689 4272943 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 33 40 160 312689 520675 6 3 12 sS sC = true := by decide +kernel
theorem a2 : arcF 33 160 2560 312689 207986 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 33 2560 20480 1420 103283 7 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 33 20480 61440 1420 33703 10 4 3 sS sC = true := by decide +kernel
theorem a5 : arcF 33 61440 102400 1420 12403 10 4 3 sS sC = true := by decide +kernel
theorem a6 : arcF 33 102400 149504 1420 12403 10 4 3 sS sC = true := by decide +kernel
theorem a7 : arcF 33 149504 190464 1420 12403 10 4 3 sS sC = true := by decide +kernel
theorem a8 : arcF 33 190464 231424 1420 12403 10 4 3 sS sC = true := by decide +kernel
theorem a9 : arcF 33 231424 251904 1420 103283 9 5 4 sS sC = true := by decide +kernel
theorem a10 : arcF 33 251904 259584 1420 103283 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 33 259584 261984 312689 207986 6 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 33 261984 262104 312689 520675 6 3 12 sS sC = true := by decide +kernel
theorem a13 : arcF 33 262104 262134 312689 4272943 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 33 true 10 312689 207986 sS sC = true := by decide +kernel
theorem ps : skipOk false 33 sS = true := by decide +kernel
theorem pc : skipOk true 33 sC = true := by decide +kernel

end S33

namespace S34

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8424537, 8554011, 8670740, 8731985, 8786507, 8814128, 9026530, 9043626, 9180576, 9290631, 9676655, 9840372, 9992499,
    10214853, 10289198, 10792814, 10856342, 10932159, 10953791, 11757071, 11858428, 12334842, 12637388, 12688871, 13042205,
    13290155, 13518540, 13846730, 14189623, 14227409, 14344901, 14521135, 14869768, 15023261, 15202515, 15475806, 15554533,
    15590139, 15692180, 15856362, 15917141, 16194841, 16632573]

def sC : List Nat := [8654349, 8665741, 8691172, 8718633, 8891677, 9037733, 9086287, 9191358, 9755324, 9871643, 9948300, 10458384, 10459145,
    10782561, 11197125, 11724199, 12046212, 12205499, 12613045, 12898658, 12972238, 14193023, 14394326, 14412843, 14668794,
    14841698, 14859881, 15087093, 15192762, 15257520, 15312974, 15366997, 15387248, 16088306, 16207442, 16275583, 16321473,
    16340996]

theorem lo : tailF 34 false 10 312689 103993 sS sC = true := by decide +kernel
theorem a0 : arcF 34 10 40 2292816 4272943 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 34 40 160 312689 1980127 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 34 160 1280 312689 103993 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 34 1280 10240 710 103993 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 34 10240 40960 710 103993 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 34 40960 81920 710 103993 10 4 4 sS sC = true := by decide +kernel
theorem a6 : arcF 34 81920 122880 710 103993 10 4 4 sS sC = true := by decide +kernel
theorem a7 : arcF 34 122880 159744 710 103993 10 4 4 sS sC = true := by decide +kernel
theorem a8 : arcF 34 159744 200704 710 103993 10 4 4 sS sC = true := by decide +kernel
theorem a9 : arcF 34 200704 241664 710 103993 10 4 4 sS sC = true := by decide +kernel
theorem a10 : arcF 34 241664 251904 710 103993 9 5 4 sS sC = true := by decide +kernel
theorem a11 : arcF 34 251904 260864 710 103993 6 7 7 sS sC = true := by decide +kernel
theorem a12 : arcF 34 260864 261984 312689 103993 6 5 10 sS sC = true := by decide +kernel
theorem a13 : arcF 34 261984 262104 312689 1980127 6 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 34 262104 262134 2292816 4272943 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 34 true 10 312689 103993 sS sC = true := by decide +kernel
theorem ps : skipOk false 34 sS = true := by decide +kernel
theorem pc : skipOk true 34 sC = true := by decide +kernel

end S34
end AsIf.Sinf
