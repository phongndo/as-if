import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 59, 60, 61. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S59

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8521048, 8573831, 8595643, 8793071, 8896769, 8987814, 9143022, 9249745, 9565654, 9649120, 9775376, 10086336, 10282485,
    10545362, 10590292, 10687225, 11044204, 11458689, 11937660, 12045521, 12056519, 12222954, 12541845, 12833926, 13126930,
    13370614, 13444607, 13564920, 13644575, 13736199, 14465871, 14536041, 14776491, 14780954, 15326971, 15719922, 15997583,
    16063022, 16071781, 16136797, 16451996, 16679061, 16692893, 16767987]

def sC : List Nat := [8775039, 8796623, 8935435, 8969533, 9116260, 9179154, 9541299, 9598710, 9684091, 10043913, 10313918, 10522459,
    10633303, 11126214, 11293262, 11373036, 11489600, 11690577, 11825100, 12042144, 12228206, 12528743, 13200801, 13276121,
    13432542, 14009520, 14084799, 15330649, 15340467, 15366275, 15379632, 15426961, 16108200, 16244166, 16391317, 16766258]

theorem lo : tailF 59 false 10 89289 36235 sS sC = true := by decide +kernel
theorem a0 : arcF 59 10 80 5237010 571969 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 59 80 640 89289 571969 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 59 640 1280 89289 36235 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 59 1280 20480 89289 36235 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 59 20480 61440 14222 2597 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 59 61440 102400 14222 2597 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 59 102400 149504 14222 2597 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 59 149504 190464 14222 2597 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 59 190464 231424 14222 2597 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 59 231424 251904 16819 2597 7 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 59 251904 260864 89289 36235 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 59 260864 261504 89289 36235 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 59 261504 262064 89289 571969 5 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 59 262064 262134 5237010 571969 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 59 true 10 89289 36235 sS sC = true := by decide +kernel
theorem ps : skipOk false 59 sS = true := by decide +kernel
theorem pc : skipOk true 59 sC = true := by decide +kernel

end S59

namespace S60

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8436257, 8864346, 9181933, 9444689, 9567373, 9655830, 9667019, 10019149, 10490618, 10709173, 11008091, 11027877,
    11549268, 12137460, 12143188, 12256601, 12642430, 12729409, 13291170, 13593564, 13769338, 13849707, 14111760, 14245846,
    14493581, 14804752, 14905340, 15140830, 15808704, 15944389, 16596588]

def sC : List Nat := [8492747, 8607901, 9052922, 9055619, 9276427, 9404267, 10015171, 10305081, 10384746, 10481638, 10615431, 10992355,
    11125283, 11349294, 11884508, 12031587, 12656133, 13291119, 13328254, 13443648, 13906350, 14057358, 14061635, 14441947,
    14569611, 15188879, 16680165]

theorem lo : tailF 60 false 10 330629 241340 sS sC = true := by decide +kernel
theorem a0 : arcF 60 10 40 2618505 571969 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 60 40 320 330629 571969 4 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 60 320 2560 89289 241340 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 60 2560 10240 26527 62762 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 60 10240 40960 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 60 40960 81920 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 60 81920 122880 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 60 122880 169984 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 60 169984 210944 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 60 210944 251904 26527 9708 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 60 251904 259584 26527 62762 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 60 259584 261824 89289 241340 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 60 261824 262104 330629 571969 4 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 60 262104 262134 2618505 571969 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 60 true 10 330629 241340 sS sC = true := by decide +kernel
theorem ps : skipOk false 60 sS = true := by decide +kernel
theorem pc : skipOk true 60 sC = true := by decide +kernel

end S60

namespace S61

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8486376, 8550353, 8795579, 8831621, 9610629, 9736274, 10623046, 10881474, 11027441, 11450868, 11582438, 12261298,
    12567167, 12605654, 12843849, 13427884, 13442884, 13614053, 13854804, 14271676, 15191809, 15250264, 15363828, 15422618,
    15559771, 16064064, 16414282, 16510451, 16770072]

def sC : List Nat := [8475485, 8539065, 8558604, 9033548, 9131938, 9135548, 9264966, 9294914, 9338114, 9706934, 9929173, 9965012, 9991893,
    10465767, 10490676, 10579733, 10630735, 10868149, 11587522, 11799208, 12241986, 12371613, 12427429, 12474067, 12562783,
    12755111, 12908574, 13032209, 13076431, 13116314, 13518838, 13524078, 13538801, 13803032, 14097369, 14182997, 14261206,
    14843690, 14937108, 14945686, 15033727, 15153800, 15660654, 16236147, 16297832, 16335224, 16387652, 16415316, 16626756,
    16758103]

theorem lo : tailF 61 false 10 451299 120670 sS sC = true := by decide +kernel
theorem a0 : arcF 61 10 40 2618505 1595237 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 61 40 320 1023268 571969 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 61 320 1280 209959 120670 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 61 1280 10240 89289 31381 6 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 61 10240 40960 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 61 40960 81920 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 61 81920 122880 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 61 122880 169984 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 61 169984 210944 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 61 210944 251904 26527 4854 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 61 251904 260864 89289 31381 6 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 61 260864 261824 209959 120670 5 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 61 261824 262104 1023268 571969 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 61 262104 262134 2618505 1595237 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 61 true 10 451299 120670 sS sC = true := by decide +kernel
theorem ps : skipOk false 61 sS = true := by decide +kernel
theorem pc : skipOk true 61 sC = true := by decide +kernel

end S61
end AsIf.Sinf
