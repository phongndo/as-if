import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 44, 45, 46. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S44

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8539624, 9233095, 9257130, 9259197, 9687382, 9697507, 9742291, 9770723, 10063582, 10063853, 10282643, 10399485,
    10448218, 10539077, 10560044, 10586419, 11042376, 11888951, 12019950, 12200254, 12411936, 12495092, 12512312, 12722601,
    12736594, 12816335, 12922434, 12931788, 13002569, 13157802, 13321113, 13631661, 13822925, 13939777, 13994210, 14125225,
    14684940, 14953129, 15457090, 15610753, 15673030, 16222640, 16331840, 16445480, 16506104, 16514371]

def sC : List Nat := [8440192, 8574738, 8864147, 9117218, 9206049, 9464554, 9522031, 9592388, 9668824, 10031304, 10341327, 10565933,
    10630840, 10655343, 10762278, 11028603, 11223647, 11406982, 11464788, 11889262, 11964884, 12090108, 12584497, 13177664,
    13230790, 13687634, 13853715, 13899827, 14325102, 14348348, 14370540, 14386150, 14477208, 14984395, 14984974, 15039741,
    15576547, 15665326, 15860672, 16379297, 16382614, 16699445]

theorem lo : tailF 44 false 10 251793 120095 sS sC = true := by decide +kernel
theorem a0 : arcF 44 10 40 251793 7925678 6 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 44 40 320 251793 371888 6 3 12 sS sC = true := by decide +kernel
theorem a2 : arcF 44 320 2560 251793 120095 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 44 2560 10240 11603 120095 8 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 44 10240 40960 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 44 40960 81920 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 44 81920 122880 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 44 122880 169984 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 44 169984 210944 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 44 210944 251904 11603 4065 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 44 251904 259584 11603 120095 8 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 44 259584 261824 251793 120095 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 44 261824 262104 251793 371888 6 3 12 sS sC = true := by decide +kernel
theorem a13 : arcF 44 262104 262134 251793 7925678 6 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 44 true 10 251793 120095 sS sC = true := by decide +kernel
theorem ps : skipOk false 44 sS = true := by decide +kernel
theorem pc : skipOk true 44 sC = true := by decide +kernel

end S44

namespace S45

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8498209, 8516152, 8717124, 9374897, 9563953, 9716458, 10140210, 10428897, 10441085, 10674324, 11116426, 11263513,
    11836475, 11919449, 12243080, 12302357, 12506478, 12514876, 13063474, 13245746, 13256316, 13556720, 13680315, 13783903,
    14511149, 14680713, 15043745, 15280159, 16417277, 16676076]

def sC : List Nat := [8700505, 9040503, 9681239, 9681791, 9750942, 9916283, 10239354, 10270381, 10434365, 10512546, 10587245, 10695768,
    10709885, 10982956, 11365016, 11433258, 11557780, 11755363, 11801562, 11982733, 12088342, 12121074, 12487559, 12614208,
    12683133, 13183289, 13327208, 13348002, 13362561, 13838301, 13867832, 13934778, 14119113, 14161268, 14307749, 14317657,
    14321981, 14497216, 14549349, 14831330, 14887070, 14934336, 15293404, 15294033, 15305515, 15971661, 16031804, 16158959,
    16267611, 16340682, 16734787]

theorem lo : tailF 45 false 10 251793 185944 sS sC = true := by decide +kernel
theorem a0 : arcF 45 10 80 251793 4466425 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 45 80 320 251793 185944 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 45 320 2560 251793 185944 7 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 45 2560 10240 65849 54246 7 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 45 10240 40960 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 45 40960 81920 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 45 81920 122880 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 45 122880 169984 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 45 169984 210944 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 45 210944 251904 11603 7834 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 45 251904 259584 65849 54246 7 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 45 259584 261824 251793 185944 7 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 45 261824 262064 251793 185944 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 45 262064 262134 251793 4466425 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 45 true 10 251793 185944 sS sC = true := by decide +kernel
theorem ps : skipOk false 45 sS = true := by decide +kernel
theorem pc : skipOk true 45 sC = true := by decide +kernel

end S45

namespace S46

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8425215, 9532151, 9906266, 9991877, 10009256, 10149798, 10165907, 10170222, 10283928, 10504880, 10812350, 10975599,
    11039709, 11041472, 11231329, 11630597, 11677030, 12148622, 12305839, 12762945, 12840980, 12942575, 13136881, 13245999,
    13314640, 13371253, 13502232, 13752565, 13912337, 13923966, 14017587, 14045514, 14123593, 14181828, 14210004, 14742780,
    14791447, 15989876, 16059953, 16163747, 16377955, 16507788]

def sC : List Nat := [8705334, 8806902, 8949612, 9508703, 10114171, 10351161, 10384558, 10490756, 10596179, 10637147, 11023047, 11139725,
    11267778, 11430124, 11982499, 12406672, 12856388, 12880183, 12906848, 13272306, 13678732, 14052998, 14127667, 14459007,
    14503986, 14675245, 14710911, 14970311, 15105296, 15137313, 15862214, 16341782, 16477035]

theorem lo : tailF 46 false 10 251793 92972 sS sC = true := by decide +kernel
theorem a0 : arcF 46 10 40 251793 2359109 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 46 40 320 251793 2107316 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 46 320 2560 251793 92972 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 46 2560 10240 65849 27123 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 46 10240 30720 11603 27123 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 46 30720 71680 11603 3917 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 46 71680 112640 11603 3917 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 46 112640 159744 11603 3917 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 46 159744 200704 11603 3917 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 46 200704 241664 11603 3917 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 46 241664 259584 65849 27123 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 46 259584 261824 251793 92972 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 46 261824 262104 251793 2107316 6 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 46 262104 262134 251793 2359109 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 46 true 10 251793 92972 sS sC = true := by decide +kernel
theorem ps : skipOk false 46 sS = true := by decide +kernel
theorem pc : skipOk true 46 sC = true := by decide +kernel

end S46
end AsIf.Sinf
