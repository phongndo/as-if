import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 104, 105, 106. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S104

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8730335, 9180281, 9312628, 9422080, 9812894, 10093118, 10189548, 10345158, 10488802, 10808826, 11668682, 11677625,
    11955847, 12204023, 12640224, 12716457, 12971726, 13103435, 13160220, 13297996, 13543470, 13907487, 13972505, 14228613,
    14691843, 14807128, 14914327, 15023593, 15331416, 15337276, 15400867, 15488672, 15674867, 16466970, 16662103]

def sC : List Nat := [8621148, 9468997, 9661018, 9713787, 9856947, 10129312, 10205135, 10601978, 10827753, 10830736, 10938858, 11246802,
    11485112, 11546326, 11987975, 12434209, 12580659, 12689571, 12823734, 13224438, 13493840, 13553572, 13565242, 14007981,
    14373202, 14465669, 14648756, 14865446, 15600346, 16249575, 16316143, 16389517, 16431023, 16513684, 16599291]

theorem lo : tailF 104 false 10 326879 126962 sS sC = true := by decide +kernel
theorem a0 : arcF 104 10 40 3049925 3503766 5 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 104 40 320 780720 453841 4 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 104 320 2560 326879 126962 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 104 2560 10240 72955 54007 7 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 104 10240 40960 18948 16111 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 104 40960 81920 2837 16111 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 104 81920 122880 2837 16111 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 104 122880 169984 2837 16111 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 104 169984 210944 2837 16111 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 104 210944 251904 18948 16111 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 104 251904 259584 72955 54007 7 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 104 259584 261824 326879 126962 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 104 261824 262104 780720 453841 4 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 104 262104 262134 3049925 3503766 5 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 104 true 10 326879 126962 sS sC = true := by decide +kernel
theorem ps : skipOk false 104 sS = true := by decide +kernel
theorem pc : skipOk true 104 sC = true := by decide +kernel

end S104

namespace S105

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8399401, 9780588, 9839529, 9974331, 10122523, 10280770, 10320792, 10919862, 11107654, 11858132, 11890328, 12933566,
    13126901, 13417357, 13424034, 13652442, 13935041, 14423657, 14740656, 14979155, 15143703, 15439719, 15464905, 15595691,
    16563394, 16582568]

def sC : List Nat := [8492818, 8640166, 9171609, 9184894, 9400224, 10010230, 10146494, 10159808, 10528371, 10556078, 10584396, 10793324,
    10822203, 10924229, 10974400, 11136773, 11199216, 11245533, 11261663, 11424157, 11649047, 11890632, 12050534, 12370880,
    12442488, 12845307, 12912633, 13475623, 14792447, 14855848, 15111952, 15410483, 15604476, 15944344, 16084064, 16429685,
    16527357, 16708195, 16767997]

theorem lo : tailF 105 false 10 390360 63481 sS sC = true := by decide +kernel
theorem a0 : arcF 105 10 40 1298042 1751883 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 105 40 320 1298042 453841 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 105 320 2560 390360 63481 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 105 2560 10240 9474 63481 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 105 10240 51200 9474 16111 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 105 51200 92160 9474 6637 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 105 92160 139264 9474 6637 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 105 139264 180224 9474 6637 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 105 180224 210944 9474 6637 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 105 210944 251904 9474 16111 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 105 251904 259584 9474 63481 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 105 259584 261824 390360 63481 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 105 261824 262104 1298042 453841 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 105 262104 262134 1298042 1751883 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 105 true 10 390360 63481 sS sC = true := by decide +kernel
theorem ps : skipOk false 105 sS = true := by decide +kernel
theorem pc : skipOk true 105 sC = true := by decide +kernel

end S105

namespace S106

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8761710, 9116408, 9294749, 9700568, 9901983, 10022536, 10120400, 10152100, 10264288, 10319377, 11760957, 11933982,
    12060703, 12122279, 12954967, 13114321, 13129200, 13195347, 13343188, 13390136, 13458103, 13503411, 13598202, 14065680,
    14195089, 14206901, 14734611, 14922132, 14954441, 15305315, 15781708, 15861475, 16112547, 16622239, 16665295, 16764426,
    16770411]

def sC : List Nat := [8537167, 8894637, 9479253, 9764851, 10001616, 10166136, 10175093, 10313015, 10597025, 10806827, 10970617, 11343010,
    11846870, 11951503, 11978863, 12059981, 12421545, 12810839, 13041726, 13265773, 13505099, 13830036, 13974112, 14040651,
    14553273, 14585512, 14616554, 15467267, 15510206, 15622945, 16004056, 16257290, 16443553, 16584916, 16691154, 16720705]

theorem lo : tailF 106 false 10 649021 453841 sS sC = true := by decide +kernel
theorem a0 : arcF 106 10 80 649021 1751883 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 106 80 320 649021 453841 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 106 320 2560 195180 63481 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 106 2560 10240 4737 63481 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 106 10240 30720 4737 54007 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 106 30720 71680 4737 1900 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 106 71680 112640 4737 1900 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 106 112640 159744 4737 1900 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 106 159744 200704 4737 1900 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 106 200704 241664 4737 1900 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 106 241664 259584 4737 63481 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 106 259584 261824 195180 63481 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 106 261824 262064 649021 453841 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 106 262064 262134 649021 1751883 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 106 true 10 649021 453841 sS sC = true := by decide +kernel
theorem ps : skipOk false 106 sS = true := by decide +kernel
theorem pc : skipOk true 106 sC = true := by decide +kernel

end S106
end AsIf.Sinf
