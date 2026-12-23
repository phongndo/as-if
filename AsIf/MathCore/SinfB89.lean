import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 89, 90, 91. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S89

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9567001, 9672015, 9737680, 10328490, 10489586, 10507408, 10555385, 10565309, 10755236, 10755935, 10883043, 11211610,
    11794690, 11818828, 12166766, 12505266, 12523664, 12693388, 13100715, 13119544, 13292415, 13307173, 13646127, 13735263,
    13803740, 13844998, 13894914, 14500200, 15149696, 15346064, 15406904, 15585865, 16156362]

def sC : List Nat := [8598908, 8822195, 9043629, 9191725, 9227334, 9380776, 9737900, 10081952, 10149833, 10343462, 10593060, 10798006,
    11339855, 11416373, 11583642, 11603813, 11945706, 12094659, 12208673, 13044036, 13099823, 13223874, 13304388, 13863916,
    14157129, 14397891, 14496437, 14712047, 15254039, 15394873, 15843027, 15919430, 16110686, 16446537, 16726889]

theorem lo : tailF 89 false 10 158539 82931 sS sC = true := by decide +kernel
theorem a0 : arcF 89 10 80 1834183 2392731 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 89 80 640 158539 558548 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 89 640 2560 158539 82931 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 89 2560 30720 75608 7323 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 89 30720 71680 2378 7323 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 89 71680 112640 2378 7323 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 89 112640 149504 2378 7323 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 89 149504 190464 2378 7323 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 89 190464 231424 2378 7323 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 89 231424 259584 75608 7323 6 7 6 sS sC = true := by decide +kernel
theorem a10 : arcF 89 259584 261504 158539 82931 7 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 89 261504 262064 158539 558548 5 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 89 262064 262134 1834183 2392731 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 89 true 10 158539 82931 sS sC = true := by decide +kernel
theorem ps : skipOk false 89 sS = true := by decide +kernel
theorem pc : skipOk true 89 sC = true := by decide +kernel

end S89

namespace S90

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8501385, 8543857, 8718698, 8808937, 8853266, 8857529, 9127677, 9411172, 9752131, 9855741, 9885463, 10327754, 10445246,
    11035595, 11080211, 11763824, 11927009, 11959103, 12097429, 12146677, 12465882, 12519983, 12686117, 12812202, 13101721,
    13108663, 13121397, 13296815, 13300342, 13736233, 13821079, 14100693, 14249536, 14340966, 14604597, 14630984, 14908870,
    15401156, 15450506, 15552957, 15917422, 16654339]

def sC : List Nat := [8626154, 8846752, 9409558, 9425398, 9783696, 10317401, 10415799, 11335856, 11480456, 11568873, 12144073, 12275718,
    12373782, 12382230, 12420198, 12478489, 12860924, 12916011, 12991674, 13469866, 13540177, 13888623, 13911557, 13937821,
    14108753, 14117367, 14149822, 14242421, 14393431, 14554683, 14577417, 14705525, 14754012, 14802231, 14847089, 15292278,
    15669432, 16139145, 16365247, 16409587, 16485168, 16609328, 16637900, 16739230]

theorem lo : tailF 90 false 10 158539 120735 sS sC = true := by decide +kernel
theorem a0 : arcF 90 10 40 2113457 279274 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 90 40 320 2113457 279274 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 90 320 1280 158539 279274 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 90 1280 5120 37804 120735 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 90 5120 40960 37804 7323 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 90 40960 81920 1189 7323 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 90 81920 122880 1189 7323 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 90 122880 139264 37804 7323 7 7 5 sS sC = true := by decide +kernel
theorem a8 : arcF 90 139264 180224 1189 7323 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 90 180224 221184 1189 7323 6 8 3 sS sC = true := by decide +kernel
theorem a10 : arcF 90 221184 257024 37804 7323 7 7 5 sS sC = true := by decide +kernel
theorem a11 : arcF 90 257024 260864 37804 120735 7 6 7 sS sC = true := by decide +kernel
theorem a12 : arcF 90 260864 261824 158539 279274 6 6 9 sS sC = true := by decide +kernel
theorem a13 : arcF 90 261824 262104 2113457 279274 5 6 12 sS sC = true := by decide +kernel
theorem a14 : arcF 90 262104 262134 2113457 279274 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 90 true 10 158539 120735 sS sC = true := by decide +kernel
theorem ps : skipOk false 90 sS = true := by decide +kernel
theorem pc : skipOk true 90 sC = true := by decide +kernel

end S90

namespace S91

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8723341, 8868363, 9068330, 9417201, 9841616, 10071466, 10268111, 10692901, 10865812, 11151899, 11736257, 13021402,
    13119523, 13851360, 14113731, 14290830, 15037023, 15064579, 15452569, 15494751, 15509115, 15559314, 15641099, 15847856,
    16099437, 16181195]

def sC : List Nat := [8935075, 9094431, 9671443, 9688354, 9751754, 9815375, 9867115, 9942829, 10260535, 10861962, 10946483, 10985713,
    11352152, 11411976, 11508054, 11655571, 11891376, 12900852, 13034287, 13224308, 13535209, 13582607, 13678168, 13753270,
    13893611, 13977066, 13982755, 14364239, 14404068, 15094549, 15101108, 15258888, 15274188, 15382467, 15409710, 15496817,
    15553282, 15770793, 16733542]

theorem lo : tailF 91 false 10 2253094 139637 sS sC = true := by decide +kernel
theorem a0 : arcF 91 10 80 2253094 139637 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 91 80 640 1973820 139637 4 7 11 sS sC = true := by decide +kernel
theorem a2 : arcF 91 640 2560 18902 139637 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 91 2560 10240 18902 26225 7 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 91 10240 40960 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 91 40960 81920 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 91 81920 122880 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 91 122880 169984 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 91 169984 210944 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 91 210944 251904 18902 7323 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 91 251904 259584 18902 26225 7 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 91 259584 261504 18902 139637 6 7 8 sS sC = true := by decide +kernel
theorem a12 : arcF 91 261504 262064 1973820 139637 4 7 11 sS sC = true := by decide +kernel
theorem a13 : arcF 91 262064 262134 2253094 139637 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 91 true 10 2253094 139637 sS sC = true := by decide +kernel
theorem ps : skipOk false 91 sS = true := by decide +kernel
theorem pc : skipOk true 91 sC = true := by decide +kernel

end S91
end AsIf.Sinf
