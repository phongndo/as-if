import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 26, 27, 28. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S26

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8860901, 9238403, 9604923, 10177149, 10187554, 10214606, 10221855, 10231731, 10247971, 10783293, 10875061, 11015851,
    11565070, 11621763, 12291689, 12462855, 12588335, 13591706, 13642327, 14216756, 14264319, 14679013, 15104667, 15179810,
    16266955, 16420853, 16439014]

def sC : List Nat := [8666855, 8846108, 8901209, 8952036, 8963874, 9501846, 9597559, 9622962, 9975148, 10395507, 10399868, 10613740,
    10858944, 11052601, 11500814, 11597581, 11738049, 11862503, 12258890, 12959207, 14199018, 14696174, 15035444, 15194535,
    15283180, 15300848, 15336800, 15478669, 15720736, 16026411, 16125820, 16164762, 16266574, 16276002]

theorem lo : tailF 26 false 10 529195 175326 sS sC = true := by decide +kernel
theorem a0 : arcF 26 10 80 529195 2292106 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 26 80 640 529195 175326 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 26 640 5120 3217 175326 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 26 5120 30720 3217 146373 9 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 26 30720 71680 3217 1608 9 5 3 sS sC = true := by decide +kernel
theorem a5 : arcF 26 71680 112640 3217 1608 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 26 112640 159744 3217 1608 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 26 159744 200704 3217 1608 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 26 200704 241664 3217 1608 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 26 241664 257024 3217 146373 9 5 5 sS sC = true := by decide +kernel
theorem a10 : arcF 26 257024 261504 3217 175326 6 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 26 261504 262064 529195 175326 5 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 26 262064 262134 529195 2292106 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 26 true 10 529195 175326 sS sC = true := by decide +kernel
theorem ps : skipOk false 26 sS = true := by decide +kernel
theorem pc : skipOk true 26 sC = true := by decide +kernel

end S26

namespace S27

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8500422, 8553897, 8880005, 9149861, 9230160, 9336430, 9402411, 9799533, 9965906, 10559272, 10611786, 10870228,
    10881061, 10946987, 11160999, 11440653, 11563757, 11727647, 11779889, 12423038, 12567153, 12687310, 12828551, 12881822,
    12904151, 13066459, 13635261, 14118075, 14237696, 14375971, 14730672, 14899127, 15066536, 15396914, 15780108, 16056391,
    16214610, 16323497, 16732685, 16749173]

def sC : List Nat := [8442368, 8972156, 9075878, 9943185, 11192304, 11354454, 11391225, 11516170, 11726159, 11964480, 12023309, 12534889,
    13312708, 13341291, 13349531, 13444700, 13500306, 14046802, 14249571, 14840543, 15293800, 15424212, 15624433, 15902336,
    15931736, 16433535, 16649856]

theorem lo : tailF 27 false 10 529195 87663 sS sC = true := by decide +kernel
theorem a0 : arcF 27 10 40 529195 1146053 3 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 27 40 160 529195 1146053 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 27 160 1280 529195 87663 5 6 10 sS sC = true := by decide +kernel
theorem a3 : arcF 27 1280 5120 3217 87663 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 27 5120 10240 3217 87663 8 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 27 10240 40960 3217 58710 9 5 4 sS sC = true := by decide +kernel
theorem a6 : arcF 27 40960 81920 3217 804 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 27 81920 122880 3217 804 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 27 122880 159744 3217 804 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 27 159744 200704 3217 804 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 27 200704 241664 3217 804 9 5 3 sS sC = true := by decide +kernel
theorem a11 : arcF 27 241664 257024 3217 87663 8 6 5 sS sC = true := by decide +kernel
theorem a12 : arcF 27 257024 260864 3217 87663 6 7 7 sS sC = true := by decide +kernel
theorem a13 : arcF 27 260864 261984 529195 87663 5 6 10 sS sC = true := by decide +kernel
theorem a14 : arcF 27 261984 262104 529195 1146053 5 6 12 sS sC = true := by decide +kernel
theorem a15 : arcF 27 262104 262134 529195 1146053 3 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 27 true 10 529195 87663 sS sC = true := by decide +kernel
theorem ps : skipOk false 27 sS = true := by decide +kernel
theorem pc : skipOk true 27 sC = true := by decide +kernel

end S27

namespace S28

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9019482, 9158719, 9169435, 9368941, 9380663, 9997248, 10147542, 10403343, 10773648, 10973708, 11124822, 11327763,
    11441061, 11939198, 11989135, 12216431, 12885902, 13097564, 13352714, 13371776, 13492614, 13607933, 13615070, 13718667,
    13794959, 13993650, 14120798, 14292290, 14442688, 14637366, 14803498, 14833059, 14999499, 15030752, 15234609, 15553869,
    15641847, 15744363, 16224105, 16377781, 16610681]

def sC : List Nat := [8423772, 8507605, 8571520, 8745453, 9643065, 9990557, 10064529, 10321358, 10543672, 10545169, 11300314, 11369908,
    12169699, 12264116, 12390678, 12450886, 12944444, 12945579, 12996474, 13240930, 13626704, 13672369, 13731623, 13972162,
    14141054, 14267986, 14327810, 14343584, 14694519, 14838463, 14873202, 15143875, 15391140, 15424950, 15617336, 15790868,
    15923099, 16311765, 16325934, 16507657, 16530105, 16568972]

theorem lo : tailF 28 false 10 837624 308429 sS sC = true := by decide +kernel
theorem a0 : arcF 28 10 80 837624 1146053 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 28 80 320 837624 308429 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 28 320 2560 220766 87663 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 28 2560 10240 45440 42223 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 28 10240 30720 3217 42223 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 28 30720 71680 3217 10053 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 28 71680 112640 3217 10053 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 28 112640 159744 3217 10053 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 28 159744 200704 3217 10053 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 28 200704 241664 3217 19704 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 28 241664 259584 45440 42223 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 28 259584 261824 220766 87663 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 28 261824 262064 837624 308429 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 28 262064 262134 837624 1146053 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 28 true 10 837624 308429 sS sC = true := by decide +kernel
theorem ps : skipOk false 28 sS = true := by decide +kernel
theorem pc : skipOk true 28 sC = true := by decide +kernel

end S28
end AsIf.Sinf
