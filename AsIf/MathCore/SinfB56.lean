import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 56, 57, 58. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S56

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8391717, 8446646, 8467355, 8470449, 8745824, 8777479, 8859161, 9181703, 9237769, 9328092, 10312992, 10389526, 10594285,
    10619296, 10644235, 10752615, 10932280, 10964960, 11332465, 12820741, 12936423, 13188296, 13302570, 13780464, 13831308,
    14045218, 14300531, 14309166, 14674117, 14678928, 14713841, 14734283, 14855507, 14861915, 15277533, 15381972, 15578694,
    15625830, 16105420, 16429138, 16587425]

def sC : List Nat := [8391191, 8879907, 9068948, 9227242, 9484837, 9587413, 9594767, 9943084, 10097015, 10291861, 10385661, 10472160,
    10960296, 11008619, 11062849, 11543603, 11545822, 11552127, 11742000, 11838209, 12276988, 12315463, 12464316, 12485413,
    12493779, 13586397, 13691724, 13732760, 14055616, 14630044, 14752596, 14855344, 15016797, 15376448, 15707770, 16048187,
    16171687, 16217992, 16353217]

theorem lo : tailF 56 false 10 357156 161759 sS sC = true := by decide +kernel
theorem a0 : arcF 56 10 80 1233227 4575752 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 56 80 640 357156 161759 5 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 56 640 5120 33638 161759 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 56 5120 20480 33638 27207 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 56 20480 61440 6431 1483 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 56 61440 102400 6431 1483 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 56 102400 139264 6431 1483 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 56 139264 180224 6431 1483 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 56 180224 221184 6431 1483 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 56 221184 257024 33638 27207 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 56 257024 261504 33638 161759 6 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 56 261504 262064 357156 161759 5 4 11 sS sC = true := by decide +kernel
theorem a12 : arcF 56 262064 262134 1233227 4575752 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 56 true 10 357156 161759 sS sC = true := by decide +kernel
theorem ps : skipOk false 56 sS = true := by decide +kernel
theorem pc : skipOk true 56 sC = true := by decide +kernel

end S56

namespace S57

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9519058, 9896294, 9928715, 10237352, 10788306, 10956790, 11104880, 11587159, 12272793, 12274057, 12352816, 12387596,
    12455690, 12609380, 13099075, 13370920, 13782833, 13846978, 13926550, 13928634, 14189631, 14248989, 15006048, 15084214,
    16173335, 16256725, 16282550, 16293473, 16417402, 16587337]

def sC : List Nat := [8635872, 9176361, 9187973, 9464940, 9622192, 9629942, 9786649, 9936189, 10436114, 11314572, 11511021, 11657371,
    12534647, 12563591, 12749541, 12794222, 13025826, 13141847, 13145331, 13480162, 13593948, 13802113, 13807083, 13934624,
    13958115, 14855097, 15315407, 15838922, 15955586, 15975668, 16659065, 16728753]

theorem lo : tailF 57 false 10 178578 161759 sS sC = true := by decide +kernel
theorem a0 : arcF 57 10 40 1233227 2287876 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 57 40 320 178578 1054649 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 57 320 2560 178578 161759 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 57 2560 10240 16819 94483 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 57 10240 40960 16819 10388 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 57 40960 71680 6431 10388 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 57 71680 102400 6431 10388 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 57 102400 139264 6431 10388 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 57 139264 169984 6431 10388 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 57 169984 210944 6431 10388 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 57 210944 251904 16819 10388 7 7 4 sS sC = true := by decide +kernel
theorem a11 : arcF 57 251904 259584 16819 94483 8 5 6 sS sC = true := by decide +kernel
theorem a12 : arcF 57 259584 261824 178578 161759 7 5 9 sS sC = true := by decide +kernel
theorem a13 : arcF 57 261824 262104 178578 1054649 5 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 57 262104 262134 1233227 2287876 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 57 true 10 178578 161759 sS sC = true := by decide +kernel
theorem ps : skipOk false 57 sS = true := by decide +kernel
theorem pc : skipOk true 57 sC = true := by decide +kernel

end S57

namespace S58

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8680937, 8837194, 9389476, 9499286, 9504142, 9749791, 9807901, 10533350, 10718926, 10770312, 10828815, 10994284,
    11252982, 11351699, 11520312, 11612273, 11763510, 11849953, 11902413, 12063084, 12570285, 12697884, 13608966, 13642205,
    13799206, 13809390, 13831770, 14283710, 14402493, 14410546, 14812601, 15112901, 15163374, 15422273, 15878007, 16396670,
    16646460]

def sC : List Nat := [8411413, 9218085, 9313938, 9802574, 9950567, 10087670, 10218024, 10405212, 11039168, 11551690, 11810584, 11864860,
    12025656, 12031214, 12371662, 12503331, 12709601, 12963570, 13182671, 13348057, 13430127, 13465431, 13500341, 13583464,
    13840474, 14058014, 14119546, 14229093, 14272539, 14422665, 14700130, 14813386, 14929098, 15112950, 15337107, 15555908,
    15625098, 15918420, 16171922, 16480536]

theorem lo : tailF 58 false 10 89289 72470 sS sC = true := by decide +kernel
theorem a0 : arcF 58 10 80 4665041 1143938 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 58 80 640 89289 1143938 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 58 640 5120 89289 72470 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 58 5120 20480 16819 5194 8 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 58 20480 61440 11625 5194 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 58 61440 102400 11625 5194 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 58 102400 139264 16819 5194 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 58 139264 180224 11625 5194 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 58 180224 221184 11625 5194 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 58 221184 257024 16819 5194 8 5 5 sS sC = true := by decide +kernel
theorem a10 : arcF 58 257024 261504 89289 72470 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 58 261504 262064 89289 1143938 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 58 262064 262134 4665041 1143938 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 58 true 10 89289 72470 sS sC = true := by decide +kernel
theorem ps : skipOk false 58 sS = true := by decide +kernel
theorem pc : skipOk true 58 sC = true := by decide +kernel

end S58
end AsIf.Sinf
