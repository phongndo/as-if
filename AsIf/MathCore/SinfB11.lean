import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 11, 12, 13. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S11

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8580366, 8914146, 9253815, 9347806, 9563967, 9610092, 9857669, 10221505, 10507900, 10596642, 10621972, 11004736,
    11130542, 11375596, 11414672, 11771459, 11892048, 12360603, 12479485, 12589793, 12798345, 12811197, 12909256, 12975375,
    13047539, 13163754, 13172864, 13174203, 13188915, 13684113, 13713238, 14236737, 14397700, 14435840, 14457709, 14841969,
    14859535, 14870887, 15316289, 15740431, 15827677, 16445212, 16490533, 16558511]

def sC : List Nat := [8442918, 8537679, 8598495, 9471844, 9555778, 9900011, 9916382, 10041225, 10233542, 10340476, 10424959, 10547301,
    10618397, 10679082, 11431587, 11554369, 11624883, 11638709, 11877440, 12120068, 12652131, 12887434, 12993949, 13678337,
    13882529, 14849272, 15455625, 15648221, 16179920, 16208146]

theorem lo : tailF 11 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 11 10 80 1 0 8 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 11 80 1280 1 0 11 0 11 sS sC = true := by decide +kernel
theorem a2 : arcF 11 1280 20480 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a3 : arcF 11 20480 61440 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a4 : arcF 11 61440 102400 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a5 : arcF 11 102400 112640 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a6 : arcF 11 112640 122880 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a7 : arcF 11 122880 139264 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a8 : arcF 11 139264 149504 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a9 : arcF 11 149504 190464 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a10 : arcF 11 190464 231424 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a11 : arcF 11 231424 259584 1 0 14 0 8 sS sC = true := by decide +kernel
theorem a12 : arcF 11 259584 261984 1 0 12 0 10 sS sC = true := by decide +kernel
theorem a13 : arcF 11 261984 262134 1 0 8 0 14 sS sC = true := by decide +kernel
theorem hi : tailF 11 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 11 sS = true := by decide +kernel
theorem pc : skipOk true 11 sC = true := by decide +kernel

end S11

namespace S12

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8465445, 8640213, 8827858, 8896688, 8917504, 8968560, 9374403, 9686168, 10005281, 10266546, 10529092, 10549838,
    11187036, 11259943, 11403207, 11615438, 11853775, 11875122, 12430320, 12645381, 12964774, 13027429, 13574877, 13748422,
    13760463, 13851098, 14153525, 14890042, 15062989, 15117208, 15320645, 15417264, 15680291, 15824043, 15906603, 16177102,
    16424234, 16702758]

def sC : List Nat := [8791717, 9038593, 9311013, 9613548, 9830559, 10055524, 10623321, 11150962, 11349059, 11396689, 11596039, 11701097,
    11863566, 11925339, 12295398, 12615115, 12765496, 12837974, 12926701, 12971368, 12997133, 13136177, 13136513, 13155469,
    13293058, 13297972, 13544972, 13600520, 13687779, 13694136, 13705120, 13997709, 14200270, 14367758, 14486342, 14860370,
    14949766, 15953982, 16555631, 16569343, 16581787, 16629952]

theorem lo : tailF 12 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 12 10 40 1 0 7 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 12 40 640 1 0 9 0 12 sS sC = true := by decide +kernel
theorem a2 : arcF 12 640 10240 1 0 13 0 8 sS sC = true := by decide +kernel
theorem a3 : arcF 12 10240 51200 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a4 : arcF 12 51200 92160 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a5 : arcF 12 92160 139264 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a6 : arcF 12 139264 180224 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a7 : arcF 12 180224 200704 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a8 : arcF 12 200704 210944 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a9 : arcF 12 210944 221184 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a10 : arcF 12 221184 231424 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a11 : arcF 12 231424 241664 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a12 : arcF 12 241664 260864 1 0 14 0 7 sS sC = true := by decide +kernel
theorem a13 : arcF 12 260864 261824 1 0 12 0 9 sS sC = true := by decide +kernel
theorem a14 : arcF 12 261824 262064 1 0 10 0 11 sS sC = true := by decide +kernel
theorem a15 : arcF 12 262064 262134 1 0 7 0 14 sS sC = true := by decide +kernel
theorem hi : tailF 12 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 12 sS = true := by decide +kernel
theorem pc : skipOk true 12 sC = true := by decide +kernel

end S12

namespace S13

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8390132, 9072140, 9128398, 9471039, 9496919, 9712965, 10173576, 10223754, 10428672, 10554701, 10723966, 10754055,
    10992301, 11637050, 11806375, 12021856, 12050892, 12268868, 12425652, 12972345, 13004091, 13048987, 13054341, 13125328,
    13253273, 13314522, 13370815, 13601090, 13712581, 13762507, 14258677, 14398744, 14645008, 14930360, 15300679, 15589462,
    15607872, 15839911, 16667131, 16756120]

def sC : List Nat := [8739885, 8876849, 9006594, 9038636, 9214132, 9325254, 9479359, 9538700, 9794963, 9814446, 9989970, 10082804, 10406584,
    10854268, 11882979, 12077164, 12912692, 12929440, 13033066, 13948611, 13950002, 14171260, 14652249, 14660535, 14671991,
    14775805, 14868468, 14912990, 14981062, 15762740, 16513518, 16566094, 16586337]

theorem lo : tailF 13 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 13 10 80 1 0 6 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 13 80 320 1 0 9 0 11 sS sC = true := by decide +kernel
theorem a2 : arcF 13 320 2560 1 0 11 0 9 sS sC = true := by decide +kernel
theorem a3 : arcF 13 2560 20480 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a4 : arcF 13 20480 51200 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a5 : arcF 13 51200 81920 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a6 : arcF 13 81920 112640 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a7 : arcF 13 112640 159744 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a8 : arcF 13 159744 200704 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a9 : arcF 13 200704 231424 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a10 : arcF 13 231424 259584 1 0 14 0 6 sS sC = true := by decide +kernel
theorem a11 : arcF 13 259584 261984 1 0 10 0 10 sS sC = true := by decide +kernel
theorem a12 : arcF 13 261984 262134 1 0 6 0 14 sS sC = true := by decide +kernel
theorem hi : tailF 13 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 13 sS = true := by decide +kernel
theorem pc : skipOk true 13 sC = true := by decide +kernel

end S13
end AsIf.Sinf
