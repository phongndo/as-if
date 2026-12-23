import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 38, 39, 40. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S38

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8514499, 8602486, 8697693, 8717920, 8967805, 9119343, 9389360, 9959133, 10051325, 10401280, 10981275, 11698404,
    11763601, 11836333, 11895832, 12065582, 12678993, 12752159, 12977911, 13146430, 13323385, 13707777, 13966212, 14390747,
    14686013, 15374255, 15869147, 15984398, 16062072, 16326394, 16375486, 16502728]

def sC : List Nat := [9303268, 9307461, 9808287, 10202717, 10215945, 10561274, 10706506, 10869319, 11358417, 11572854, 12405318, 12500087,
    12614189, 13662615, 13688281, 13720751, 13910343, 14009161, 14025466, 14134894, 14272397, 14441776, 14990405, 14995316,
    15073683, 15218267, 15278482, 15280144, 15326990, 15385443, 15666825, 15697257, 16483797, 16495700, 16523537, 16531908,
    16570283, 16628253, 16644390]

theorem lo : tailF 38 false 10 143301 117214 sS sC = true := by decide +kernel
theorem a0 : arcF 38 10 80 143301 5132749 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 38 80 640 143301 403816 7 3 11 sS sC = true := by decide +kernel
theorem a2 : arcF 38 640 5120 143301 117214 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 38 5120 20480 26087 12866 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 38 20480 61440 355 12866 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 38 61440 102400 355 12866 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 38 102400 149504 355 12866 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 38 149504 190464 355 12866 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 38 190464 231424 355 12866 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 38 231424 257024 26087 12866 7 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 38 257024 261504 143301 117214 7 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 38 261504 262064 143301 403816 7 3 11 sS sC = true := by decide +kernel
theorem a12 : arcF 38 262064 262134 143301 5132749 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 38 true 10 143301 117214 sS sC = true := by decide +kernel
theorem ps : skipOk false 38 sS = true := by decide +kernel
theorem pc : skipOk true 38 sC = true := by decide +kernel

end S38

namespace S39

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8584033, 8689137, 9173548, 9896524, 9937996, 10256010, 10765593, 10769692, 10938099, 12023617, 12099783, 12420523,
    12641155, 13135337, 13156512, 13211070, 13311018, 13484875, 13501829, 13511155, 14395193, 14945948, 15591593, 16129291,
    16325966]

def sC : List Nat := [8723072, 8758435, 8807493, 8856698, 9074162, 9397985, 10060924, 10807629, 10832705, 11053831, 11105132, 11496412,
    11738070, 11870739, 11968119, 12058676, 12101380, 12253628, 12472462, 13065388, 13230374, 13266411, 13458919, 13784103,
    13874539, 13915793, 14276334, 14650644, 15016185, 15185650, 15374135, 15471462, 15757603, 15855374, 15889474, 15913119,
    16030085, 16199250, 16561462]

theorem lo : tailF 39 false 10 143301 58607 sS sC = true := by decide +kernel
theorem a0 : arcF 39 10 80 143301 2638025 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 39 80 640 143301 1348316 7 3 11 sS sC = true := by decide +kernel
theorem a2 : arcF 39 640 10240 143301 58607 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 39 10240 40960 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a4 : arcF 39 40960 81920 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 39 81920 122880 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 39 122880 169984 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 39 169984 210944 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 39 210944 251904 26087 6433 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 39 251904 261504 143301 58607 7 6 8 sS sC = true := by decide +kernel
theorem a10 : arcF 39 261504 262064 143301 1348316 7 3 11 sS sC = true := by decide +kernel
theorem a11 : arcF 39 262064 262134 143301 2638025 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 39 true 10 143301 58607 sS sC = true := by decide +kernel
theorem ps : skipOk false 39 sS = true := by decide +kernel
theorem pc : skipOk true 39 sC = true := by decide +kernel

end S39

namespace S40

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8834548, 8855964, 8969427, 9106617, 9166651, 9191373, 9219155, 9244793, 9620179, 9758744, 10330366, 10470371, 10647041,
    11032341, 11171817, 11178342, 11393556, 11417656, 11629430, 12136766, 12147721, 12354437, 12591034, 12647927, 12781177,
    13174890, 13357345, 13372687, 13791310, 14200867, 14207392, 14457582, 14483774, 14937373, 14993395, 15567108, 15828855,
    16336883, 16348191, 16396935, 16618648, 16629571, 16635911, 16704320]

def sC : List Nat := [9055729, 9194917, 9761447, 9894057, 10089779, 10209375, 10466529, 10536687, 10655196, 10978517, 11029614, 11435653,
    11473672, 12237271, 12333786, 12597269, 12928992, 13674341, 13809191, 13920002, 14321820, 14414110, 14480423, 14705922,
    14885417, 15118780, 15189156, 15234715, 15724260, 16054198, 16139524, 16428391, 16511091, 16573072, 16579719]

theorem lo : tailF 40 false 10 143301 100954 sS sC = true := by decide +kernel
theorem a0 : arcF 40 10 80 4028688 2638025 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 40 80 640 143301 1104061 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 40 640 5120 143301 100954 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 40 5120 40960 42347 16260 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 40 40960 81920 9827 6433 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 40 81920 122880 9827 6433 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 40 122880 159744 9827 6433 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 40 159744 200704 9827 6433 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 40 200704 241664 9827 6433 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 40 241664 259584 42347 16260 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 40 259584 261824 143301 100954 7 5 9 sS sC = true := by decide +kernel
theorem a11 : arcF 40 261824 262064 143301 1104061 6 4 11 sS sC = true := by decide +kernel
theorem a12 : arcF 40 262064 262134 4028688 2638025 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 40 true 10 143301 100954 sS sC = true := by decide +kernel
theorem ps : skipOk false 40 sS = true := by decide +kernel
theorem pc : skipOk true 40 sC = true := by decide +kernel

end S40
end AsIf.Sinf
