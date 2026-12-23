import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 128, 129, 130. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S128

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8615633, 9251902, 9291422, 9531768, 10081588, 10090599, 10121261, 10515153, 10717128, 10747906, 10829680, 11658711,
    12148133, 12160797, 12203485, 12312115, 12403782, 12456067, 12459534, 13319856, 13464139, 13760211, 13880303, 13966719,
    15420586, 15978823, 16276032, 16452641, 16748119]

def sC : List Nat := [8830759, 8918330, 9168819, 9780080, 9915520, 9934083, 9997685, 10108180, 10342556, 10616198, 10639066, 10687133,
    10741570, 10992598, 11182323, 11779809, 11855400, 11922560, 12370213, 12420877, 12703286, 12903463, 12924663, 13048082,
    13113965, 13678052, 13893854, 13950388, 14103842, 14117444, 14676212, 14870755, 15146100, 15230129, 15504418, 15636449,
    15729234, 15883161, 16258386, 16274992, 16339895, 16370375, 16432446, 16515402]

theorem lo : tailF 128 false 10 149708 61145 sS sC = true := by decide +kernel
theorem a0 : arcF 128 10 160 7940833 1558225 4 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 128 160 640 149708 61145 6 4 10 sS sC = true := by decide +kernel
theorem a2 : arcF 128 640 10240 149708 61145 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 128 10240 40960 27418 6309 7 7 4 sS sC = true := by decide +kernel
theorem a4 : arcF 128 40960 81920 14800 6309 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 128 81920 122880 14800 6309 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 128 122880 169984 14800 6309 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 128 169984 210944 14800 6309 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 128 210944 251904 27418 6309 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 128 251904 261504 149708 61145 7 6 8 sS sC = true := by decide +kernel
theorem a10 : arcF 128 261504 261984 149708 61145 6 4 10 sS sC = true := by decide +kernel
theorem a11 : arcF 128 261984 262134 7940833 1558225 4 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 128 true 10 149708 61145 sS sC = true := by decide +kernel
theorem ps : skipOk false 128 sS = true := by decide +kernel
theorem pc : skipOk true 128 sC = true := by decide +kernel

end S128

namespace S129

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8521503, 8899434, 8916079, 9218982, 9848141, 9919992, 10116393, 10387785, 10600063, 10690583, 10732947, 10801967,
    11006817, 11712035, 12309775, 12834366, 12856038, 13332458, 13653424, 13756382, 14331099, 14530931, 14699397, 14975735,
    15312773, 15508631, 15547391, 16444976, 16460930]

def sC : List Nat := [8946377, 9073941, 9232848, 9896914, 10120561, 10138823, 10287345, 10855967, 10937209, 11061683, 11196748, 11233656,
    11341732, 11402767, 11454639, 11603241, 11876041, 11913406, 12102452, 12383559, 12436766, 12657389, 13163208, 13310503,
    13469563, 13472607, 13480539, 13608726, 13652052, 13694048, 13810577, 13842838, 13951747, 14087887, 14215198, 14604301,
    14678959, 15169297, 15498099, 15539316, 15754691, 15863357, 15981667]

theorem lo : tailF 129 false 10 74854 61145 sS sC = true := by decide +kernel
theorem a0 : arcF 129 10 80 74854 1558225 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 129 80 320 74854 1333663 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 129 320 5120 74854 61145 7 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 129 5120 20480 13709 33727 8 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 129 20480 61440 13709 6309 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 129 61440 102400 7400 6309 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 129 102400 139264 7400 6309 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 129 139264 169984 13709 6309 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 129 169984 210944 7400 6309 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 129 210944 251904 13709 6309 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 129 251904 259584 13709 61145 7 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 129 259584 261824 74854 61145 7 4 9 sS sC = true := by decide +kernel
theorem a12 : arcF 129 261824 262064 74854 1333663 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 129 262064 262134 74854 1558225 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 129 true 10 74854 61145 sS sC = true := by decide +kernel
theorem ps : skipOk false 129 sS = true := by decide +kernel
theorem pc : skipOk true 129 sC = true := by decide +kernel

end S129

namespace S130

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8401382, 8415744, 8438521, 8485640, 9208853, 9403189, 9535759, 9618691, 9620248, 9688211, 10277184, 10602314, 10958634,
    11024030, 11645471, 11723132, 11733921, 12245843, 12298232, 12629311, 13114982, 13195397, 13593047, 13826882, 14091900,
    14253993, 14355392, 14437868, 14580561, 14882605, 14921351, 14950496, 15371501, 15372399, 16534489]

def sC : List Nat := [8566369, 8887364, 8965644, 9135267, 9286192, 9580695, 10087121, 10385593, 10457218, 10506341, 10899617, 11074899,
    11455169, 11671530, 11811458, 11853630, 12440004, 12502794, 12739876, 13049158, 13351405, 13388857, 13520967, 13740272,
    13980452, 16087162, 16361241, 16398579, 16667211, 16677084]

theorem lo : tailF 130 false 10 37427 23718 sS sC = true := by decide +kernel
theorem a0 : arcF 130 10 40 1595652 3153877 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 130 40 320 37427 1558225 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 130 320 1280 37427 1071674 8 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 130 1280 10240 37427 23718 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 130 10240 40960 13709 23718 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 130 40960 81920 3700 10009 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 130 81920 122880 3700 10009 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 130 122880 159744 3700 10009 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 130 159744 200704 3700 10009 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 130 200704 241664 3700 10009 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 130 241664 260864 37427 23718 8 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 130 260864 261824 37427 1071674 8 4 9 sS sC = true := by decide +kernel
theorem a12 : arcF 130 261824 262104 37427 1558225 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 130 262104 262134 1595652 3153877 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 130 true 10 37427 23718 sS sC = true := by decide +kernel
theorem ps : skipOk false 130 sS = true := by decide +kernel
theorem pc : skipOk true 130 sC = true := by decide +kernel

end S130
end AsIf.Sinf
