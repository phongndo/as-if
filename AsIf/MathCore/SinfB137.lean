import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 137, 138, 139. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S137

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8519309, 9659449, 9780856, 10062992, 10063120, 10097071, 10126444, 10467610, 10529430, 10666781, 10855593, 11122322,
    11208506, 13152684, 13161396, 13267027, 13963616, 14201047, 14207182, 14324690, 14364196, 15538823, 15747472, 15831380,
    16089038, 16232287, 16719694]

def sC : List Nat := [8478372, 8580893, 8659084, 9193950, 9221548, 9250128, 9340379, 9560394, 9894528, 10033015, 10170311, 10293341,
    10370756, 11176108, 11233246, 12049823, 12120576, 12144890, 12172062, 12509871, 12557681, 12739410, 12835586, 13506987,
    13654801, 14221257, 14249299, 14307347, 14579239, 14762480, 14907499, 14972888, 15213658, 15717756, 16146232, 16309527]

theorem lo : tailF 137 false 10 308142 72457 sS sC = true := by decide +kernel
theorem a0 : arcF 137 10 80 308142 72457 6 1 14 sS sC = true := by decide +kernel
theorem a1 : arcF 137 80 640 308142 72457 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 137 640 5120 308142 72457 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 137 5120 20480 18314 17515 8 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 137 20480 61440 799 17515 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 137 61440 102400 799 17515 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 137 102400 149504 799 17515 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 137 149504 190464 799 17515 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 137 190464 231424 799 17515 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 137 231424 257024 18314 17515 8 5 5 sS sC = true := by decide +kernel
theorem a10 : arcF 137 257024 261504 308142 72457 6 7 8 sS sC = true := by decide +kernel
theorem a11 : arcF 137 261504 262064 308142 72457 6 4 11 sS sC = true := by decide +kernel
theorem a12 : arcF 137 262064 262134 308142 72457 6 1 14 sS sC = true := by decide +kernel
theorem hi : tailF 137 true 10 308142 72457 sS sC = true := by decide +kernel
theorem ps : skipOk false 137 sS = true := by decide +kernel
theorem pc : skipOk true 137 sC = true := by decide +kernel

end S137

namespace S138

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8608614, 8790068, 8877622, 8910847, 8939655, 9031411, 9754461, 9785335, 9938951, 10099664, 10301320, 10453806,
    10992276, 11264260, 11430992, 11742891, 11748092, 11802856, 11896647, 12825165, 12859863, 13509981, 14122060, 14452559,
    14983742, 15246261, 16050901, 16065983, 16180049, 16230325, 16261835, 16266520, 16525222, 16725887]

def sC : List Nat := [8584868, 9102838, 9737313, 10105653, 10280919, 10664803, 10695906, 10896671, 10944316, 11156139, 11576359, 12191781,
    12675962, 12706213, 12739658, 12787133, 12827712, 12986210, 13332489, 13575330, 13600948, 13619095, 13788347, 13998462,
    14111016, 14155238, 14163509, 14311178, 14369962, 14895904, 14989643, 15565391, 15733469, 15853020, 15862442, 15878304,
    16188843, 16207394, 16427292, 16499944, 16691112, 16704281]

theorem lo : tailF 138 false 10 154071 72457 sS sC = true := by decide +kernel
theorem a0 : arcF 138 10 80 154071 72457 7 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 138 80 640 154071 72457 7 3 11 sS sC = true := by decide +kernel
theorem a2 : arcF 138 640 2560 154071 72457 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 138 2560 10240 9157 72457 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 138 10240 40960 9157 26672 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 138 40960 81920 9157 8358 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 138 81920 122880 9157 8358 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 138 122880 169984 9157 8358 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 138 169984 210944 9157 8358 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 138 210944 251904 9157 26672 9 5 4 sS sC = true := by decide +kernel
theorem a10 : arcF 138 251904 259584 9157 72457 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 138 259584 261504 154071 72457 7 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 138 261504 262064 154071 72457 7 3 11 sS sC = true := by decide +kernel
theorem a13 : arcF 138 262064 262134 154071 72457 7 0 14 sS sC = true := by decide +kernel
theorem hi : tailF 138 true 10 154071 72457 sS sC = true := by decide +kernel
theorem ps : skipOk false 138 sS = true := by decide +kernel
theorem pc : skipOk true 138 sC = true := by decide +kernel

end S138

namespace S139

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8649701, 8673393, 8842015, 8869593, 8902200, 9242094, 9286907, 9677287, 9721461, 10371272, 10542221, 10734401,
    11152551, 11337576, 11612714, 11905402, 12259504, 12274736, 12784523, 12948894, 13466994, 13827045, 13996913, 14207705,
    14300401, 14329698, 14815200, 14950047, 15251936, 15414396, 15426412, 15429452, 15450654, 15864351, 15992632, 16044459,
    16063206, 16242972, 16425655]

def sC : List Nat := [8461494, 8463317, 8515975, 8582875, 8601786, 8609602, 8685559, 9153710, 9415759, 9493484, 9639451, 9711987, 10024013,
    10143275, 10255377, 10313966, 10919779, 10953746, 11272852, 11288147, 11659744, 11762915, 12309284, 12390792, 13191827,
    13195646, 13382176, 13720900, 13775647, 13857087, 14002691, 14011858, 14062975, 14187240, 14212509, 14775480, 14781208,
    15153702, 15294093, 15331466, 15809888, 16052149, 16095290, 16320565, 16441230, 16461863, 16660819]

theorem lo : tailF 139 false 10 154071 113264 sS sC = true := by decide +kernel
theorem a0 : arcF 139 10 80 154071 8279027 6 1 14 sS sC = true := by decide +kernel
theorem a1 : arcF 139 80 640 154071 113264 7 3 11 sS sC = true := by decide +kernel
theorem a2 : arcF 139 640 2560 154071 113264 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 139 2560 30720 40807 31650 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 139 30720 71680 9157 4179 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 139 71680 112640 9157 4179 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 139 112640 159744 9157 4179 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 139 159744 200704 9157 4179 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 139 200704 241664 9157 4179 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 139 241664 259584 40807 31650 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 139 259584 261504 154071 113264 7 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 139 261504 262064 154071 113264 7 3 11 sS sC = true := by decide +kernel
theorem a12 : arcF 139 262064 262134 154071 8279027 6 1 14 sS sC = true := by decide +kernel
theorem hi : tailF 139 true 10 154071 113264 sS sC = true := by decide +kernel
theorem ps : skipOk false 139 sS = true := by decide +kernel
theorem pc : skipOk true 139 sC = true := by decide +kernel

end S139
end AsIf.Sinf
