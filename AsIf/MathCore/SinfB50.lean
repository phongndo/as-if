import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 50, 51, 52. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S50

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8503129, 8592121, 9071978, 9596660, 9727534, 9899691, 10018785, 10493989, 10519540, 10589255, 10821475, 10909024,
    11303508, 11385753, 11425549, 11517449, 11605764, 11683766, 11857445, 12148549, 12362237, 12840976, 12964069, 13146651,
    13342927, 13626891, 14128322, 14766684, 14863962, 15356522, 15598910, 15822154, 16110957, 16374926, 16511519, 16757721]

def sC : List Nat := [8431397, 8589281, 8692563, 8858185, 9073473, 9076241, 9517124, 9876365, 10054215, 10245923, 10582782, 10588126,
    10653909, 10682582, 10748162, 10971226, 11136367, 11583855, 11941981, 12702177, 12731954, 12944696, 13030027, 13047613,
    13459608, 13467516, 13569981, 13796503, 14030860, 14167094, 14263750, 14275582, 14665054, 14709936, 15202705, 15279326,
    15487318, 16084538, 16110037, 16111457, 16165218, 16286868, 16362047, 16472780, 16607272]

theorem lo : tailF 50 false 10 458070 68759 sS sC = true := by decide +kernel
theorem a0 : arcF 50 10 160 3733319 3275249 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 50 160 1280 458070 68759 5 6 10 sS sC = true := by decide +kernel
theorem a2 : arcF 50 1280 5120 45516 68759 6 7 7 sS sC = true := by decide +kernel
theorem a3 : arcF 50 5120 20480 45516 23243 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 50 20480 61440 22273 970 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 50 61440 102400 22273 970 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 50 102400 149504 22273 970 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 50 149504 190464 22273 970 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 50 190464 231424 22273 970 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 50 231424 257024 45516 23243 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 50 257024 260864 45516 68759 6 7 7 sS sC = true := by decide +kernel
theorem a11 : arcF 50 260864 261984 458070 68759 5 6 10 sS sC = true := by decide +kernel
theorem a12 : arcF 50 261984 262134 3733319 3275249 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 50 true 10 458070 68759 sS sC = true := by decide +kernel
theorem ps : skipOk false 50 sS = true := by decide +kernel
theorem pc : skipOk true 50 sC = true := by decide +kernel

end S50

namespace S51

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8582571, 8736379, 10223064, 10223454, 10265783, 11235989, 11452623, 11958936, 11994522, 12496509, 12650558, 12828755,
    12967335, 13306614, 13595901, 13851158, 13874957, 13906007, 14003303, 14237894, 14468897, 14516367, 14527146, 14587739,
    14729307, 14742742, 15040424, 15102201, 15345173, 15521801, 15690631, 16244628, 16432032, 16596476]

def sC : List Nat := [8481120, 8900137, 8969205, 9038575, 9550209, 9705705, 9946878, 10116333, 10443397, 10585024, 10669122, 10864753,
    10947665, 11110527, 11258825, 11494597, 11560124, 11564481, 11835156, 11932944, 12020110, 12166604, 12254283, 12292339,
    12529693, 12592567, 12828936, 12870898, 13255043, 13309397, 13693487, 13816433, 13905226, 14087742, 14096988, 14250499,
    14257326, 14302545, 14308790, 14396683, 14467033, 14918553, 15108098, 15412336, 15649193, 15875045, 16046057, 16084444,
    16328885, 16749602]

theorem lo : tailF 51 false 10 229035 68759 sS sC = true := by decide +kernel
theorem a0 : arcF 51 10 80 229035 3504284 5 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 51 80 320 229035 755864 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 51 320 5120 229035 68759 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 51 5120 30720 22758 485 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 51 30720 71680 22758 485 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 51 71680 112640 22758 485 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 51 112640 159744 22758 485 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 51 159744 200704 22758 485 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 51 200704 241664 22758 485 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 51 241664 257024 22758 485 7 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 51 257024 261824 229035 68759 6 6 9 sS sC = true := by decide +kernel
theorem a11 : arcF 51 261824 262104 229035 3504284 7 4 12 sS sC = true := by decide +kernel
theorem a12 : arcF 51 262104 262134 229035 3504284 5 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 51 true 10 229035 68759 sS sC = true := by decide +kernel
theorem ps : skipOk false 51 sS = true := by decide +kernel
theorem pc : skipOk true 51 sC = true := by decide +kernel

end S51

namespace S52

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8418725, 8677522, 9247463, 9646112, 9689213, 10384148, 11265958, 12288906, 12515782, 12606953, 12648400, 12674187,
    12877441, 12974759, 13001706, 13313642, 13324238, 13677651, 13705240, 13728663, 13877649, 14473373, 14554324, 15238081,
    15410806, 15468582, 15872190, 15886347, 15960195, 15976496, 16192239, 16552304, 16684235]

def sC : List Nat := [8398147, 8455807, 9153728, 9399703, 9484698, 9624088, 9680357, 9883146, 10185511, 10356682, 10807584, 10820621,
    11048375, 11323305, 11493163, 11617559, 11844657, 12264171, 12310252, 12458432, 12564954, 13075290, 13143883, 13462568,
    13872776, 13966810, 14067178, 14115396, 14152939, 14155300, 14703745, 14874403, 14980265, 16009813, 16325202, 16355472,
    16555088]

theorem lo : tailF 52 false 10 229035 148897 sS sC = true := by decide +kernel
theorem a0 : arcF 52 10 40 1981177 1752142 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 52 40 320 229035 1752142 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 52 320 2560 229035 148897 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 52 2560 10240 11379 68759 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 52 10240 51200 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 52 51200 92160 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 52 92160 139264 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 52 139264 180224 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 52 180224 210944 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 52 210944 251904 11379 485 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 52 251904 259584 11379 68759 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 52 259584 261824 229035 148897 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 52 261824 262104 229035 1752142 6 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 52 262104 262134 1981177 1752142 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 52 true 10 229035 148897 sS sC = true := by decide +kernel
theorem ps : skipOk false 52 sS = true := by decide +kernel
theorem pc : skipOk true 52 sC = true := by decide +kernel

end S52
end AsIf.Sinf
