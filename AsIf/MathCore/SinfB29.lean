import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 29, 30, 31. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S29

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9831874, 9860159, 10126009, 11007423, 11228300, 11442537, 11533568, 11542159, 11676073, 11795563, 11825336, 11829656,
    12014465, 12330921, 12733212, 13149843, 13162531, 13390738, 13516458, 13645346, 13743337, 13805683, 14207955, 14241333,
    14321459, 14377279, 15273727, 15488483, 15571057, 15977581, 16560644]

def sC : List Nat := [8668930, 8833003, 8841047, 9099088, 9202825, 9269462, 9448540, 10096560, 10204165, 10245816, 10603332, 10636287,
    10668855, 11255065, 11807208, 11886987, 12071387, 12435751, 12810805, 12813160, 12849448, 12944593, 13059627, 13247287,
    13453485, 13958676, 14043260, 14205554, 14349744, 14538418, 14598664, 14707873, 14814850, 15003228, 15215364, 15243488,
    15276446, 15999668, 16087271, 16138750, 16233186, 16258593]

theorem lo : tailF 29 false 10 418812 308429 sS sC = true := by decide +kernel
theorem a0 : arcF 29 10 80 418812 1146053 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 29 80 640 418812 1146053 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 29 640 5120 110383 87663 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 29 5120 20480 22720 42223 8 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 29 20480 61440 3217 19503 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 29 61440 102400 3217 19503 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 29 102400 149504 3217 19503 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 29 149504 190464 3217 19503 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 29 190464 231424 3217 19503 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 29 231424 257024 22720 42223 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 29 257024 261504 110383 87663 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 29 261504 262064 418812 1146053 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 29 262064 262134 418812 1146053 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 29 true 10 418812 308429 sS sC = true := by decide +kernel
theorem ps : skipOk false 29 sS = true := by decide +kernel
theorem pc : skipOk true 29 sC = true := by decide +kernel

end S29

namespace S30

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8571238, 8611359, 8848547, 9433969, 9812977, 9965618, 10028476, 10609335, 10626355, 10822918, 10957605, 10984273,
    11094799, 11253183, 11651080, 11877808, 11927142, 12242973, 12624215, 12702421, 12890865, 13079433, 13229971, 13421278,
    13463473, 13718192, 13779899, 13951593, 14269432, 14388809, 14557418, 14851592, 14854044, 15173430, 15351471, 15698993,
    15719822, 15869376, 16378169, 16453934, 16460120, 16585577, 16586455, 16671165]

def sC : List Nat := [8663400, 9414541, 9639860, 10018103, 10055284, 10608016, 10883311, 11017782, 11297056, 11467548, 11694119, 11888089,
    12185635, 12713129, 12871871, 12983440, 13519851, 14367017, 14439614, 14563289, 14819316, 14963510, 15125911, 15425787,
    15440008, 15504850, 15823219, 15913877, 16170412, 16307780, 16449603]

theorem lo : tailF 30 false 10 209406 99023 sS sC = true := by decide +kernel
theorem a0 : arcF 30 10 40 2501512 3647565 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 30 40 320 209406 1146053 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 30 320 1280 209406 99023 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 30 1280 5120 11360 99023 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 30 5120 20480 11360 30863 8 5 5 sS sC = true := by decide +kernel
theorem a5 : arcF 30 20480 61440 11360 8143 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 30 61440 102400 11360 8143 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 30 102400 139264 11360 8143 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 30 139264 180224 11360 8143 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 30 180224 221184 11360 8143 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 30 221184 251904 11360 8143 8 5 4 sS sC = true := by decide +kernel
theorem a11 : arcF 30 251904 259584 11360 87663 7 6 6 sS sC = true := by decide +kernel
theorem a12 : arcF 30 259584 261824 209406 99023 7 5 9 sS sC = true := by decide +kernel
theorem a13 : arcF 30 261824 262104 209406 1146053 5 5 12 sS sC = true := by decide +kernel
theorem a14 : arcF 30 262104 262134 2501512 3647565 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 30 true 10 209406 99023 sS sC = true := by decide +kernel
theorem ps : skipOk false 30 sS = true := by decide +kernel
theorem pc : skipOk true 30 sC = true := by decide +kernel

end S30

namespace S31

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8591538, 8689518, 8918060, 9521388, 9907130, 10032624, 10182389, 10197192, 10357223, 10909800, 11032032, 11280957,
    11448610, 11588770, 11663101, 11699529, 11703578, 11864755, 11865877, 12002292, 12232945, 12264540, 12820579, 12965511,
    12981363, 13202527, 13203403, 13475248, 13966867, 14287646, 14501042, 14795730, 15190939, 15278963, 16456673, 16521306,
    16590279, 16591832]

def sC : List Nat := [9344926, 9502286, 9536197, 10007625, 10117279, 10268602, 10387465, 10778464, 10934291, 10980836, 11110096, 11315454,
    11411041, 11923573, 12198849, 12268911, 12358871, 12404617, 13273874, 13333263, 13502373, 13693363, 13723136, 13852127,
    14218689, 14240866, 14360485, 14569391, 14838898, 15165246, 15589535, 15773561, 15996958, 16113070, 16269091, 16354817,
    16664482]

theorem lo : tailF 31 false 10 104703 99023 sS sC = true := by decide +kernel
theorem a0 : arcF 31 10 80 1250756 3647565 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 31 80 640 104703 1146053 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 31 640 5120 104703 99023 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 31 5120 30720 5680 64943 8 5 5 sS sC = true := by decide +kernel
theorem a4 : arcF 31 30720 71680 5680 2463 9 5 3 sS sC = true := by decide +kernel
theorem a5 : arcF 31 71680 112640 5680 2463 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 31 112640 159744 5680 2463 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 31 159744 200704 5680 2463 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 31 200704 241664 5680 2463 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 31 241664 257024 5680 64943 8 5 5 sS sC = true := by decide +kernel
theorem a10 : arcF 31 257024 261504 104703 99023 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 31 261504 262064 104703 1146053 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 31 262064 262134 1250756 3647565 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 31 true 10 104703 99023 sS sC = true := by decide +kernel
theorem ps : skipOk false 31 sS = true := by decide +kernel
theorem pc : skipOk true 31 sC = true := by decide +kernel

end S31
end AsIf.Sinf
