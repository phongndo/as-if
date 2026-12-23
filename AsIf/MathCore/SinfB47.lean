import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 47, 48, 49. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S47

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8425301, 8445495, 8684634, 8768158, 9028488, 9324415, 9468260, 9542193, 9620967, 9711790, 10393506, 10854880, 11296547,
    11345677, 11496832, 11513190, 11840093, 12297363, 12934137, 13311329, 13845761, 13864961, 14211395, 14247217, 14491928,
    14707002, 14792822, 15930685, 16157911]

def sC : List Nat := [8449039, 9512302, 9663029, 9853311, 9894273, 9956286, 10325559, 10566750, 10803101, 10992829, 11078924, 11142640,
    11209162, 11426047, 11649893, 12337208, 12389065, 12422437, 12643519, 12824330, 12938921, 13538197, 13641502, 13789088,
    14007616, 14150018, 14154772, 14193145, 14341870, 14467652, 14867633, 15437105, 15911270, 16082914, 16140650, 16191219]

theorem lo : tailF 47 false 10 251793 46486 sS sC = true := by decide +kernel
theorem a0 : arcF 47 10 80 1305451 2359109 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 47 80 640 251793 1053658 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 47 640 10240 251793 46486 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 47 10240 51200 19363 7760 7 7 4 sS sC = true := by decide +kernel
theorem a4 : arcF 47 51200 92160 19363 7760 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 47 92160 139264 3843 7760 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 47 139264 169984 3843 7760 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 47 169984 210944 19363 7760 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 47 210944 251904 19363 7760 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 47 251904 261504 251793 46486 6 7 8 sS sC = true := by decide +kernel
theorem a10 : arcF 47 261504 262064 251793 1053658 6 5 11 sS sC = true := by decide +kernel
theorem a11 : arcF 47 262064 262134 1305451 2359109 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 47 true 10 251793 46486 sS sC = true := by decide +kernel
theorem ps : skipOk false 47 sS = true := by decide +kernel
theorem pc : skipOk true 47 sC = true := by decide +kernel

end S47

namespace S48

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8535082, 8546873, 8683557, 9223060, 9337011, 9525991, 9628011, 9905192, 10029240, 10364887, 10565311, 10670857,
    10818489, 10922329, 10981548, 11185452, 11381194, 11827302, 11980901, 12088973, 12326968, 12502473, 12525007, 12595088,
    12605436, 12785800, 13032599, 13109604, 13160187, 13637556, 13727867, 13817007, 13858054, 13902042, 14361390, 14409145,
    14413301, 14449378, 14517960, 14529136, 14579812, 14682894, 14837112, 15934020, 16270840, 16428729, 16543534]

def sC : List Nat := [8724408, 9154534, 9155112, 9190626, 9225010, 9512486, 9843426, 9911546, 9942209, 9960760, 10216048, 10237910, 10592612,
    10650491, 10756187, 10815753, 11263890, 11269546, 11300201, 11330708, 11369289, 11868467, 12490273, 12660937, 12712648,
    13104003, 13354441, 13839142, 13966733, 13997233, 14165266, 14190494, 14741058, 14914669, 15139048, 15191610, 15498790,
    15591164, 16025695, 16132619, 16682473]

theorem lo : tailF 48 false 10 251793 23243 sS sC = true := by decide +kernel
theorem a0 : arcF 48 10 80 4191389 2359109 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 48 80 640 778622 526829 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 48 640 5120 251793 23243 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 48 5120 20480 19363 23243 6 8 5 sS sC = true := by decide +kernel
theorem a4 : arcF 48 20480 61440 19363 3880 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 48 61440 102400 19363 3880 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 48 102400 149504 19363 3880 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 48 149504 190464 19363 3880 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 48 190464 231424 19363 3880 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 48 231424 251904 19363 23243 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 48 251904 261504 251793 23243 6 7 8 sS sC = true := by decide +kernel
theorem a11 : arcF 48 261504 262064 778622 526829 5 6 11 sS sC = true := by decide +kernel
theorem a12 : arcF 48 262064 262134 4191389 2359109 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 48 true 10 251793 23243 sS sC = true := by decide +kernel
theorem ps : skipOk false 48 sS = true := by decide +kernel
theorem pc : skipOk true 48 sC = true := by decide +kernel

end S48

namespace S49

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8469905, 9051289, 9267203, 9324185, 9728266, 10035888, 10044909, 10948618, 10977406, 11001118, 11366239, 12636712,
    13579541, 14099724, 14259932, 14321177, 14482971, 14630716, 14695687, 14936691, 15408021, 15542147, 15748699, 16064639,
    16310240, 16511365]

def sC : List Nat := [8928935, 9101778, 9723548, 9843894, 9909640, 10099496, 10641076, 10878606, 11504993, 11581710, 11684461, 11724784,
    12360694, 12646330, 13112519, 13618770, 14068701, 14136020, 14307690, 14474540, 14643498, 14782689, 14930947, 15235881,
    15406027, 15817776, 15963997, 16706734]

theorem lo : tailF 49 false 10 389311 137518 sS sC = true := by decide +kernel
theorem a0 : arcF 49 10 80 4191389 3275249 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 49 80 320 389311 526829 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 49 320 1280 389311 137518 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 49 1280 5120 114275 23243 5 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 49 5120 20480 44546 23243 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 49 20480 61440 21303 1940 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 49 61440 102400 21303 1940 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 49 102400 149504 21303 1940 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 49 149504 190464 21303 1940 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 49 190464 231424 21303 1940 6 8 3 sS sC = true := by decide +kernel
theorem a10 : arcF 49 231424 257024 44546 23243 7 7 5 sS sC = true := by decide +kernel
theorem a11 : arcF 49 257024 260864 114275 23243 5 7 7 sS sC = true := by decide +kernel
theorem a12 : arcF 49 260864 261824 389311 137518 6 6 9 sS sC = true := by decide +kernel
theorem a13 : arcF 49 261824 262064 389311 526829 5 5 11 sS sC = true := by decide +kernel
theorem a14 : arcF 49 262064 262134 4191389 3275249 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 49 true 10 389311 137518 sS sC = true := by decide +kernel
theorem ps : skipOk false 49 sS = true := by decide +kernel
theorem pc : skipOk true 49 sC = true := by decide +kernel

end S49
end AsIf.Sinf
