import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 41, 42, 43. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S41

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9004341, 9006387, 9234977, 10390883, 11117285, 11406611, 11808271, 11871625, 12120719, 12669624, 13018302, 13107572,
    13375923, 13629862, 13793112, 13813608, 14010914, 14194019, 14206853, 14325558, 14896443, 15039970, 15273425, 15295128,
    15386785, 15451237, 15607988, 15657088, 15895260, 15897049, 16395984, 16643787, 16713762, 16768467]

def sC : List Nat := [8402654, 8610733, 8676843, 8800221, 9147320, 9557615, 9570353, 9612735, 9961628, 10368155, 10379914, 10670616,
    10837219, 10883417, 10910128, 11063080, 11759884, 12847213, 12905792, 12905974, 12935413, 13481130, 13558871, 14378495,
    14441899, 14857358, 15090836, 15168885, 15504903, 15610172, 15750719, 16103350, 16238136]

theorem lo : tailF 41 false 10 143301 50477 sS sC = true := by decide +kernel
theorem a0 : arcF 41 10 80 2014344 623681 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 41 80 640 143301 623681 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 41 640 5120 143301 50477 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 41 5120 40960 42347 8130 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 41 40960 61440 1697 8130 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 41 61440 102400 1697 8130 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 41 102400 139264 1697 8130 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 41 139264 180224 1697 8130 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 41 180224 221184 1697 8130 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 41 221184 257024 42347 8130 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 41 257024 261504 143301 50477 7 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 41 261504 262064 143301 623681 5 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 41 262064 262134 2014344 623681 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 41 true 10 143301 50477 sS sC = true := by decide +kernel
theorem ps : skipOk false 41 sS = true := by decide +kernel
theorem pc : skipOk true 41 sC = true := by decide +kernel

end S41

namespace S42

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8472879, 8760633, 9881348, 10031870, 10249912, 10798337, 11075191, 11229044, 11280842, 11326327, 11899237, 12095570,
    12692216, 12783217, 12786337, 12933108, 13124566, 13191779, 13294655, 13311020, 13439431, 13788555, 13815144, 13974140,
    14853348, 14878940, 14939658, 15082659, 15333605, 15431248, 15603092, 15978622, 16237031, 16377337]

def sC : List Nat := [8563016, 8585178, 8787928, 8804517, 9113618, 9419147, 9466465, 9905374, 9950946, 10110303, 10625387, 10716128,
    10773730, 10983067, 11140099, 11333713, 11535500, 11791373, 11851049, 11865499, 12655041, 13204719, 13413924, 13502485,
    13944087, 14153421, 14285498, 15091880, 15825035, 16171706, 16411504, 16506538]

theorem lo : tailF 42 false 10 383491 240190 sS sC = true := by decide +kernel
theorem a0 : arcF 42 10 80 1007172 623681 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 42 80 640 1007172 623681 6 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 42 640 2560 143301 96889 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 42 2560 10240 46412 4065 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 42 10240 40960 38282 4065 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 42 40960 81920 38282 4065 6 8 4 sS sC = true := by decide +kernel
theorem a6 : arcF 42 81920 122880 38282 4065 6 8 4 sS sC = true := by decide +kernel
theorem a7 : arcF 42 122880 169984 5762 4065 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 42 169984 210944 38282 4065 6 8 4 sS sC = true := by decide +kernel
theorem a9 : arcF 42 210944 251904 38282 4065 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 42 251904 259584 46412 4065 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 42 259584 261504 143301 96889 6 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 42 261504 262064 1007172 623681 6 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 42 262064 262134 1007172 623681 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 42 true 10 383491 240190 sS sC = true := by decide +kernel
theorem ps : skipOk false 42 sS = true := by decide +kernel
theorem pc : skipOk true 42 sC = true := by decide +kernel

end S42

namespace S43

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8803097, 8938065, 9394299, 9492094, 9596826, 9598242, 9609670, 9688131, 10037998, 10136441, 10368664, 10468089,
    10757480, 11211710, 11242269, 11311090, 11766446, 12125601, 12295251, 12892290, 12908231, 12910614, 12967083, 13142032,
    13224624, 13285511, 13306659, 14052133, 14174879, 14502685, 14699617, 14820902, 14890746, 15321311, 15546663, 15646823,
    15861906, 15862761, 16185858, 16251304, 16372191]

def sC : List Nat := [8632067, 8639492, 9180584, 9755018, 9789252, 9799810, 10157636, 10195437, 10527981, 10648896, 10651539, 10729900,
    10762492, 10925616, 11994497, 12125707, 12262380, 12703103, 12987703, 13148556, 13151593, 13982879, 14170562, 14195307,
    14247170, 14704812, 14850183, 15191913, 15649403, 15895314, 15913603, 15943061, 16418096]

theorem lo : tailF 43 false 10 503586 120095 sS sC = true := by decide +kernel
theorem a0 : arcF 43 10 40 503586 8177471 6 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 43 40 160 503586 120095 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 43 160 1280 503586 120095 6 6 10 sS sC = true := by decide +kernel
theorem a3 : arcF 43 1280 5120 23206 120095 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 43 5120 20480 23206 4065 7 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 43 20480 61440 15076 4065 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 43 61440 102400 15076 4065 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 43 102400 149504 19141 4065 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 43 149504 190464 15076 4065 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 43 190464 231424 15076 4065 6 8 3 sS sC = true := by decide +kernel
theorem a10 : arcF 43 231424 257024 23206 4065 7 6 5 sS sC = true := by decide +kernel
theorem a11 : arcF 43 257024 260864 23206 120095 7 6 7 sS sC = true := by decide +kernel
theorem a12 : arcF 43 260864 261984 503586 120095 6 6 10 sS sC = true := by decide +kernel
theorem a13 : arcF 43 261984 262104 503586 120095 5 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 43 262104 262134 503586 8177471 6 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 43 true 10 503586 120095 sS sC = true := by decide +kernel
theorem ps : skipOk false 43 sS = true := by decide +kernel
theorem pc : skipOk true 43 sC = true := by decide +kernel

end S43
end AsIf.Sinf
