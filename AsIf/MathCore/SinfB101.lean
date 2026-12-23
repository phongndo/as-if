import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 101, 102, 103. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S101

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8498166, 8723487, 9217487, 9625022, 11136615, 11160404, 11351267, 11778537, 11800077, 11896848, 11967799, 12266823,
    12590176, 12661302, 13538269, 13790158, 14354706, 14384046, 14691814, 14746126, 14906082, 15457344, 15650857, 16214195]

def sC : List Nat := [8418136, 8424008, 8615891, 8641346, 8730644, 8836038, 8990126, 9274465, 9392589, 9521684, 9731274, 10640481, 10658816,
    10911137, 10967741, 11071444, 11403104, 11444096, 11675787, 12093258, 12371242, 12390054, 12602336, 13352962, 13433620,
    13729947, 14106082, 14580611, 14857265, 15423245, 15845072, 15900549, 16191190, 16196638, 16277452, 16299873, 16503866]

theorem lo : tailF 101 false 10 653758 180969 sS sC = true := by decide +kernel
theorem a0 : arcF 101 10 80 2142243 7915214 6 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 101 80 640 653758 180969 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 101 640 5120 110851 180969 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 101 5120 20480 11348 29385 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 101 20480 61440 11348 6689 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 101 61440 102400 11348 6689 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 101 102400 139264 11348 6689 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 101 139264 180224 11348 6689 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 101 180224 221184 11348 6689 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 101 221184 251904 11348 29385 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 101 251904 259584 40733 29385 6 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 101 259584 261504 110851 180969 6 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 101 261504 262064 653758 180969 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 101 262064 262134 2142243 7915214 6 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 101 true 10 653758 180969 sS sC = true := by decide +kernel
theorem ps : skipOk false 101 sS = true := by decide +kernel
theorem pc : skipOk true 101 sC = true := by decide +kernel

end S101

namespace S102

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8549721, 8784556, 8925752, 9314180, 9400043, 9740691, 9832138, 9868538, 9960555, 10054216, 10523479, 10859239,
    10859777, 11065526, 11469975, 11695998, 12067588, 12281365, 12295268, 12298033, 12572584, 12597772, 12708810, 13056872,
    13447139, 13817456, 13872163, 13907988, 13961219, 14069087, 14124026, 14753519, 14923472, 14945540, 15072982, 15177988,
    15277310, 15770727, 15952751, 16255358, 16601899, 16688345]

def sC : List Nat := [8435774, 8732196, 8818801, 8819633, 9362225, 9364198, 9723130, 9732919, 10325639, 10888857, 11026066, 11167112,
    11189192, 11388106, 11778065, 11986778, 12218136, 12593366, 12741633, 13073247, 13707671, 14054058, 15251125, 15560451,
    15608512, 15646996, 15672761, 15738140, 16044413, 16115647, 16311545, 16324035, 16391233, 16422186, 16589172, 16688873]

theorem lo : tailF 102 false 10 326879 180969 sS sC = true := by decide +kernel
theorem a0 : arcF 102 10 40 2142243 3957607 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 102 40 160 326879 1815364 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 102 160 1280 326879 180969 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 102 1280 5120 145910 35059 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 102 5120 30720 5674 35059 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 102 30720 71680 5674 1015 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 102 71680 102400 5674 1015 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 102 102400 149504 5674 1015 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 102 149504 190464 5674 1015 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 102 190464 231424 5674 1015 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 102 231424 257024 5674 35059 7 7 5 sS sC = true := by decide +kernel
theorem a11 : arcF 102 257024 260864 145910 35059 6 7 7 sS sC = true := by decide +kernel
theorem a12 : arcF 102 260864 261984 326879 180969 6 5 10 sS sC = true := by decide +kernel
theorem a13 : arcF 102 261984 262104 326879 1815364 6 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 102 262104 262134 2142243 3957607 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 102 true 10 326879 180969 sS sC = true := by decide +kernel
theorem ps : skipOk false 102 sS = true := by decide +kernel
theorem pc : skipOk true 102 sC = true := by decide +kernel

end S102

namespace S103

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8550165, 8850069, 8904913, 8951702, 9240275, 9243268, 9332727, 9752146, 9929592, 9945411, 10017811, 10167143, 10486530,
    10572289, 10578109, 10967638, 11109483, 11588340, 11638409, 11723406, 11767052, 12052994, 12155115, 12396199, 12609670,
    13003195, 13099931, 13155579, 13526808, 13549256, 13758764, 13842348, 13952978, 14018035, 14035457, 14120330, 14595915,
    14667407, 14703529, 14841961, 14891842, 14934816, 15370635, 15645527, 15943065, 16319494, 16684532]

def sC : List Nat := [8635461, 9361711, 9403520, 9537803, 9827494, 10186389, 10783597, 10786171, 11047236, 11112698, 11348524, 11857334,
    11949651, 12126658, 12162297, 12190927, 12736369, 13979395, 14117026, 14601912, 14710595, 14892768, 15198721, 15312665,
    15432380, 15855870, 16087385, 16222832, 16643857]

theorem lo : tailF 103 false 10 326879 253924 sS sC = true := by decide +kernel
theorem a0 : arcF 103 10 80 3049925 907682 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 103 80 640 326879 907682 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 103 640 2560 72955 180969 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 103 2560 10240 72955 35059 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 103 10240 51200 2837 35059 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 103 51200 92160 2837 35059 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 103 92160 139264 2837 18037 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 103 139264 180224 2837 35059 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 103 180224 221184 2837 35059 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 103 221184 251904 2837 35059 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 103 251904 259584 72955 35059 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 103 259584 261504 72955 180969 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 103 261504 262064 326879 907682 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 103 262064 262134 3049925 907682 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 103 true 10 326879 253924 sS sC = true := by decide +kernel
theorem ps : skipOk false 103 sS = true := by decide +kernel
theorem pc : skipOk true 103 sC = true := by decide +kernel

end S103
end AsIf.Sinf
