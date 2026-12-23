import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 125, 126, 127. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S125

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8526207, 8570800, 8621281, 8628931, 8779393, 8830828, 9149153, 9386897, 9408737, 9509043, 9710159, 9757198, 10364307,
    10372964, 10469428, 10491311, 10709722, 10936319, 11051970, 11529206, 11679262, 12196450, 12320058, 12964297, 12981034,
    13873793, 13873974, 13929903, 14069783, 14198964, 14807717, 14869303, 15688154, 15767777, 15851287, 16078261, 16259843,
    16667829]

def sC : List Nat := [8831696, 8939334, 9401117, 9590144, 9667481, 9721119, 10013829, 10237957, 10326016, 10448289, 10466814, 10641624,
    10725716, 10925351, 10985101, 11065936, 11382106, 11397152, 11657723, 11684130, 11721472, 11899664, 11958521, 12067288,
    12536805, 12569331, 12671815, 12850231, 13036493, 13354165, 13436618, 13466158, 13634173, 14389298, 14504806, 14536082,
    14832712, 15187615, 15282233, 15439295, 15541848, 16108990, 16207307, 16655209, 16740606]

theorem lo : tailF 125 false 10 177126 156017 sS sC = true := by decide +kernel
theorem a0 : arcF 125 10 80 1707933 2218202 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 125 80 320 177126 510269 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 125 320 2560 177126 333143 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 125 2560 10240 21109 71581 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 125 10240 51200 21109 8254 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 125 51200 92160 4601 8254 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 125 92160 139264 4601 8254 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 125 139264 180224 4601 8254 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 125 180224 221184 4601 8254 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 125 221184 257024 21109 8254 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 125 257024 259584 21109 71581 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 125 259584 261824 177126 333143 7 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 125 261824 262064 177126 510269 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 125 262064 262134 1707933 2218202 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 125 true 10 177126 156017 sS sC = true := by decide +kernel
theorem ps : skipOk false 125 sS = true := by decide +kernel
theorem pc : skipOk true 125 sC = true := by decide +kernel

end S125

namespace S126

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8469465, 9072331, 9202505, 9716851, 9722307, 9725851, 9799400, 9832655, 9909075, 10050700, 10641188, 11482902,
    11858914, 12443426, 12604976, 12788831, 12806349, 12917802, 13008802, 13279392, 13502744, 13526567, 14723517, 14965099,
    15146622, 15370456, 15809850, 15875835, 15909898, 15983932, 16300119]

def sC : List Nat := [8515599, 8542244, 8587054, 8766710, 8873980, 9030937, 9337157, 9534345, 9589808, 9673076, 9775605, 10086340, 10507564,
    10520694, 10522990, 10562126, 10870566, 11089515, 11171562, 11332043, 11653753, 11890507, 12590415, 12949836, 13091469,
    13216110, 13310893, 14095123, 14198449, 14249113, 14252964, 14309160, 14600030, 14752895, 14838963, 15059330, 15137303,
    15152456, 15160909, 15367245, 15377613, 15589977, 15668740, 15804473, 15916438, 15996014, 16555918]

theorem lo : tailF 126 false 10 88563 67454 sS sC = true := by decide +kernel
theorem a0 : arcF 126 10 80 1707933 4524967 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 126 80 640 88563 510269 5 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 126 640 10240 88563 67454 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 126 10240 51200 21109 4127 7 7 4 sS sC = true := by decide +kernel
theorem a4 : arcF 126 51200 92160 21109 4127 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 126 92160 139264 21109 4127 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 126 139264 180224 21109 4127 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 126 180224 221184 21109 4127 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 126 221184 251904 21109 4127 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 126 251904 261504 88563 67454 7 5 8 sS sC = true := by decide +kernel
theorem a10 : arcF 126 261504 262064 88563 510269 5 4 11 sS sC = true := by decide +kernel
theorem a11 : arcF 126 262064 262134 1707933 4524967 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 126 true 10 88563 67454 sS sC = true := by decide +kernel
theorem ps : skipOk false 126 sS = true := by decide +kernel
theorem pc : skipOk true 126 sC = true := by decide +kernel

end S126

namespace S127

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8550407, 9005612, 9332268, 9907768, 10001359, 10252037, 10275519, 10631796, 10992564, 11274516, 11580114, 11993163,
    12447527, 12963263, 13163093, 14222255, 14286740, 15249318, 15289443, 15623974, 15745165, 15771549, 15987138, 16237951,
    16270676]

def sC : List Nat := [8460504, 8571406, 8963683, 8965491, 9178798, 9426319, 9522652, 9589995, 9630229, 10149552, 10248035, 10766022,
    11077790, 11178207, 11293835, 11768985, 11966277, 12035023, 12093537, 13177580, 13222774, 13622306, 14051962, 14102454,
    14237356, 14331990, 14469741, 14510957, 14712906, 16000528, 16085953, 16326896, 16546380, 16568188, 16576335, 16748346]

theorem lo : tailF 127 false 10 299416 210853 sS sC = true := by decide +kernel
theorem a0 : arcF 127 10 40 1707933 3116450 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 127 40 160 299416 1109101 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 127 160 1280 299416 210853 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 127 1280 10240 88563 33727 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 127 10240 51200 21109 12618 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 127 51200 81920 21109 12618 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 127 81920 122880 8491 4127 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 127 122880 159744 8491 4127 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 127 159744 200704 21109 12618 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 127 200704 241664 21109 12618 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 127 241664 260864 88563 33727 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 127 260864 261984 299416 210853 6 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 127 261984 262104 299416 1408517 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 127 262104 262134 1707933 3116450 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 127 true 10 299416 210853 sS sC = true := by decide +kernel
theorem ps : skipOk false 127 sS = true := by decide +kernel
theorem pc : skipOk true 127 sC = true := by decide +kernel

end S127
end AsIf.Sinf
