import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 17, 18, 19. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S17

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8713242, 9154627, 9234778, 9862162, 9879567, 10051002, 10211957, 10284430, 10931870, 11675022, 11748623, 11961041,
    12341972, 12360362, 12845518, 12951032, 13125270, 13149760, 13282159, 13308622, 13531795, 13599194, 13932682, 13990280,
    14253036, 14810508, 14975526, 15336675, 15530663, 15590864, 16161307, 16230772, 16465499, 16528747, 16584143]

def sC : List Nat := [8425850, 8852891, 9052612, 9182476, 9291314, 9341604, 9813984, 10196396, 10227689, 10288197, 10579483, 10595747,
    10668206, 11892106, 12029368, 12217264, 12238180, 12492116, 12898670, 12940336, 13078734, 13085140, 13522132, 13594282,
    13618221, 14126678, 14141517, 14474572, 15200641, 15367707, 15756185, 16045672, 16161128, 16341758, 16456606, 16494139,
    16747041]

theorem lo : tailF 17 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 17 10 40 2470649 1647099 6 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 17 40 320 1 823549 4 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 17 320 1280 1 823549 7 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 17 1280 10240 1 823549 9 4 7 sS sC = true := by decide +kernel
theorem a4 : arcF 17 10240 51200 1 823549 12 2 4 sS sC = true := by decide +kernel
theorem a5 : arcF 17 51200 92160 1 823549 12 2 4 sS sC = true := by decide +kernel
theorem a6 : arcF 17 92160 139264 1 823549 12 2 4 sS sC = true := by decide +kernel
theorem a7 : arcF 17 139264 180224 1 823549 12 2 4 sS sC = true := by decide +kernel
theorem a8 : arcF 17 180224 221184 1 823549 13 1 3 sS sC = true := by decide +kernel
theorem a9 : arcF 17 221184 251904 1 823549 12 2 4 sS sC = true := by decide +kernel
theorem a10 : arcF 17 251904 260864 1 823549 9 4 7 sS sC = true := by decide +kernel
theorem a11 : arcF 17 260864 261824 1 823549 7 4 9 sS sC = true := by decide +kernel
theorem a12 : arcF 17 261824 262104 1 823549 4 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 17 262104 262134 2470649 1647099 6 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 17 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 17 sS = true := by decide +kernel
theorem pc : skipOk true 17 sC = true := by decide +kernel

end S17

namespace S18

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8424069, 8573797, 8975285, 9048293, 9796207, 9850892, 9879327, 10091823, 10304065, 10636377, 12035727, 12511040,
    13426144, 13775568, 13911336, 14116879, 14480255, 15501411, 16428625, 16552895]

def sC : List Nat := [8853392, 8870332, 9065105, 9236794, 9568639, 9872304, 9900363, 9934854, 10005024, 10072313, 10186169, 10468757,
    11101081, 11140836, 11206197, 11316205, 11471042, 11549815, 11591638, 11645393, 11988742, 12158171, 12163579, 12783990,
    13137561, 13379253, 13403993, 13455247, 13624943, 14162227, 15083818, 15320481, 15739319, 15739969, 16037456, 16635343]

theorem lo : tailF 18 false 10 411775 411774 sS sC = true := by decide +kernel
theorem a0 : arcF 18 10 80 2470649 2058874 6 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 18 80 320 411775 411774 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 18 320 1280 1 411774 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 18 1280 10240 1 411774 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 18 10240 40960 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a5 : arcF 18 40960 81920 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a6 : arcF 18 81920 122880 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a7 : arcF 18 122880 169984 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a8 : arcF 18 169984 210944 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a9 : arcF 18 210944 251904 1 411774 11 3 4 sS sC = true := by decide +kernel
theorem a10 : arcF 18 251904 260864 1 411774 8 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 18 260864 261824 1 411774 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 18 261824 262064 411775 411774 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 18 262064 262134 2470649 2058874 6 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 18 true 10 411775 411774 sS sC = true := by decide +kernel
theorem ps : skipOk false 18 sS = true := by decide +kernel
theorem pc : skipOk true 18 sC = true := by decide +kernel

end S18

namespace S19

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8496852, 9349745, 9846892, 10348380, 10914338, 11287713, 11354654, 11940552, 12287054, 12371173, 12557947, 12780605,
    12955337, 13449158, 13585240, 13897123, 13949203, 14103606, 14334793, 14337950, 14514690, 15085315, 15233565, 15270694,
    15637998, 15760651, 15838691, 15865113, 16168056, 16365605, 16478331, 16487283, 16719315]

def sC : List Nat := [8432035, 8520593, 8773332, 9133966, 9444305, 9878899, 10259470, 10636628, 11017691, 11630330, 11935912, 12322451,
    12444193, 12661169, 12665738, 13149149, 13290556, 13578407, 13882328, 13999751, 14522002, 14659685, 14700246, 15086610,
    15151157, 15299533, 15332756, 16358123, 16421896]

theorem lo : tailF 19 false 10 411775 205887 sS sC = true := by decide +kernel
theorem a0 : arcF 19 10 80 2470649 1029437 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 19 80 320 411775 1029437 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 19 320 1280 1 205887 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 19 1280 10240 1 205887 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 19 10240 40960 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a5 : arcF 19 40960 81920 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a6 : arcF 19 81920 122880 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a7 : arcF 19 122880 169984 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a8 : arcF 19 169984 210944 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a9 : arcF 19 210944 251904 1 205887 10 4 4 sS sC = true := by decide +kernel
theorem a10 : arcF 19 251904 260864 1 205887 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 19 260864 261824 1 205887 5 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 19 261824 262064 411775 1029437 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 19 262064 262134 2470649 1029437 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 19 true 10 411775 205887 sS sC = true := by decide +kernel
theorem ps : skipOk false 19 sS = true := by decide +kernel
theorem pc : skipOk true 19 sC = true := by decide +kernel

end S19
end AsIf.Sinf
