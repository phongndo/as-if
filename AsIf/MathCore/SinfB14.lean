import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 14, 15, 16. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S14

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8451866, 8976298, 9343982, 9443613, 9896420, 10084682, 10153904, 10282758, 10314304, 10480288, 10674037, 11491716,
    11748322, 12357743, 12890034, 13072472, 13084959, 13148324, 13258509, 13886284, 14069053, 14313387, 14981817, 15078087,
    15140883, 15146291, 15228352, 15374747, 15645009, 16072530, 16406668, 16482034]

def sC : List Nat := [8472923, 8946392, 9207763, 9336841, 9520850, 9743313, 9839824, 9927458, 9938828, 9979164, 10012997, 10149372, 10788179,
    10793172, 11888516, 11942447, 12016247, 12069614, 13088681, 13460276, 13687006, 13803270, 14351912, 14522805, 14545951,
    15530263, 16176032, 16268536, 16479090, 16525832]

theorem lo : tailF 14 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 14 10 80 1 0 5 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 14 80 640 1 0 8 0 11 sS sC = true := by decide +kernel
theorem a2 : arcF 14 640 5120 1 0 11 0 8 sS sC = true := by decide +kernel
theorem a3 : arcF 14 5120 40960 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a4 : arcF 14 40960 81920 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a5 : arcF 14 81920 122880 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a6 : arcF 14 122880 169984 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a7 : arcF 14 169984 210944 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a8 : arcF 14 210944 251904 1 0 14 0 5 sS sC = true := by decide +kernel
theorem a9 : arcF 14 251904 259584 1 0 13 0 6 sS sC = true := by decide +kernel
theorem a10 : arcF 14 259584 261824 1 6588397 10 2 9 sS sC = true := by decide +kernel
theorem a11 : arcF 14 261824 262104 1 6588397 7 2 12 sS sC = true := by decide +kernel
theorem a12 : arcF 14 262104 262134 1 6588397 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 14 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 14 sS = true := by decide +kernel
theorem pc : skipOk true 14 sC = true := by decide +kernel

end S14

namespace S15

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8612508, 9238889, 9315812, 9461514, 9496979, 9566337, 9807465, 9982384, 10040286, 10062952, 11103783, 11663538,
    12451699, 12659101, 12981623, 13013175, 13013888, 13128681, 13135333, 14120603, 14225710, 14273357, 14372852, 15065914,
    15222206, 15459608, 15468733, 15624121, 15776115, 16463774, 16565273, 16649712]

def sC : List Nat := [8489355, 8901313, 9663772, 9744216, 9923230, 10141843, 10168797, 10643982, 10644835, 11411035, 11473579, 11495016,
    11518636, 11685498, 11767677, 11793668, 11848897, 11985267, 12050074, 12057546, 12392464, 12668532, 12868993, 13184589,
    13372723, 13778003, 13998470, 14380849, 14946089, 15596122, 15616829, 15835239, 16273558, 16376740, 16472857]

theorem lo : tailF 15 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 15 10 80 1 3294198 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 15 80 320 1 3294198 7 3 11 sS sC = true := by decide +kernel
theorem a2 : arcF 15 320 1280 1 3294198 9 2 9 sS sC = true := by decide +kernel
theorem a3 : arcF 15 1280 10240 1 3294198 11 2 7 sS sC = true := by decide +kernel
theorem a4 : arcF 15 10240 51200 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a5 : arcF 15 51200 81920 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a6 : arcF 15 81920 122880 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a7 : arcF 15 122880 169984 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a8 : arcF 15 169984 210944 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a9 : arcF 15 210944 251904 1 0 14 0 4 sS sC = true := by decide +kernel
theorem a10 : arcF 15 251904 259584 1 0 12 0 6 sS sC = true := by decide +kernel
theorem a11 : arcF 15 259584 261824 1 3294198 9 2 9 sS sC = true := by decide +kernel
theorem a12 : arcF 15 261824 262064 1 3294198 7 3 11 sS sC = true := by decide +kernel
theorem a13 : arcF 15 262064 262134 1 3294198 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 15 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 15 sS = true := by decide +kernel
theorem pc : skipOk true 15 sC = true := by decide +kernel

end S15

namespace S16

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9199645, 9789804, 9793769, 11274064, 11670033, 12393100, 12397675, 12788978, 12937996, 13558900, 13639301, 13686004,
    14242096, 14596507, 14711933, 14800443, 14831703, 14939665, 15538261, 15727221, 16257665, 16446594, 16502722]

def sC : List Nat := [8419064, 8469714, 8526851, 9030182, 9725712, 10251151, 10275228, 10633370, 10642549, 10682996, 10684812, 10726126,
    11005614, 11048452, 11312698, 11674644, 11885707, 12172398, 12444357, 12628769, 12680743, 12828869, 12857958, 13025771,
    13317754, 13484318, 13790070, 13870237, 14013227, 14013518, 14497727, 15815019]

theorem lo : tailF 16 false 10 1 0 sS sC = true := by decide +kernel
theorem a0 : arcF 16 10 80 4941298 1647099 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 16 80 640 1 1647099 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 16 640 5120 1 1647099 9 3 8 sS sC = true := by decide +kernel
theorem a3 : arcF 16 5120 20480 1 1647099 12 1 5 sS sC = true := by decide +kernel
theorem a4 : arcF 16 20480 61440 1 0 14 0 3 sS sC = true := by decide +kernel
theorem a5 : arcF 16 61440 102400 1 0 14 0 3 sS sC = true := by decide +kernel
theorem a6 : arcF 16 102400 149504 1 0 14 0 3 sS sC = true := by decide +kernel
theorem a7 : arcF 16 149504 190464 1 0 14 0 3 sS sC = true := by decide +kernel
theorem a8 : arcF 16 190464 231424 1 0 14 0 3 sS sC = true := by decide +kernel
theorem a9 : arcF 16 231424 251904 1 1647099 13 1 4 sS sC = true := by decide +kernel
theorem a10 : arcF 16 251904 260864 1 1647099 10 3 7 sS sC = true := by decide +kernel
theorem a11 : arcF 16 260864 261824 1 1647099 8 3 9 sS sC = true := by decide +kernel
theorem a12 : arcF 16 261824 262064 1 1647099 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 16 262064 262134 4941298 1647099 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 16 true 10 1 0 sS sC = true := by decide +kernel
theorem ps : skipOk false 16 sS = true := by decide +kernel
theorem pc : skipOk true 16 sC = true := by decide +kernel

end S16
end AsIf.Sinf
