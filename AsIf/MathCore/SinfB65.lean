import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 65, 66, 67. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S65

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8424685, 8441619, 8535196, 8600135, 9061676, 9255351, 9297478, 9442383, 9542221, 9548995, 10240427, 10375791, 10427144,
    10675393, 10919721, 11131446, 11336131, 11361836, 11668004, 11836566, 12397100, 12476010, 12619046, 12730396, 13316550,
    13348768, 13587752, 13885101, 14046463, 14121946, 14680991, 14820222, 14905195, 14931090, 14993545, 15221777, 15548478,
    15874458, 16119435, 16126926, 16298279, 16343306, 16449587, 16469348]

def sC : List Nat := [8477459, 8593218, 8669164, 8705945, 8800578, 9140364, 9426983, 9577165, 9742560, 9946963, 10106406, 10231162, 10356008,
    10520986, 10622928, 11162191, 11214059, 11225023, 11582267, 11761397, 11782356, 12469251, 12573030, 12712689, 12795855,
    12985649, 13002072, 14077899, 14114622, 14722966, 15041077, 15270879, 15382695, 15440297, 15567268, 15887095, 15999508,
    16357471, 16740172]

theorem lo : tailF 65 false 10 255817 79038 sS sC = true := by decide +kernel
theorem a0 : arcF 65 10 40 255817 590672 2 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 65 40 320 255817 590672 4 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 65 320 2560 255817 79038 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 65 2560 10240 18703 79038 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 65 10240 40960 18703 4226 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 65 40960 81920 18703 4226 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 65 81920 122880 18703 4226 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 65 122880 169984 18703 4226 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 65 169984 210944 18703 4226 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 65 210944 251904 18703 4226 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 65 251904 259584 18703 79038 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 65 259584 261824 255817 79038 5 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 65 261824 262104 255817 590672 4 6 12 sS sC = true := by decide +kernel
theorem a13 : arcF 65 262104 262134 255817 590672 2 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 65 true 10 255817 79038 sS sC = true := by decide +kernel
theorem ps : skipOk false 65 sS = true := by decide +kernel
theorem pc : skipOk true 65 sC = true := by decide +kernel

end S65

namespace S66

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8545182, 8631978, 8700766, 8868591, 8882033, 9658188, 9745972, 9987876, 10455806, 10514565, 10665419, 11016588,
    11106278, 11481778, 11502974, 11982423, 12138736, 12476078, 12713070, 12854229, 13203559, 13236390, 13335468, 13847130,
    13897485, 13971928, 14349277, 14430835, 15086164, 15119036, 15177288, 15400156, 15441855, 15673095, 15751759, 15831319,
    15967148, 16024766, 16352474, 16459307, 16561037, 16569716]

def sC : List Nat := [8523344, 8796578, 8967705, 9155117, 9212443, 9235018, 9272218, 9596996, 11642818, 12118082, 12405087, 12479516,
    12664391, 12841395, 12846016, 12926541, 12996720, 13001068, 13279025, 13289165, 13422974, 13480501, 13532476, 13585992,
    13589976, 13677422, 13707768, 13720817, 13739848, 13951909, 13983257, 14023851, 14059400, 14096658, 14318392, 14646429,
    14745024, 14794005, 14796414, 15124253, 15140437, 15155401, 15581294, 15596596, 15898220, 15920031, 16204320, 16228794,
    16479572, 16645162]

theorem lo : tailF 66 false 10 255817 39519 sS sC = true := by decide +kernel
theorem a0 : arcF 66 10 40 2913841 295336 1 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 66 40 160 255817 295336 3 7 12 sS sC = true := by decide +kernel
theorem a2 : arcF 66 160 640 255817 295336 5 7 10 sS sC = true := by decide +kernel
theorem a3 : arcF 66 640 5120 255817 39519 5 7 8 sS sC = true := by decide +kernel
theorem a4 : arcF 66 5120 20480 18703 39519 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 66 20480 61440 18703 2113 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 66 61440 102400 18703 2113 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 66 102400 149504 18703 2113 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 66 149504 190464 18703 2113 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 66 190464 231424 18703 2113 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 66 231424 257024 18703 39519 7 7 5 sS sC = true := by decide +kernel
theorem a11 : arcF 66 257024 261504 255817 39519 5 7 8 sS sC = true := by decide +kernel
theorem a12 : arcF 66 261504 261984 255817 295336 5 7 10 sS sC = true := by decide +kernel
theorem a13 : arcF 66 261984 262104 255817 295336 3 7 12 sS sC = true := by decide +kernel
theorem a14 : arcF 66 262104 262134 2323169 295336 1 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 66 true 10 255817 39519 sS sC = true := by decide +kernel
theorem ps : skipOk false 66 sS = true := by decide +kernel
theorem pc : skipOk true 66 sC = true := by decide +kernel

end S66

namespace S67

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8615167, 8715511, 9659797, 10553685, 10574801, 10621036, 10849700, 11317121, 11381795, 11960310, 11997606, 12165495,
    12778217, 12814143, 12844223, 13303014, 13328490, 13379559, 13387852, 13633699, 14507596, 15025083, 16182305, 16618606,
    16745032]

def sC : List Nat := [8402977, 8884157, 8969446, 9351315, 9816246, 10179674, 10427137, 10578461, 10738023, 10907048, 10914544, 11174023,
    11180786, 11223586, 11436596, 11515744, 11584941, 11735497, 12149528, 12287412, 12348368, 12810276, 13006930, 13047518,
    13147437, 13454582, 14064386, 14474096, 14487115, 14660041, 14727486, 14738040, 14879482, 14929024, 14985738, 15236808,
    15369339, 15583941, 15629523, 16226617, 16294275, 16440509]

theorem lo : tailF 67 false 10 108149 39519 sS sC = true := by decide +kernel
theorem a0 : arcF 67 10 80 108149 147668 0 7 14 sS sC = true := by decide +kernel
theorem a1 : arcF 67 80 640 108149 147668 3 8 11 sS sC = true := by decide +kernel
theorem a2 : arcF 67 640 5120 108149 147668 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 67 5120 20480 29111 10408 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 67 20480 61440 8295 10408 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 67 61440 102400 8295 10408 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 67 102400 139264 8295 10408 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 67 139264 180224 8295 10408 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 67 180224 221184 8295 10408 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 67 221184 251904 29111 10408 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 67 251904 259584 29111 39519 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 67 259584 261504 108149 147668 6 7 8 sS sC = true := by decide +kernel
theorem a12 : arcF 67 261504 262064 108149 147668 3 8 11 sS sC = true := by decide +kernel
theorem a13 : arcF 67 262064 262134 108149 147668 0 7 14 sS sC = true := by decide +kernel
theorem hi : tailF 67 true 10 108149 39519 sS sC = true := by decide +kernel
theorem ps : skipOk false 67 sS = true := by decide +kernel
theorem pc : skipOk true 67 sC = true := by decide +kernel

end S67
end AsIf.Sinf
