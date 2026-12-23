import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 119, 120, 121. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S119

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8627370, 8672088, 8953277, 9200135, 9551322, 10023901, 10112586, 10472251, 10642429, 10703987, 10899022, 11339772,
    11540784, 12324152, 12502957, 12628654, 12897518, 12934213, 14015104, 14515825, 14555987, 14596189, 14788862, 14902947,
    15167333, 15438479, 15499326, 15704607, 16047853, 16150997, 16455093, 16627882, 16674410]

def sC : List Nat := [8799885, 8819687, 9492002, 9544089, 9550914, 9719072, 9960821, 10066027, 10103654, 11065849, 11248608, 11338644,
    11374118, 11976915, 12412394, 12838712, 12924642, 13464634, 13648115, 13771615, 13979480, 14128644, 14790643, 14840630,
    14848171, 14941979, 14968566, 14995113, 15645496, 16045779, 16324237, 16325367, 16529330, 16551096]

theorem lo : tailF 119 false 10 12855 1201 sS sC = true := by decide +kernel
theorem a0 : arcF 119 10 80 3770118 2509127 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 119 80 320 12855 1248136 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 119 320 2560 12855 1158151 8 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 119 2560 10240 12855 1201 9 4 6 sS sC = true := by decide +kernel
theorem a4 : arcF 119 10240 40960 12855 1201 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 119 40960 81920 12855 1201 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 119 81920 122880 12855 1201 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 119 122880 169984 12855 1201 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 119 169984 210944 12855 1201 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 119 210944 251904 12855 1201 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 119 251904 259584 12855 1201 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 119 259584 261824 12855 1158151 8 4 9 sS sC = true := by decide +kernel
theorem a12 : arcF 119 261824 262064 12855 1248136 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 119 262064 262134 3770118 2509127 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 119 true 10 12855 1201 sS sC = true := by decide +kernel
theorem ps : skipOk false 119 sS = true := by decide +kernel
theorem pc : skipOk true 119 sC = true := by decide +kernel

end S119

namespace S120

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8389674, 8583042, 8727870, 9151757, 9179626, 9346217, 9648813, 9661222, 9916192, 10112055, 10380279, 10922448,
    10944480, 11108647, 11137281, 11170819, 11288390, 11333779, 11354536, 11755041, 11915011, 11956115, 12012819, 12122400,
    12719480, 12752014, 12778464, 12785937, 12838480, 13342149, 13519543, 13637278, 13646225, 13973117, 14060162, 14609231,
    14654794, 15168536, 15270644, 15636674, 15693741, 15801027, 15887751, 15918027, 16240545, 16245838, 16608673]

def sC : List Nat := [8740331, 8832002, 9751561, 9931310, 10248876, 10408537, 10584755, 10873193, 10874583, 10993714, 10998135, 11148070,
    11183350, 11378201, 11404480, 11435218, 12152259, 12230197, 12480529, 12890929, 13007861, 13261283, 14306453, 14582035,
    14781710, 14901164, 14913542, 15053976, 15437394, 15969416, 15996394, 16515609, 16550353, 16674967]

theorem lo : tailF 120 false 10 12855 7028 sS sC = true := by decide +kernel
theorem a0 : arcF 120 10 80 1885059 624068 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 120 80 640 12855 624068 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 120 640 2560 12855 534083 8 4 8 sS sC = true := by decide +kernel
theorem a3 : arcF 120 2560 10240 12855 7028 9 4 6 sS sC = true := by decide +kernel
theorem a4 : arcF 120 10240 40960 12855 7028 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 120 40960 81920 12855 7028 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 120 81920 122880 12855 7028 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 120 122880 169984 12855 7028 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 120 169984 210944 12855 7028 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 120 210944 251904 12855 7028 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 120 251904 259584 12855 7028 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 120 259584 261504 12855 534083 8 4 8 sS sC = true := by decide +kernel
theorem a12 : arcF 120 261504 262064 12855 624068 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 120 262064 262134 1885059 624068 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 120 true 10 12855 7028 sS sC = true := by decide +kernel
theorem ps : skipOk false 120 sS = true := by decide +kernel
theorem pc : skipOk true 120 sC = true := by decide +kernel

end S120

namespace S121

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8511700, 8851008, 8963678, 9126034, 9168238, 9584133, 9737904, 10061596, 10073720, 10102663, 10431831, 10460848,
    10533492, 10542664, 10792137, 11076070, 11097249, 11304588, 11521950, 11620789, 12040057, 12377586, 12627332, 12763521,
    13192306, 13226676, 13293355, 13409050, 13452681, 13543173, 13693103, 13702411, 13747911, 13748435, 13766511, 14005018,
    14252498, 15081918, 15148398, 15198049, 15616728, 15712287, 15798445, 15832223, 15994962, 16042837, 16105225, 16124395,
    16212887, 16230042, 16659191, 16775402]

def sC : List Nat := [8511265, 8523811, 8570048, 9007773, 9264787, 9288939, 10007783, 10120761, 10140395, 10215192, 10381108, 10729494,
    10803071, 11340486, 11387479, 11461945, 11518459, 11685903, 11864150, 11953733, 12243291, 12338682, 12444322, 12972312,
    13036690, 13377526, 13451711, 13524448, 13625215, 13686459, 13712570, 13821932, 13831378, 13856915, 13917756, 14546371,
    14685746, 15090696, 15206597, 15280607, 15295071, 15632793, 15772452, 15901271, 16412974, 16529281]

theorem lo : tailF 121 false 10 12855 3514 sS sC = true := by decide +kernel
theorem a0 : arcF 121 10 160 1885059 312034 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 121 160 1280 12855 312034 5 6 10 sS sC = true := by decide +kernel
theorem a2 : arcF 121 1280 10240 12855 222049 8 4 7 sS sC = true := by decide +kernel
theorem a3 : arcF 121 10240 40960 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a4 : arcF 121 40960 81920 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 121 81920 122880 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 121 122880 169984 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 121 169984 210944 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 121 210944 251904 12855 3514 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 121 251904 260864 12855 222049 8 4 7 sS sC = true := by decide +kernel
theorem a10 : arcF 121 260864 261984 12855 312034 5 6 10 sS sC = true := by decide +kernel
theorem a11 : arcF 121 261984 262134 1885059 312034 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 121 true 10 12855 3514 sS sC = true := by decide +kernel
theorem ps : skipOk false 121 sS = true := by decide +kernel
theorem pc : skipOk true 121 sC = true := by decide +kernel

end S121
end AsIf.Sinf
