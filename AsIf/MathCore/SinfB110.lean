import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 110, 111, 112. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S110

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8777294, 8840580, 8919411, 9376448, 9416999, 9468761, 9514806, 9563634, 9637640, 9764927, 9931930, 10209741, 10265011,
    10651064, 10881406, 11272508, 11330724, 11520512, 11595726, 11622114, 11901849, 12324736, 12558526, 12644074, 12981822,
    13383612, 13534657, 13856247, 14342000, 14600150, 14627862, 14695944, 14713005, 15171133, 15196098, 15508361, 15573185,
    15701001, 16635896]

def sC : List Nat := [8724089, 8735941, 9156845, 9769055, 9817542, 9984728, 10016380, 10043848, 10141736, 10142355, 10432927, 11195231,
    11555163, 11735714, 11828885, 11939966, 12658704, 13281438, 13508191, 14054568, 14135388, 14172289, 14634870, 15306971,
    15399894, 15509310, 16045960, 16053789, 16777100]

theorem lo : tailF 110 false 10 300113 125659 sS sC = true := by decide +kernel
theorem a0 : arcF 110 10 40 2777881 4529764 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 110 40 320 1025998 725885 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 110 320 2560 300113 125659 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 110 2560 10240 48795 28069 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 110 10240 51200 20726 7343 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 110 51200 81920 6040 7343 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 110 81920 122880 6040 7343 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 110 122880 159744 6040 7343 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 110 159744 200704 6040 7343 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 110 200704 241664 13383 7343 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 110 241664 259584 48795 28069 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 110 259584 261824 300113 125659 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 110 261824 262104 1025998 725885 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 110 262104 262134 2777881 4529764 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 110 true 10 300113 125659 sS sC = true := by decide +kernel
theorem ps : skipOk false 110 sS = true := by decide +kernel
theorem pc : skipOk true 110 sC = true := by decide +kernel

end S110

namespace S111

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8731468, 8956228, 9288488, 9318053, 9865596, 9869644, 10080627, 10344318, 10345506, 10454085, 10598966, 10615618,
    10703436, 10983429, 11073427, 11311438, 11351054, 11499153, 12021982, 12080894, 12374767, 12744322, 12839274, 12852930,
    12967516, 13211278, 13223859, 14195693, 14222394, 14500314, 14630500, 14722346, 15074585, 15360233, 15595458, 15611968,
    15715646, 15946320, 16284238]

def sC : List Nat := [8514023, 8517482, 8544939, 8552597, 9321413, 9653160, 9976332, 10020639, 10052054, 10211681, 10730288, 11304831,
    11544554, 11867840, 12027831, 12379756, 12666226, 12961803, 13329053, 13544848, 13643681, 13700827, 13722811, 13752454,
    13884271, 14153206, 14400162, 14410691, 14668633, 14812393, 14977007, 15015681, 15092154, 15354787, 16225166, 16275201,
    16593433, 16673031]

theorem lo : tailF 111 false 10 512999 212886 sS sC = true := by decide +kernel
theorem a0 : arcF 111 10 80 512999 2264882 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 111 80 1280 512999 212886 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 111 1280 10240 87227 38432 7 6 7 sS sC = true := by decide +kernel
theorem a3 : arcF 111 10240 40960 10363 28069 8 6 4 sS sC = true := by decide +kernel
theorem a4 : arcF 111 40960 81920 10363 7343 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 111 81920 122880 10363 7343 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 111 122880 159744 10363 7343 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 111 159744 200704 10363 7343 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 111 200704 241664 10363 7343 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 111 241664 260864 87227 38432 7 6 7 sS sC = true := by decide +kernel
theorem a10 : arcF 111 260864 262064 512999 212886 5 5 11 sS sC = true := by decide +kernel
theorem a11 : arcF 111 262064 262134 512999 2264882 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 111 true 10 512999 212886 sS sC = true := by decide +kernel
theorem ps : skipOk false 111 sS = true := by decide +kernel
theorem pc : skipOk true 111 sC = true := by decide +kernel

end S111

namespace S112

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8785907, 9189178, 9685786, 9872409, 10172925, 10378254, 10686344, 11086115, 11286819, 11565043, 11729399, 12282598,
    12923735, 13222657, 13374559, 13540774, 13717008, 13978440, 14096058, 14635103, 14939964, 15177635, 15212070, 15395773,
    15426600, 15502954, 15563919, 15825863, 15948068, 15984095, 16422646, 16569074, 16657977, 16673178]

def sC : List Nat := [8866425, 9327407, 9443651, 9448072, 9593342, 9836677, 10268616, 10739033, 10908668, 10954344, 11354744, 11426831,
    11683811, 11803410, 11877639, 12134356, 12274204, 12543833, 12635205, 12909494, 12937662, 13252756, 13280350, 13379406,
    13548598, 13710905, 14176783, 14186672, 14702068, 14770103, 15304370, 15584223, 15617128, 15688519, 15733050, 15743130,
    15787543, 15816273, 15819932, 16073867, 16109688, 16697096, 16761286]

theorem lo : tailF 112 false 10 512999 106443 sS sC = true := by decide +kernel
theorem a0 : arcF 112 10 40 512999 1132441 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 112 40 160 512999 1132441 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 112 160 2560 512999 106443 5 6 10 sS sC = true := by decide +kernel
theorem a3 : arcF 112 2560 30720 87227 19216 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 112 30720 71680 10363 8853 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 112 71680 112640 10363 8853 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 112 112640 149504 10363 8853 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 112 149504 190464 10363 8853 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 112 190464 231424 10363 8853 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 112 231424 259584 87227 19216 6 7 6 sS sC = true := by decide +kernel
theorem a10 : arcF 112 259584 261984 512999 106443 5 6 10 sS sC = true := by decide +kernel
theorem a11 : arcF 112 261984 262104 512999 1132441 5 6 12 sS sC = true := by decide +kernel
theorem a12 : arcF 112 262104 262134 512999 1132441 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 112 true 10 512999 106443 sS sC = true := by decide +kernel
theorem ps : skipOk false 112 sS = true := by decide +kernel
theorem pc : skipOk true 112 sC = true := by decide +kernel

end S112
end AsIf.Sinf
