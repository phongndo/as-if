import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 83, 84, 85. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S83

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8430289, 8545216, 8747348, 8801615, 8932907, 8936903, 9132500, 9136294, 9248869, 9293969, 9346473, 9359799, 9929576,
    10124785, 10153088, 10158768, 10244254, 10591955, 10735814, 11299222, 11344455, 11553408, 11861472, 12120916, 12382554,
    12582390, 13054059, 13075023, 13326608, 13421133, 13722757, 14055323, 14064812, 14081669, 14763446, 15498554, 15721834,
    16089417, 16238132, 16278326, 16352375, 16530324, 16533120, 16536485, 16593794]

def sC : List Nat := [8955245, 8996720, 9306393, 9450460, 9517684, 9556455, 9556754, 9637935, 9807872, 10383828, 10467810, 10604062,
    10613679, 10726338, 10792350, 10826462, 10855642, 11052258, 11645369, 12196875, 12893158, 13085250, 13600548, 13968885,
    14250652, 14562536, 14646306, 14976430, 15143702, 15150710, 15211743, 15229276, 15235087, 15365418, 15394762, 15406516,
    15724972, 16308602, 16514975]

theorem lo : tailF 83 false 10 536579 526878 sS sC = true := by decide +kernel
theorem a0 : arcF 83 10 80 3736651 1600036 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 83 80 320 536579 526878 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 83 320 1280 9701 526878 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 83 1280 5120 9701 458971 9 4 7 sS sC = true := by decide +kernel
theorem a4 : arcF 83 5120 40960 9701 3024 9 5 5 sS sC = true := by decide +kernel
theorem a5 : arcF 83 40960 81920 9701 3024 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 83 81920 122880 9701 3024 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 83 122880 169984 9701 3024 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 83 169984 210944 9701 3024 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 83 210944 251904 9701 3024 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 83 251904 259584 9701 70931 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 83 259584 261824 9701 526878 7 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 83 261824 262064 536579 526878 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 83 262064 262134 3736651 1600036 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 83 true 10 536579 526878 sS sC = true := by decide +kernel
theorem ps : skipOk false 83 sS = true := by decide +kernel
theorem pc : skipOk true 83 sC = true := by decide +kernel

end S83

namespace S84

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8896003, 9103392, 9544909, 9781790, 10000306, 10050337, 10282225, 10492930, 10649892, 10801104, 11334252, 11348133,
    11504518, 11663063, 11997445, 12195102, 12221310, 12361093, 12519548, 12549212, 12951418, 13213028, 13421286, 13574780,
    14071893, 14225976, 14321107, 14807885, 15381919, 15401565, 15428267, 15970667, 16041800]

def sC : List Nat := [8571976, 8801621, 9007164, 9671398, 9875878, 10016161, 10135951, 10300282, 10428429, 10551702, 10709684, 10898600,
    11625408, 11698775, 11736107, 11759923, 11929822, 11993352, 12006478, 12119736, 12391354, 12635208, 12751111, 13084936,
    13326603, 13644282, 13688952, 14072996, 14405740, 14567667, 14765151, 14804996, 14948042, 15126150, 15149902, 15176062,
    15483891, 15555106, 15731938, 15953676, 16335430, 16705983]

theorem lo : tailF 84 false 10 536579 263439 sS sC = true := by decide +kernel
theorem a0 : arcF 84 10 40 6136705 800018 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 84 40 320 2136615 800018 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 84 320 1280 9701 263439 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 84 1280 5120 9701 253738 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 84 5120 20480 9701 40316 9 5 5 sS sC = true := by decide +kernel
theorem a5 : arcF 84 20480 61440 9701 1512 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 84 61440 102400 9701 1512 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 84 102400 149504 9701 1512 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 84 149504 190464 9701 1512 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 84 190464 231424 9701 1512 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 84 231424 257024 9701 40316 9 5 5 sS sC = true := by decide +kernel
theorem a11 : arcF 84 257024 260864 9701 253738 8 5 7 sS sC = true := by decide +kernel
theorem a12 : arcF 84 260864 261824 9701 263439 6 5 9 sS sC = true := by decide +kernel
theorem a13 : arcF 84 261824 262104 2136615 800018 5 6 12 sS sC = true := by decide +kernel
theorem a14 : arcF 84 262104 262134 6136705 800018 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 84 true 10 536579 263439 sS sC = true := by decide +kernel
theorem ps : skipOk false 84 sS = true := by decide +kernel
theorem pc : skipOk true 84 sC = true := by decide +kernel

end S84

namespace S85

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8528862, 8562899, 8823307, 8894142, 9132950, 9407601, 9713157, 9762181, 9790862, 9934045, 10041134, 10123368, 10389780,
    10482734, 10570059, 10670903, 10711167, 10974746, 11187955, 11237322, 11752465, 11832637, 11959698, 12555831, 12607532,
    12628902, 12882013, 13016158, 13029056, 13204078, 13343695, 13709033, 13767647, 13876774, 14271157, 14477843, 14489045,
    15141056, 15265200, 15538751, 15553144, 15794409, 16145589, 16381249, 16490333, 16580642, 16597715]

def sC : List Nat := [8469147, 8576524, 9686713, 10216851, 10298625, 10312720, 10531690, 11484783, 11722479, 11884230, 12438807, 12462488,
    12512754, 12531342, 12583693, 12651085, 12932249, 13417044, 13431721, 13650891, 14135171, 14303329, 14397055, 14783971,
    14805652, 14916278, 15081520, 15131775, 15250196, 15682159, 15821389, 15866765, 15973217, 16043908, 16177932, 16311822,
    16317587, 16342307, 16357803, 16421919]

theorem lo : tailF 85 false 10 136570 126869 sS sC = true := by decide +kernel
theorem a0 : arcF 85 10 80 7336732 400009 3 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 85 80 320 136570 400009 4 7 11 sS sC = true := by decide +kernel
theorem a2 : arcF 85 320 2560 136570 263439 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 85 2560 10240 9701 117168 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 85 10240 51200 9701 756 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 85 51200 81920 9701 756 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 85 81920 122880 9701 756 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 85 122880 169984 9701 756 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 85 169984 210944 9701 756 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 85 210944 251904 9701 756 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 85 251904 259584 9701 117168 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 85 259584 261824 136570 263439 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 85 261824 262064 136570 400009 4 7 11 sS sC = true := by decide +kernel
theorem a13 : arcF 85 262064 262134 7336732 400009 3 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 85 true 10 136570 126869 sS sC = true := by decide +kernel
theorem ps : skipOk false 85 sS = true := by decide +kernel
theorem pc : skipOk true 85 sC = true := by decide +kernel

end S85
end AsIf.Sinf
