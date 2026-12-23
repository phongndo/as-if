import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 113, 114, 115. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S113

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8396584, 8738367, 9471724, 10096441, 10271890, 10367129, 10434484, 10527737, 10592407, 11219780, 11266274, 11466054,
    11588482, 11902778, 11963786, 13203251, 13211163, 13330274, 13620098, 13677642, 13696494, 13968510, 13999722, 14588448,
    14948039, 15354457, 15420104, 15490262, 15717774, 15718229, 16078459, 16135229, 16222579, 16451533, 16505728]

def sC : List Nat := [8642761, 8797061, 9025532, 9134047, 9486448, 9579926, 9628537, 9766141, 9791929, 10064258, 10289668, 10412813,
    10794503, 10805330, 10810674, 10926296, 11228968, 11333546, 11789673, 11815336, 12701530, 12814012, 13233988, 13614372,
    13738813, 13759881, 13876145, 13968418, 14003583, 14184699, 14210547, 14323243, 14397967, 14447657, 14612446, 14688136,
    14915665, 15023994, 15382038, 15481644, 15809515, 16563698, 16630993]

theorem lo : tailF 113 false 10 822720 309721 sS sC = true := by decide +kernel
theorem a0 : arcF 113 10 80 7617366 1132441 4 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 113 80 320 203278 309721 4 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 113 320 2560 203278 106443 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 113 2560 10240 87227 9608 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 113 10240 51200 755 9608 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 113 51200 81920 755 9608 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 113 81920 122880 755 9608 6 8 4 sS sC = true := by decide +kernel
theorem a7 : arcF 113 122880 169984 755 9608 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 113 169984 210944 755 9608 6 8 4 sS sC = true := by decide +kernel
theorem a9 : arcF 113 210944 251904 755 9608 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 113 251904 259584 87227 9608 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 113 259584 261824 203278 106443 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 113 261824 262064 203278 309721 4 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 113 262064 262134 7617366 1132441 4 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 113 true 10 822720 309721 sS sC = true := by decide +kernel
theorem ps : skipOk false 113 sS = true := by decide +kernel
theorem pc : skipOk true 113 sC = true := by decide +kernel

end S113

namespace S114

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8995325, 9006204, 9221957, 9233525, 9471471, 9535921, 9940252, 9953955, 10006566, 10038781, 10070898, 10173624,
    10309859, 10350764, 10352933, 10621806, 10657853, 10817251, 10872685, 11423040, 11523546, 11610172, 12004900, 12101180,
    12196542, 12301074, 12330615, 12580735, 12696921, 13374231, 13613681, 13649863, 13687510, 14012735, 14397411, 14986577,
    15363737, 15603973, 15935514, 16257898, 16675281, 16698282]

def sC : List Nat := [8710462, 8723610, 8840437, 9353618, 9469012, 9612398, 9675119, 9677570, 9811832, 9981598, 10055971, 10659792, 10698394,
    10788935, 11096707, 11114589, 11180244, 11196481, 11259185, 11272805, 11501867, 11570534, 11944870, 12008103, 12307674,
    12687383, 12982585, 13074274, 13326191, 13365307, 13394675, 13414574, 13537493, 13616669, 13836526, 14004697, 14255013,
    14579819, 14727295, 15604698, 15705755, 15852275, 15990308, 16129074, 16376924, 16668107]

theorem lo : tailF 114 false 10 411360 309721 sS sC = true := by decide +kernel
theorem a0 : arcF 114 10 80 3808683 1132441 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 114 80 640 411360 1132441 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 114 640 5120 101639 106443 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 114 5120 30720 87227 4804 6 8 5 sS sC = true := by decide +kernel
theorem a4 : arcF 114 30720 61440 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 114 61440 92160 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 114 92160 122880 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 114 122880 169984 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 114 169984 200704 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 114 200704 231424 755 4804 6 8 3 sS sC = true := by decide +kernel
theorem a10 : arcF 114 231424 257024 87227 4804 6 8 5 sS sC = true := by decide +kernel
theorem a11 : arcF 114 257024 261504 101639 106443 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 114 261504 262064 411360 1132441 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 114 262064 262134 3808683 1132441 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 114 true 10 411360 309721 sS sC = true := by decide +kernel
theorem ps : skipOk false 114 sS = true := by decide +kernel
theorem pc : skipOk true 114 sC = true := by decide +kernel

end S114

namespace S115

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8993831, 9015089, 9030177, 9155541, 9606168, 10096295, 10271508, 10328262, 10346762, 10367038, 10594349, 10764038,
    10894612, 10973250, 11494924, 11515007, 11526005, 11815591, 11834400, 11888502, 12635004, 12830586, 13053822, 13170434,
    13469406, 14004112, 14199056, 14371934, 14404691, 14576052, 14730502, 15334623, 15363276, 15480738, 15760566]

def sC : List Nat := [8639412, 8786877, 8943593, 9232802, 10058152, 10161816, 10400691, 10421676, 10759683, 11170767, 11384355, 12272550,
    12422978, 12675036, 12824288, 13326073, 13555619, 13572187, 13804917, 14418495, 14442519, 14509065, 14560770, 14625382,
    14630548, 14659519, 15117038, 15451491, 15684104, 16058054, 16230447, 16481805, 16713627]

theorem lo : tailF 115 false 10 205680 104041 sS sC = true := by decide +kernel
theorem a0 : arcF 115 10 80 1338121 1132441 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 115 80 320 205680 1132441 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 115 320 2560 205680 104041 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 115 2560 10240 101639 2402 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 115 10240 30720 101639 2402 5 9 4 sS sC = true := by decide +kernel
theorem a5 : arcF 115 30720 61440 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a6 : arcF 115 61440 92160 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a7 : arcF 115 92160 122880 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a8 : arcF 115 122880 159744 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a9 : arcF 115 159744 190464 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a10 : arcF 115 190464 231424 755 2402 5 9 3 sS sC = true := by decide +kernel
theorem a11 : arcF 115 231424 251904 101639 2402 5 9 4 sS sC = true := by decide +kernel
theorem a12 : arcF 115 251904 259584 101639 2402 6 7 6 sS sC = true := by decide +kernel
theorem a13 : arcF 115 259584 261824 205680 104041 7 5 9 sS sC = true := by decide +kernel
theorem a14 : arcF 115 261824 262064 205680 1132441 6 5 11 sS sC = true := by decide +kernel
theorem a15 : arcF 115 262064 262134 1338121 1132441 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 115 true 10 205680 104041 sS sC = true := by decide +kernel
theorem ps : skipOk false 115 sS = true := by decide +kernel
theorem pc : skipOk true 115 sC = true := by decide +kernel

end S115
end AsIf.Sinf
