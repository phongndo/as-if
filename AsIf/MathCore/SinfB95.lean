import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 95, 96, 97. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S95

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8443556, 8517555, 8557861, 8778040, 9410444, 9513638, 9590554, 9840414, 10352437, 10478211, 10482234, 10584455,
    10834938, 10838141, 10886546, 11236713, 11278133, 11342038, 11849703, 12141956, 12170420, 12273600, 12302884, 12468601,
    13066522, 13708614, 13725385, 14653904, 14669336, 14686950, 15204636, 15456698, 15551340, 15564926, 15902721, 16011385,
    16249804, 16270289, 16416056, 16563746]

def sC : List Nat := [8597081, 8657313, 8775264, 8872668, 9048564, 9088168, 9161123, 9871210, 9914267, 9930777, 10077906, 10311949, 10397140,
    10564385, 10849416, 11024279, 11271295, 11557002, 11883535, 12290548, 12570713, 12600200, 12946611, 12968425, 13273192,
    13617175, 13911848, 14222984, 14315481, 14522804, 14624002, 14957944, 15206311, 15523421, 15723741, 15874774, 15964627,
    16294415, 16312594, 16719095]

theorem lo : tailF 95 false 10 1126547 158273 sS sC = true := by decide +kernel
theorem a0 : arcF 95 10 80 1126547 158273 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 95 80 640 1126547 158273 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 95 640 2560 18636 158273 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 95 2560 10240 18636 27821 7 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 95 10240 40960 18636 9185 8 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 95 40960 81920 9451 9185 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 95 81920 122880 9451 9185 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 95 122880 169984 266 9185 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 95 169984 210944 9451 9185 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 95 210944 251904 18636 9185 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 95 251904 259584 18636 27821 7 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 95 259584 261504 18636 158273 6 7 8 sS sC = true := by decide +kernel
theorem a12 : arcF 95 261504 262064 1126547 158273 5 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 95 262064 262134 1126547 158273 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 95 true 10 1126547 158273 sS sC = true := by decide +kernel
theorem ps : skipOk false 95 sS = true := by decide +kernel
theorem pc : skipOk true 95 sC = true := by decide +kernel

end S95

namespace S96

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8427925, 8824368, 9021227, 9055105, 9120738, 9243632, 9512815, 9533583, 10646343, 11086957, 11091775, 11274025,
    11371643, 11536988, 11553764, 11764390, 11874079, 12029269, 12490833, 12864516, 13039648, 13059126, 13560991, 13610156,
    13671004, 13781039, 14051344, 14976502, 15204215, 15608416, 15704192, 15916687, 16050418, 16085770, 16452481, 16477489,
    16597411, 16604413]

def sC : List Nat := [8715517, 8753735, 8802568, 9255515, 9552555, 9839340, 9948086, 9985327, 10350616, 10427377, 10508833, 11286637,
    11947027, 12038329, 12155611, 12442204, 12487574, 12652760, 12710217, 12789136, 12940578, 12941284, 13185483, 13394851,
    14099902, 14674891, 15055165, 15087340, 15640678, 16059296, 16136048, 16149223]

theorem lo : tailF 96 false 10 484137 158273 sS sC = true := by decide +kernel
theorem a0 : arcF 96 10 40 1126547 642410 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 96 40 320 1126547 642410 6 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 96 320 2560 325864 158273 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 96 2560 10240 9318 130319 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 96 10240 40960 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 96 40960 81920 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 96 81920 122880 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 96 122880 169984 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 96 169984 210944 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 96 210944 251904 9318 9185 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 96 251904 259584 9318 130319 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 96 259584 261824 325864 158273 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 96 261824 262104 1126547 642410 6 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 96 262104 262134 1126547 642410 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 96 true 10 484137 158273 sS sC = true := by decide +kernel
theorem ps : skipOk false 96 sS = true := by decide +kernel
theorem pc : skipOk true 96 sC = true := by decide +kernel

end S96

namespace S97

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8868000, 9049458, 9461015, 9593557, 9604537, 9653359, 9879758, 10544305, 10774373, 11112114, 11124207, 11466978,
    11526512, 11532594, 11664643, 11789241, 11938804, 12400539, 12542207, 12661024, 12839321, 12864501, 12961812, 13003003,
    13116967, 13131730, 13246858, 13314786, 13810595, 13842688, 13870207, 13923873, 14206964, 14822624, 14927941, 15301136,
    15687908, 15736556, 15851298, 15899845, 16051379]

def sC : List Nat := [8638453, 8819631, 9037509, 9249385, 9290564, 9715278, 9952593, 9962161, 10253608, 10874350, 10921863, 11182110,
    11415043, 11589680, 11635818, 11910845, 12512065, 12650488, 12722197, 12834207, 12855819, 12959724, 12976411, 13245127,
    13367000, 13478956, 13801122, 14483104, 14543787, 14818445, 15058015, 15662657, 15811369, 15933510, 16037067, 16555930,
    16724912]

theorem lo : tailF 97 false 10 1126547 321205 sS sC = true := by decide +kernel
theorem a0 : arcF 97 10 80 1126547 321205 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 97 80 640 1126547 321205 6 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 97 640 2560 4659 158273 6 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 97 2560 10240 4659 158273 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 97 10240 40960 4659 23162 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 97 40960 81920 4659 4526 9 5 4 sS sC = true := by decide +kernel
theorem a6 : arcF 97 81920 122880 4659 4526 9 5 4 sS sC = true := by decide +kernel
theorem a7 : arcF 97 122880 169984 4659 4526 9 5 4 sS sC = true := by decide +kernel
theorem a8 : arcF 97 169984 210944 4659 4526 9 5 4 sS sC = true := by decide +kernel
theorem a9 : arcF 97 210944 251904 4659 23162 9 5 4 sS sC = true := by decide +kernel
theorem a10 : arcF 97 251904 259584 4659 158273 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 97 259584 261504 4659 158273 6 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 97 261504 262064 1126547 321205 6 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 97 262064 262134 1126547 321205 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 97 true 10 1126547 321205 sS sC = true := by decide +kernel
theorem ps : skipOk false 97 sS = true := by decide +kernel
theorem pc : skipOk true 97 sC = true := by decide +kernel

end S97
end AsIf.Sinf
