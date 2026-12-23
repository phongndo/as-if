import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 86, 87, 88. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S86

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8985338, 9501368, 9764711, 9809646, 9988419, 10161178, 10182174, 10234102, 10255636, 10620274, 11420011, 11632197,
    11653754, 12420701, 12466902, 12497079, 12797314, 12917701, 13035643, 13043992, 13291486, 13297186, 13415615, 13495365,
    13689810, 13692144, 13917878, 14221006, 14581358, 14904424, 15049825, 15123000, 15236738, 15273725, 15490255, 15677468,
    15705313, 15736103, 15760806, 15849966, 16713423]

def sC : List Nat := [8454728, 8617610, 8693852, 9064887, 9077099, 9174600, 9217633, 9315023, 9432168, 9564188, 9609289, 9648916, 9683300,
    9721544, 10244616, 11373281, 11907954, 12019247, 12108006, 12303672, 12330604, 12717831, 12758586, 12784933, 12812750,
    12905498, 13013741, 13364698, 13364962, 13490749, 13527099, 13683160, 13721147, 13846081, 14152769, 14539571, 14696334,
    15496823, 16011176, 16170678]

theorem lo : tailF 86 false 10 68285 58584 sS sC = true := by decide +kernel
theorem a0 : arcF 86 10 80 3668366 400009 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 86 80 640 68285 400009 4 7 11 sS sC = true := by decide +kernel
theorem a2 : arcF 86 640 5120 68285 195154 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 86 5120 30720 9701 58584 8 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 86 30720 71680 9701 378 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 86 71680 112640 9701 378 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 86 112640 159744 9701 378 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 86 159744 200704 9701 378 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 86 200704 241664 9701 378 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 86 241664 257024 9701 58584 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 86 257024 261504 68285 195154 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 86 261504 262064 68285 400009 4 7 11 sS sC = true := by decide +kernel
theorem a12 : arcF 86 262064 262134 3668366 400009 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 86 true 10 68285 58584 sS sC = true := by decide +kernel
theorem ps : skipOk false 86 sS = true := by decide +kernel
theorem pc : skipOk true 86 sC = true := by decide +kernel

end S86

namespace S87

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8546112, 8703729, 8718435, 8808116, 8862056, 9597459, 9699053, 9718833, 9724300, 9758184, 9994139, 10295260, 10938655,
    10985332, 11074305, 11197719, 11210421, 11728459, 11977153, 12079230, 12141244, 12381839, 12445632, 12472028, 12730490,
    12954281, 13111822, 13320614, 13744183, 13791628, 13850053, 13910547, 14081940, 14318177, 14547887, 14893648, 14949176,
    14958307, 15142404, 15161108, 15224897, 15349180, 15374502, 15545331, 16006158, 16193215, 16348213, 16595899, 16729998]

def sC : List Nat := [8435632, 8538071, 8641432, 8831087, 9299445, 9375479, 9509316, 9531965, 9824981, 9868071, 10048816, 10445886, 10668048,
    11160983, 11195815, 11217325, 11401072, 12646269, 12705325, 13055317, 13093113, 13362209, 13374881, 13649568, 13713357,
    13753746, 13817919, 13852706, 14141708, 14329767, 14425335, 14552429, 15017420, 15053074, 15781556, 16035231, 16149111,
    16557951]

theorem lo : tailF 87 false 10 234147 165862 sS sC = true := by decide +kernel
theorem a0 : arcF 87 10 40 1834183 400009 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 87 40 640 1834183 400009 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 87 640 2560 68285 165862 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 87 2560 10240 68285 29292 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 87 10240 30720 9701 29292 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 87 30720 71680 9701 189 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 87 71680 112640 9701 189 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 87 112640 159744 9701 189 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 87 159744 200704 9701 189 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 87 200704 241664 9701 189 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 87 241664 259584 68285 29292 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 87 259584 261504 68285 165862 6 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 87 261504 262104 1834183 400009 5 6 12 sS sC = true := by decide +kernel
theorem a13 : arcF 87 262104 262134 1834183 400009 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 87 true 10 234147 165862 sS sC = true := by decide +kernel
theorem ps : skipOk false 87 sS = true := by decide +kernel
theorem pc : skipOk true 87 sC = true := by decide +kernel

end S87

namespace S88

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8949010, 9230581, 9858271, 9976039, 10048347, 10678714, 10799547, 10906764, 11206484, 11494765, 11525266, 11599611,
    11878371, 12553468, 12599606, 12882934, 12964586, 13700085, 13753085, 13776139, 14595093, 14615941, 15017479, 15065967,
    15147096, 15162638, 15235539]

def sC : List Nat := [8477788, 8561286, 8739036, 8806277, 9074532, 9170370, 9447912, 9957385, 9980144, 10026421, 10051295, 10315786,
    10381647, 10467767, 10528599, 10560804, 10825031, 11032148, 11129693, 11176260, 11304016, 11385723, 11563285, 11907574,
    11931669, 12058196, 12159342, 12515633, 12849464, 13065831, 13162497, 13421557, 14075511, 14233311, 14880836, 15682992,
    15935769, 16054211, 16473797, 16623867]

theorem lo : tailF 88 false 10 717087 400009 sS sC = true := by decide +kernel
theorem a0 : arcF 88 10 40 1834183 4785462 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 88 40 320 717087 1117096 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 88 320 5120 317078 82931 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 88 5120 30720 53639 14646 6 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 88 30720 71680 9701 4945 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 88 71680 112640 9701 4945 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 88 112640 159744 9701 4945 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 88 159744 200704 9701 4945 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 88 200704 241664 9701 4945 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 88 241664 259584 68285 14646 6 7 6 sS sC = true := by decide +kernel
theorem a10 : arcF 88 259584 261824 317078 82931 6 6 9 sS sC = true := by decide +kernel
theorem a11 : arcF 88 261824 262104 717087 1117096 5 5 12 sS sC = true := by decide +kernel
theorem a12 : arcF 88 262104 262134 1834183 4785462 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 88 true 10 717087 400009 sS sC = true := by decide +kernel
theorem ps : skipOk false 88 sS = true := by decide +kernel
theorem pc : skipOk true 88 sC = true := by decide +kernel

end S88
end AsIf.Sinf
