import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 116, 117, 118. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S116

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8639319, 8902064, 9065077, 9148275, 10270611, 10500589, 10808376, 11275819, 11316729, 11450193, 11749603, 11774921,
    11803415, 11837953, 12094478, 12288756, 12473097, 12704847, 12726939, 12825351, 13455416, 13488737, 13807605, 13936668,
    14125730, 14708735, 15169658, 15396092, 15681417, 16237672, 16506352]

def sC : List Nat := [9013589, 9063731, 9066904, 9104227, 9569636, 9608678, 9646224, 9878509, 10203792, 10285247, 10614690, 10638996,
    10656693, 10674767, 10678319, 10741822, 10746262, 10855139, 12101616, 12486739, 12819670, 13273013, 13634404, 14761509,
    14823152, 14918647, 15065958, 15105419, 15297695, 15542475, 15625943, 16111313, 16218359, 16614152]

theorem lo : tailF 116 false 10 102840 1201 sS sC = true := by decide +kernel
theorem a0 : arcF 116 10 40 102840 1235281 3 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 116 40 320 102840 1235281 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 116 320 1280 102840 1201 7 4 9 sS sC = true := by decide +kernel
theorem a3 : arcF 116 1280 10240 102840 1201 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 116 10240 51200 96835 1201 5 9 4 sS sC = true := by decide +kernel
theorem a5 : arcF 116 51200 81920 102840 1201 4 10 3 sS sC = true := by decide +kernel
theorem a6 : arcF 116 81920 112640 102840 1201 4 10 3 sS sC = true := by decide +kernel
theorem a7 : arcF 116 112640 149504 101639 1201 4 10 3 sS sC = true := by decide +kernel
theorem a8 : arcF 116 149504 180224 102840 1201 4 10 3 sS sC = true := by decide +kernel
theorem a9 : arcF 116 180224 210944 102840 1201 4 10 3 sS sC = true := by decide +kernel
theorem a10 : arcF 116 210944 251904 96835 1201 5 9 4 sS sC = true := by decide +kernel
theorem a11 : arcF 116 251904 260864 102840 1201 7 6 7 sS sC = true := by decide +kernel
theorem a12 : arcF 116 260864 261824 102840 1201 7 4 9 sS sC = true := by decide +kernel
theorem a13 : arcF 116 261824 262104 102840 1235281 5 5 12 sS sC = true := by decide +kernel
theorem a14 : arcF 116 262104 262134 102840 1235281 3 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 116 true 10 102840 1201 sS sC = true := by decide +kernel
theorem ps : skipOk false 116 sS = true := by decide +kernel
theorem pc : skipOk true 116 sC = true := by decide +kernel

end S116

namespace S117

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8440300, 8466113, 8868653, 9023944, 9345230, 9399950, 9477970, 9684537, 9761930, 9916621, 10020739, 10062127, 10178707,
    10213415, 10467287, 11299022, 11736483, 12116213, 12184495, 12380483, 12884694, 12987565, 13180524, 13215829, 13412707,
    13527636, 14003587, 14144905, 14154874, 14340309, 14491206, 14551763, 14624633, 14876920, 15198702, 15425689, 15452198,
    15717757, 15975849, 15999250, 16084672, 16156896, 16198982, 16306049, 16414159, 16439273, 16517517, 16548831, 16606541,
    16686360]

def sC : List Nat := [8529368, 8612358, 8636188, 9071547, 9342875, 9470445, 9563981, 9738505, 9856427, 9988592, 10168371, 10504585, 10515381,
    10527665, 11078259, 11335489, 11337265, 11377917, 12074880, 12156900, 12394402, 12898208, 12951854, 13164269, 13251061,
    13547898, 13620696, 13757250, 13898948, 14135498, 14728042, 15439705, 15467178, 15561428, 15900785, 16098276, 16342815,
    16681699, 16752574, 16752847]

theorem lo : tailF 117 false 10 51420 1201 sS sC = true := by decide +kernel
theorem a0 : arcF 117 10 40 2521982 1235281 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 117 40 160 51420 1235281 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 117 160 1280 51420 1081021 7 4 10 sS sC = true := by decide +kernel
theorem a3 : arcF 117 1280 10240 51420 1201 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 117 10240 40960 51420 1201 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 117 40960 81920 51420 1201 5 9 3 sS sC = true := by decide +kernel
theorem a6 : arcF 117 81920 122880 51420 1201 5 9 3 sS sC = true := by decide +kernel
theorem a7 : arcF 117 122880 169984 50219 1201 5 9 3 sS sC = true := by decide +kernel
theorem a8 : arcF 117 169984 210944 51420 1201 5 9 3 sS sC = true := by decide +kernel
theorem a9 : arcF 117 210944 251904 51420 1201 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 117 251904 260864 51420 1201 8 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 117 260864 261984 51420 1081021 7 4 10 sS sC = true := by decide +kernel
theorem a12 : arcF 117 261984 262104 51420 1235281 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 117 262104 262134 2521982 1235281 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 117 true 10 51420 1201 sS sC = true := by decide +kernel
theorem ps : skipOk false 117 sS = true := by decide +kernel
theorem pc : skipOk true 117 sC = true := by decide +kernel

end S117

namespace S118

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9680499, 9705306, 9873616, 10574644, 10785919, 10895922, 11192001, 11319194, 11476939, 12437768, 12501141, 13080712,
    13099517, 13267417, 13357950, 13805740, 14281855, 14386395, 14444234, 14810056, 14963129, 15027290, 15049969, 15058002,
    15275784, 15346259, 15842521]

def sC : List Nat := [8401685, 8833184, 8986705, 9181220, 9244522, 9753686, 9802055, 9805165, 9964554, 10147064, 10225823, 10240373,
    10333925, 10496987, 11088394, 11164151, 11303756, 11891455, 12725500, 13273973, 13733663, 13883871, 13901196, 14043147,
    14340596, 14424633, 15250892, 15323155, 15368512, 15392085, 15700344, 15815835, 15849194, 16327406, 16699752]

theorem lo : tailF 118 false 10 25710 1201 sS sC = true := by decide +kernel
theorem a0 : arcF 118 10 40 1260991 2496272 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 118 40 160 25710 1235281 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 118 160 1280 25710 1158151 7 4 10 sS sC = true := by decide +kernel
theorem a3 : arcF 118 1280 10240 25710 1201 9 4 7 sS sC = true := by decide +kernel
theorem a4 : arcF 118 10240 40960 25710 1201 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 118 40960 81920 25710 1201 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 118 81920 122880 25710 1201 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 118 122880 169984 23308 1201 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 118 169984 210944 25710 1201 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 118 210944 251904 25710 1201 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 118 251904 260864 25710 1201 9 4 7 sS sC = true := by decide +kernel
theorem a11 : arcF 118 260864 261984 25710 1158151 7 4 10 sS sC = true := by decide +kernel
theorem a12 : arcF 118 261984 262104 25710 1235281 5 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 118 262104 262134 1260991 2496272 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 118 true 10 25710 1201 sS sC = true := by decide +kernel
theorem ps : skipOk false 118 sS = true := by decide +kernel
theorem pc : skipOk true 118 sC = true := by decide +kernel

end S118
end AsIf.Sinf
