import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 74, 75, 76. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S74

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8641202, 9262504, 9434273, 9650065, 9711851, 9826659, 9998181, 10004069, 10046581, 10708372, 10789586, 10806912,
    10826908, 11020933, 11713667, 11882688, 11936780, 12369943, 12371592, 12474993, 12611569, 12653123, 13347818, 13604477,
    13862014, 14191405, 14334227, 14574196, 14600368, 15151185, 15275560, 15293331, 15644006, 16065602, 16169959, 16235979,
    16644032, 16721115]

def sC : List Nat := [8487974, 8938411, 9953029, 10255486, 10316767, 11122857, 11387146, 11530191, 11794450, 12077814, 12120110, 12495799,
    12574672, 12796783, 13202075, 13332649, 13563991, 13606046, 14128760, 14369188, 14440637, 14554704, 14609666, 14641619,
    14855368, 14890904, 14930311, 15292911, 15426566, 15590091, 15823432, 16394976, 16461410, 16756891]

theorem lo : tailF 74 false 10 555981 36917 sS sC = true := by decide +kernel
theorem a0 : arcF 74 10 80 555981 36917 6 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 74 80 320 555981 36917 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 74 320 2560 519064 36917 5 7 9 sS sC = true := by decide +kernel
theorem a3 : arcF 74 2560 10240 2226 36917 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 74 10240 30720 2226 36917 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 74 30720 71680 2226 36917 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 74 71680 112640 2226 36917 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 74 112640 139264 2226 36917 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 74 139264 180224 2226 36917 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 74 180224 221184 2226 36917 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 74 221184 251904 2226 36917 8 6 4 sS sC = true := by decide +kernel
theorem a11 : arcF 74 251904 259584 2226 36917 6 7 6 sS sC = true := by decide +kernel
theorem a12 : arcF 74 259584 261824 519064 36917 5 7 9 sS sC = true := by decide +kernel
theorem a13 : arcF 74 261824 262064 555981 36917 6 5 11 sS sC = true := by decide +kernel
theorem a14 : arcF 74 262064 262134 555981 36917 6 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 74 true 10 555981 36917 sS sC = true := by decide +kernel
theorem ps : skipOk false 74 sS = true := by decide +kernel
theorem pc : skipOk true 74 sC = true := by decide +kernel

end S74

namespace S75

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8746299, 8787982, 8836985, 9150242, 9676689, 9858452, 10151754, 10217172, 10219909, 10224495, 10489031, 10521986,
    10729138, 10882939, 11050180, 11511880, 11679651, 12099802, 12770263, 12947035, 13163318, 13312093, 13580270, 13893597,
    14470049, 14723220, 14759882, 14788626, 14833363, 14984824, 15054370, 15372548, 16550332, 16692625]

def sC : List Nat := [8930000, 9128818, 9755127, 9815376, 10008696, 10151710, 10183113, 10364669, 10513171, 10763099, 10774182, 10811998,
    11080906, 11190365, 11293515, 11765082, 11809683, 12001932, 12442490, 12586916, 12701138, 13059084, 13061357, 13560872,
    14029898, 14180889, 14271555, 14821851, 14923104, 15162284, 15266587, 15346137, 15558954, 16255964, 16256387, 16664551]

theorem lo : tailF 75 false 10 555981 296449 sS sC = true := by decide +kernel
theorem a0 : arcF 75 10 80 555981 296449 6 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 75 80 640 555981 296449 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 75 640 5120 259532 36917 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 75 5120 20480 1113 36917 7 7 5 sS sC = true := by decide +kernel
theorem a4 : arcF 75 20480 61440 1113 36917 9 5 3 sS sC = true := by decide +kernel
theorem a5 : arcF 75 61440 102400 1113 36917 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 75 102400 149504 1113 36917 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 75 149504 190464 1113 36917 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 75 190464 231424 1113 36917 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 75 231424 257024 1113 36917 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 75 257024 261504 259532 36917 6 7 8 sS sC = true := by decide +kernel
theorem a11 : arcF 75 261504 262064 555981 296449 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 75 262064 262134 555981 296449 6 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 75 true 10 555981 296449 sS sC = true := by decide +kernel
theorem ps : skipOk false 75 sS = true := by decide +kernel
theorem pc : skipOk true 75 sC = true := by decide +kernel

end S75

namespace S76

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8832335, 8947031, 9199472, 9381997, 9665799, 9712030, 9772446, 9926579, 10368807, 10690265, 10802027, 10988043,
    11478696, 11558157, 11680855, 11751059, 12023882, 12218301, 12224493, 12256374, 12377284, 12719264, 12731852, 12871555,
    13095022, 13385693, 14477963, 14767727, 14908503, 15172225, 15208567, 15392821, 15395005, 15896511, 15969768, 16341698,
    16495771, 16570203]

def sC : List Nat := [9185632, 9466123, 9502618, 9857563, 10006765, 10309091, 10373263, 10439730, 10477034, 10647211, 11045355, 11682219,
    11792005, 12070063, 12114055, 12218415, 12510163, 12770187, 13035625, 13077850, 13715500, 14001146, 14112085, 14159858,
    14195664, 14298500, 14396688, 14499080, 14503008, 14719579, 14812831, 14891617, 15063335, 15199490, 15582533, 15813186,
    16265654, 16437621]

theorem lo : tailF 76 false 10 555981 426215 sS sC = true := by decide +kernel
theorem a0 : arcF 76 10 80 555981 426215 6 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 76 80 320 555981 426215 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 76 320 1280 129766 166683 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 76 1280 10240 129766 36917 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 76 10240 40960 19015 17902 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 76 40960 81920 1113 17902 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 76 81920 122880 1113 17902 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 76 122880 169984 1113 17902 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 76 169984 210944 1113 17902 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 76 210944 251904 19015 17902 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 76 251904 260864 129766 36917 6 7 7 sS sC = true := by decide +kernel
theorem a11 : arcF 76 260864 261824 129766 166683 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 76 261824 262064 555981 426215 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 76 262064 262134 555981 426215 6 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 76 true 10 555981 426215 sS sC = true := by decide +kernel
theorem ps : skipOk false 76 sS = true := by decide +kernel
theorem pc : skipOk true 76 sC = true := by decide +kernel

end S76
end AsIf.Sinf
