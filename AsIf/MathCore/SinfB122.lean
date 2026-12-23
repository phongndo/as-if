import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 122, 123, 124. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S122

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8422434, 8514425, 9132333, 9299115, 9467054, 9470067, 9847798, 9939398, 10049956, 10173954, 10214787, 10558809,
    10570616, 10739002, 10777196, 11085190, 11161444, 11411211, 11445220, 11470312, 11625089, 12300802, 12842514, 13492589,
    13677910, 14054055, 14381206, 14612050, 15205112, 15521253, 15564140, 15779757, 15798995, 15919194, 16206834, 16388659,
    16605003, 16645591, 16651003, 16685854]

def sC : List Nat := [8421977, 8800226, 8974096, 9163318, 9431537, 9717754, 10119343, 10247944, 10444525, 10850998, 11515483, 11539733,
    11911124, 12034422, 12220112, 12394473, 12530738, 12689214, 13377765, 14096191, 14457353, 14512355, 14988393, 15014132,
    15160047, 15370905, 15797977, 15835633, 16029021, 16103699, 16334753, 16501658, 16566109, 16574554, 16650071, 16689673]

theorem lo : tailF 122 false 10 1885059 156017 sS sC = true := by decide +kernel
theorem a0 : arcF 122 10 40 1885059 3926135 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 122 40 320 1885059 156017 4 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 122 320 2560 12855 156017 5 7 9 sS sC = true := by decide +kernel
theorem a3 : arcF 122 2560 10240 12855 117452 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 122 10240 51200 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 122 51200 81920 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 122 81920 122880 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 122 122880 169984 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 122 169984 210944 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 122 210944 251904 12855 1757 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 122 251904 259584 12855 117452 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 122 259584 261824 12855 156017 5 7 9 sS sC = true := by decide +kernel
theorem a12 : arcF 122 261824 262104 1885059 156017 4 6 12 sS sC = true := by decide +kernel
theorem a13 : arcF 122 262104 262134 1885059 3926135 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 122 true 10 1885059 156017 sS sC = true := by decide +kernel
theorem ps : skipOk false 122 sS = true := by decide +kernel
theorem pc : skipOk true 122 sC = true := by decide +kernel

end S122

namespace S123

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8404180, 8457129, 8491496, 8774454, 8880640, 9516986, 9730762, 9785482, 9951076, 10026604, 10450838, 10582546,
    10856832, 10927288, 10958586, 11446855, 11622663, 11689010, 12212673, 12546124, 12915569, 13159920, 13222778, 13304623,
    13314336, 13595913, 13888116, 14157963, 14297069, 14581084, 15088535, 15249978, 15423520, 15819961, 16201348, 16576128,
    16703992]

def sC : List Nat := [8541871, 8572786, 8738816, 8841710, 8853390, 8975064, 9242728, 9594615, 10074452, 10095792, 10302524, 10380066,
    10487070, 10658608, 10883761, 10908339, 11119751, 11296904, 11405008, 11536324, 11747208, 11977261, 11984244, 12078174,
    12310641, 12427544, 12811577, 13330593, 13515237, 13616242, 13836342, 13871660, 13984145, 14063927, 14301364, 14320811,
    14579552, 14767432, 14776925, 14847684, 15943592, 15984024, 16082231, 16639836]

theorem lo : tailF 123 false 10 864521 156017 sS sC = true := by decide +kernel
theorem a0 : arcF 123 10 80 2905597 3926135 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 123 80 320 864521 156017 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 123 320 2560 84436 156017 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 123 2560 10240 12855 71581 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 123 10240 40960 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 123 40960 81920 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 123 81920 122880 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 123 122880 169984 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 123 169984 210944 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 123 210944 251904 12855 7306 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 123 251904 259584 12855 71581 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 123 259584 261824 84436 156017 5 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 123 261824 262064 864521 156017 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 123 262064 262134 2905597 3926135 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 123 true 10 864521 156017 sS sC = true := by decide +kernel
theorem ps : skipOk false 123 sS = true := by decide +kernel
theorem pc : skipOk true 123 sC = true := by decide +kernel

end S123

namespace S124

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8447830, 8531155, 8595065, 8653703, 8669326, 8747758, 8896053, 8922330, 9172832, 9319097, 9532061, 9685746, 10005451,
    10047992, 10084998, 10709392, 11280952, 11460200, 11603673, 11722640, 11739215, 11861791, 11893971, 11955063, 11996864,
    12095006, 12116777, 12452323, 12684953, 13088453, 13136765, 13240931, 13367854, 13769575, 13831555, 14201126, 14255373,
    14353768, 14616233, 14957114, 15072329, 15326069, 15832774, 16121082, 16133853, 16228816, 16259529, 16410524, 16622972,
    16728461]

def sC : List Nat := [8398639, 9227097, 9241379, 9604096, 10010152, 10071452, 10115998, 10683923, 10695210, 11038081, 11263991, 11811494,
    12086179, 12157727, 13385450, 13473065, 13512109, 13631004, 13725003, 13803392, 13969482, 14111462, 14923149, 15039281,
    15249734, 15333995, 15429718, 16167239, 16234020, 16351167, 16469951, 16541330, 16648162]

theorem lo : tailF 124 false 10 354252 156017 sS sC = true := by decide +kernel
theorem a0 : arcF 124 10 80 3415866 510269 2 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 124 80 640 354252 510269 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 124 640 2560 42218 156017 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 124 2560 20480 42218 29363 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 124 20480 61440 12855 3653 8 6 3 sS sC = true := by decide +kernel
theorem a5 : arcF 124 61440 102400 12855 3653 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 124 102400 149504 12855 3653 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 124 149504 190464 12855 3653 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 124 190464 231424 12855 3653 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 124 231424 259584 42218 29363 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 124 259584 261504 42218 156017 6 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 124 261504 262064 354252 510269 5 6 11 sS sC = true := by decide +kernel
theorem a12 : arcF 124 262064 262134 3415866 510269 2 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 124 true 10 354252 156017 sS sC = true := by decide +kernel
theorem ps : skipOk false 124 sS = true := by decide +kernel
theorem pc : skipOk true 124 sC = true := by decide +kernel

end S124
end AsIf.Sinf
