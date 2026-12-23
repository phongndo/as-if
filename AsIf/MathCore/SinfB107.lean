import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 107, 108, 109. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S107

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8555635, 8864969, 8898846, 9001844, 9394134, 9520340, 9558956, 9614354, 9639161, 10107785, 10342740, 10900662,
    10944639, 11337290, 11339448, 11371504, 11625738, 11655545, 12936607, 13367527, 14017831, 14047491, 14222764, 14340498,
    15140885, 15207885, 15365672, 15427779, 15533676, 15562604, 15619254, 15657845, 15852327, 16088686, 16112709, 16179462,
    16377772, 16445917]

def sC : List Nat := [8424636, 8696076, 8895063, 9016809, 9221166, 9531117, 9806317, 10194413, 10294473, 10351143, 10441538, 10623942,
    10625009, 11094499, 11130866, 11229288, 11371965, 11374116, 11831365, 12142435, 12260090, 12264788, 13007775, 13015250,
    13198392, 13225541, 13238242, 13422185, 13559296, 14389762, 14392937, 14438019, 14623414, 14728227, 14750515, 15317548,
    15509949, 15824193, 15858737, 15889815, 16189050, 16485383, 16632823]

theorem lo : tailF 107 false 10 97590 63481 sS sC = true := by decide +kernel
theorem a0 : arcF 107 10 40 1200452 1751883 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 107 40 320 1200452 551431 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 107 320 1280 97590 453841 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 107 1280 10240 97590 63481 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 107 10240 51200 4737 29372 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 107 51200 92160 4737 5687 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 107 92160 139264 4737 5687 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 107 139264 180224 4737 5687 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 107 180224 221184 4737 5687 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 107 221184 251904 4737 29372 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 107 251904 260864 97590 63481 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 107 260864 261824 97590 453841 7 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 107 261824 262104 1200452 551431 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 107 262104 262134 1200452 1751883 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 107 true 10 97590 63481 sS sC = true := by decide +kernel
theorem ps : skipOk false 107 sS = true := by decide +kernel
theorem pc : skipOk true 107 sC = true := by decide +kernel

end S107

namespace S108

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9328839, 10120006, 10382184, 10512605, 10563640, 11621272, 11704074, 11789620, 12424878, 12489839, 12517209, 12610855,
    12686839, 13279944, 13301639, 13597773, 14056442, 14147557, 14224412, 14633143, 14741964, 15100961, 15436565, 15501112,
    15523003, 15581091, 15651901, 15773023, 16276877, 16578566, 16773265]

def sC : List Nat := [8633645, 8758232, 9367959, 9545180, 10364800, 10432993, 10503183, 10702730, 10746922, 10749420, 11309759, 11766392,
    12239548, 12268808, 12523449, 12630334, 12652033, 12772710, 12865512, 13074338, 13339663, 13371779, 13473709, 13690932,
    13888398, 14193948, 14302782, 14548323, 15261248, 15281032, 15367872, 15718290, 15772506]

theorem lo : tailF 108 false 10 48795 14686 sS sC = true := by decide +kernel
theorem a0 : arcF 108 10 80 4103992 1751883 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 108 80 320 600226 551431 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 108 320 1280 48795 551431 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 108 1280 5120 48795 14686 8 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 108 5120 30720 48795 14686 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 108 30720 71680 4737 14686 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 108 71680 112640 4737 14686 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 108 112640 159744 4737 14686 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 108 159744 200704 4737 14686 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 108 200704 241664 4737 14686 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 108 241664 260864 48795 14686 8 5 7 sS sC = true := by decide +kernel
theorem a11 : arcF 108 260864 261984 48795 551431 6 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 108 261984 262104 600226 1751883 6 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 108 262104 262134 600226 1751883 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 108 true 10 48795 14686 sS sC = true := by decide +kernel
theorem ps : skipOk false 108 sS = true := by decide +kernel
theorem pc : skipOk true 108 sC = true := by decide +kernel

end S108

namespace S109

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8537430, 8693676, 8707821, 8791807, 9168074, 9331339, 9357279, 9423258, 10268301, 10356208, 10658973, 10987750,
    11230645, 11271335, 12498365, 13182078, 13201776, 13272656, 13566067, 13599874, 13727043, 13895421, 14179022, 14699332,
    15168234, 15330954, 15349928, 15767598, 16120750, 16338963, 16350171, 16420460, 16692710]

def sC : List Nat := [8887532, 9704390, 9771634, 9932651, 10044605, 10133899, 10170527, 10196584, 10237810, 10298223, 10376629, 10455935,
    10499385, 10557511, 10704342, 10899474, 11567104, 11669642, 12016181, 12472201, 12987875, 13011980, 13143804, 13375382,
    13431229, 13493988, 13566633, 13610243, 13737827, 14046573, 14050690, 14756954, 14783396, 14883687, 15306294, 15339967,
    15546516, 15934210, 15967097, 16089786, 16096011, 16177015, 16404491, 16530249, 16627786, 16691720]

theorem lo : tailF 109 false 10 300113 251318 sS sC = true := by decide +kernel
theorem a0 : arcF 109 10 40 3803879 1751883 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 109 40 160 300113 1751883 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 109 160 1280 300113 251318 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 109 1280 5120 48795 7343 7 5 7 sS sC = true := by decide +kernel
theorem a4 : arcF 109 5120 30720 48795 7343 6 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 109 30720 61440 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 109 61440 92160 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 109 92160 122880 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 109 122880 169984 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 109 169984 200704 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 109 200704 231424 4737 7343 7 7 3 sS sC = true := by decide +kernel
theorem a11 : arcF 109 231424 257024 48795 7343 6 7 5 sS sC = true := by decide +kernel
theorem a12 : arcF 109 257024 260864 48795 7343 7 5 7 sS sC = true := by decide +kernel
theorem a13 : arcF 109 260864 261984 300113 251318 6 5 10 sS sC = true := by decide +kernel
theorem a14 : arcF 109 261984 262104 300113 1751883 6 4 12 sS sC = true := by decide +kernel
theorem a15 : arcF 109 262104 262134 3803879 1751883 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 109 true 10 300113 251318 sS sC = true := by decide +kernel
theorem ps : skipOk false 109 sS = true := by decide +kernel
theorem pc : skipOk true 109 sC = true := by decide +kernel

end S109
end AsIf.Sinf
