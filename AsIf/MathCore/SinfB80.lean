import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 80, 81, 82. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S80

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8812028, 8862286, 8875786, 9296914, 9465679, 9886108, 10335494, 10721759, 10960693, 11578214, 11863891, 12084551,
    12102107, 12196236, 12259011, 12458130, 12468507, 12918343, 12929553, 13427912, 13944535, 14157838, 14354768, 14362556,
    14665799, 14813250, 14861237, 15179783, 15360960, 15672105, 15854227, 15894045, 15958328, 16078774, 16355389, 16369583,
    16756934]

def sC : List Nat := [8953029, 9036537, 9259447, 9567657, 9622191, 9790824, 10090788, 10163480, 10505008, 10721920, 10844892, 11158961,
    11925924, 12421500, 12590859, 12834303, 13278596, 13323912, 13539048, 13552879, 14282423, 15125138, 15126026, 15152789,
    15547360, 15711321, 15768007, 15975234, 16416126, 16612809, 16694696]

theorem lo : tailF 80 false 10 555981 478373 sS sC = true := by decide +kernel
theorem a0 : arcF 80 10 80 3736651 1590335 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 80 80 320 555981 478373 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 80 320 1280 77608 478373 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 80 1280 10240 77608 12725 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 80 10240 40960 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 80 40960 81920 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a6 : arcF 80 81920 122880 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a7 : arcF 80 122880 169984 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a8 : arcF 80 169984 210944 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a9 : arcF 80 210944 251904 1258 12725 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 80 251904 260864 77608 12725 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 80 260864 261824 77608 478373 7 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 80 261824 262064 555981 478373 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 80 262064 262134 3736651 1590335 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 80 true 10 555981 478373 sS sC = true := by decide +kernel
theorem ps : skipOk false 80 sS = true := by decide +kernel
theorem pc : skipOk true 80 sC = true := by decide +kernel

end S80

namespace S81

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8502912, 8769244, 8933497, 9795044, 9800739, 10081867, 10088851, 10317039, 10382346, 10402495, 10512588, 10575869,
    11626080, 12048838, 12256769, 12272985, 12452862, 12547396, 12966773, 13277345, 13333786, 13505841, 13567054, 14469146,
    14493368, 14747597, 15431270, 15627572, 15681368, 15890218, 15947754]

def sC : List Nat := [8448092, 9234307, 9968002, 10100631, 10356063, 10415472, 10799125, 11070740, 11289594, 11343019, 11562762, 11584209,
    11799023, 11958383, 12009510, 12366577, 12607141, 12683860, 13291106, 13875400, 14175274, 14247951, 14427380, 14563004,
    15200961, 15239523, 15786198, 15860293, 16031354, 16110192, 16286502, 16562755, 16690089, 16720684]

theorem lo : tailF 81 false 10 38804 12725 sS sC = true := by decide +kernel
theorem a0 : arcF 81 10 40 3736651 2663493 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 81 40 320 1073158 517177 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 81 320 2560 38804 517177 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 81 2560 30720 38804 12725 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 81 30720 71680 629 12725 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 81 71680 112640 629 12725 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 81 112640 159744 629 12725 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 81 159744 200704 629 12725 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 81 200704 241664 629 12725 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 81 241664 259584 38804 12725 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 81 259584 261824 38804 517177 7 5 9 sS sC = true := by decide +kernel
theorem a11 : arcF 81 261824 262104 1073158 517177 5 5 12 sS sC = true := by decide +kernel
theorem a12 : arcF 81 262104 262134 3736651 2663493 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 81 true 10 38804 12725 sS sC = true := by decide +kernel
theorem ps : skipOk false 81 sS = true := by decide +kernel
theorem pc : skipOk true 81 sC = true := by decide +kernel

end S81

namespace S82

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8486379, 8719442, 9016241, 9028753, 9109163, 9237156, 9580950, 9766780, 9794184, 10042859, 10182520, 10470982,
    10552558, 10784852, 10856753, 10901237, 10931777, 10964695, 11478197, 11496966, 11639498, 11714211, 12045239, 12186291,
    12336969, 12395651, 12516391, 12711296, 12875393, 12901136, 12970588, 13437544, 13872609, 13921571, 14027690, 14116051,
    14323325, 14499026, 14633501, 14824141, 14851218, 14884825, 15246003, 15873480, 16034013, 16223046, 16235708, 16354710,
    16485943, 16727799]

def sC : List Nat := [8569117, 8609324, 8722941, 9146738, 9181070, 9215201, 9262035, 9437038, 9577186, 9810174, 10802342, 11735653, 11937565,
    12115532, 12336260, 12533761, 12747077, 13057970, 13071473, 13100435, 13289589, 13334336, 13802554, 13805479, 13976141,
    14040273, 14160029, 14532515, 14595478, 14744384, 14952569, 14973698, 15419580, 15522523, 15561037, 15615704, 15792333,
    16153349, 16184920, 16655037, 16688927]

theorem lo : tailF 82 false 10 536579 517177 sS sC = true := by decide +kernel
theorem a0 : arcF 82 10 40 3736651 3200072 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 82 40 320 536579 517177 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 82 320 1280 19402 517177 7 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 82 1280 5120 19402 70931 8 4 7 sS sC = true := by decide +kernel
theorem a4 : arcF 82 5120 30720 19402 12725 8 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 82 30720 71680 19402 12725 8 6 5 sS sC = true := by decide +kernel
theorem a6 : arcF 82 71680 102400 6677 12725 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 82 102400 139264 19402 12725 8 6 5 sS sC = true := by decide +kernel
theorem a8 : arcF 82 139264 180224 6677 12725 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 82 180224 221184 19402 12725 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 82 221184 257024 19402 12725 8 6 5 sS sC = true := by decide +kernel
theorem a11 : arcF 82 257024 260864 19402 70931 8 4 7 sS sC = true := by decide +kernel
theorem a12 : arcF 82 260864 261824 19402 517177 7 5 9 sS sC = true := by decide +kernel
theorem a13 : arcF 82 261824 262104 536579 517177 5 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 82 262104 262134 3736651 3200072 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 82 true 10 536579 517177 sS sC = true := by decide +kernel
theorem ps : skipOk false 82 sS = true := by decide +kernel
theorem pc : skipOk true 82 sC = true := by decide +kernel

end S82
end AsIf.Sinf
