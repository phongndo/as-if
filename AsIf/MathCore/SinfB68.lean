import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 68, 69, 70. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S68

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8649098, 8681716, 9002424, 9197404, 9323380, 9617320, 9690797, 10181842, 10189888, 10553451, 10610035, 10817252,
    10846490, 11202784, 11432634, 11487985, 11744729, 11881009, 11900492, 12053105, 12614041, 12834885, 12925095, 12970349,
    13165807, 13948235, 14086360, 14244529, 14276107, 14472638, 14605318, 14715434, 14733387, 15709747, 16085469, 16559703]

def sC : List Nat := [8532088, 9083206, 9221171, 9699099, 10572878, 10728138, 10743996, 10869280, 10942673, 11201757, 11225187, 11352438,
    11432457, 11746710, 11985056, 12030348, 12066416, 12170372, 12176493, 12278484, 12613811, 12646868, 12668204, 12896869,
    13014773, 13174398, 13493662, 13497568, 13530405, 13839450, 13860767, 13876614, 13929789, 14009432, 14238271, 14468674,
    15158253, 15275778, 15542966, 15907361, 16013503, 16101870, 16335346, 16338780, 16738848, 16745213]

theorem lo : tailF 68 false 10 34315 5204 sS sC = true := by decide +kernel
theorem a0 : arcF 68 10 20 8303723 73834 0 6 15 sS sC = true := by decide +kernel
theorem a1 : arcF 68 20 160 34315 73834 0 7 14 sS sC = true := by decide +kernel
theorem a2 : arcF 68 160 1280 34315 73834 3 8 10 sS sC = true := by decide +kernel
theorem a3 : arcF 68 1280 5120 34315 73834 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 68 5120 20480 34315 5204 7 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 68 20480 61440 23907 5204 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 68 61440 102400 8295 5204 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 68 102400 149504 3091 5204 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 68 149504 190464 8295 5204 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 68 190464 231424 8295 5204 6 8 3 sS sC = true := by decide +kernel
theorem a10 : arcF 68 231424 257024 34315 5204 7 6 5 sS sC = true := by decide +kernel
theorem a11 : arcF 68 257024 260864 34315 73834 6 7 7 sS sC = true := by decide +kernel
theorem a12 : arcF 68 260864 261984 34315 73834 3 8 10 sS sC = true := by decide +kernel
theorem a13 : arcF 68 261984 262134 34315 73834 0 7 14 sS sC = true := by decide +kernel
theorem hi : tailF 68 true 10 34315 5204 sS sC = true := by decide +kernel
theorem ps : skipOk false 68 sS = true := by decide +kernel
theorem pc : skipOk true 68 sC = true := by decide +kernel

end S68

namespace S69

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8845243, 8904561, 9333223, 9385644, 9547552, 10003347, 10512867, 10705097, 11549416, 12172183, 12280332, 12406648,
    12920056, 13019142, 13167126, 13210407, 13278391, 13441050, 14311555, 14649143, 15839915, 15867814, 16191667, 16205195]

def sC : List Nat := [8747696, 8884870, 8959276, 9242152, 9288544, 9429795, 9479517, 9745686, 9762504, 10025402, 10025967, 10298277,
    10397633, 10487985, 10655994, 11377570, 12303134, 12334941, 12336245, 12710863, 13049216, 13160501, 13262681, 13474666,
    13859644, 14099765, 14106194, 14392932, 14608246, 14703098, 14831846, 14911031, 15140543, 15269188, 15441405, 15852924,
    15915922, 16140637, 16261097, 16325916, 16373903]

theorem lo : tailF 69 false 10 36917 34315 sS sC = true := by decide +kernel
theorem a0 : arcF 69 10 160 36917 34315 7 0 14 sS sC = true := by decide +kernel
theorem a1 : arcF 69 160 640 34315 36917 2 9 10 sS sC = true := by decide +kernel
theorem a2 : arcF 69 640 10240 36917 34315 8 4 8 sS sC = true := by decide +kernel
theorem a3 : arcF 69 10240 51200 34315 2602 7 7 4 sS sC = true := by decide +kernel
theorem a4 : arcF 69 51200 81920 29111 2602 6 8 3 sS sC = true := by decide +kernel
theorem a5 : arcF 69 81920 122880 29111 2602 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 69 122880 169984 29111 2602 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 69 169984 210944 29111 2602 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 69 210944 251904 34315 2602 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 69 251904 261504 36917 34315 8 4 8 sS sC = true := by decide +kernel
theorem a10 : arcF 69 261504 261984 34315 36917 2 9 10 sS sC = true := by decide +kernel
theorem a11 : arcF 69 261984 262134 36917 34315 7 0 14 sS sC = true := by decide +kernel
theorem hi : tailF 69 true 10 36917 34315 sS sC = true := by decide +kernel
theorem ps : skipOk false 69 sS = true := by decide +kernel
theorem pc : skipOk true 69 sC = true := by decide +kernel

end S69

namespace S70

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8482728, 8535884, 8538277, 8755600, 8778795, 8797243, 8859692, 8915653, 9110312, 9261812, 9401145, 9626748, 9763508,
    9848138, 10155836, 10405768, 10549294, 10982621, 11066420, 11169035, 11195301, 11456892, 11797485, 11876602, 11961416,
    12034314, 12174187, 13155899, 13305842, 13371326, 13405738, 13455199, 13735837, 13792845, 13868549, 14052190, 14069773,
    14329079, 14334154, 14479449, 14528781, 14821801, 15126443, 15335418, 15676799, 15785947, 16248481, 16486163, 16494741,
    16752635]

def sC : List Nat := [8548737, 8561829, 8654615, 9033398, 9039243, 9290496, 9335720, 9390509, 9493866, 10001704, 10271630, 10676163,
    11103694, 11151110, 11303776, 11458052, 11676043, 11857511, 12070457, 12407838, 13030005, 13039693, 13142341, 13253625,
    13461219, 14059772, 14139043, 14216303, 14506526, 14902961, 15320079, 15482553, 15496467, 15960573, 16358107, 16504202,
    16587781]

theorem lo : tailF 70 false 10 8415775 36917 sS sC = true := by decide +kernel
theorem a0 : arcF 70 10 40 8415775 36917 0 6 14 sS sC = true := by decide +kernel
theorem a1 : arcF 70 40 320 8341941 36917 2 8 12 sS sC = true := by decide +kernel
theorem a2 : arcF 70 320 2560 35616 36917 3 9 9 sS sC = true := by decide +kernel
theorem a3 : arcF 70 2560 10240 35616 36917 6 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 70 10240 40960 35616 1301 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 70 40960 81920 34315 1301 6 8 3 sS sC = true := by decide +kernel
theorem a6 : arcF 70 81920 122880 34315 1301 6 8 3 sS sC = true := by decide +kernel
theorem a7 : arcF 70 122880 169984 34315 1301 6 8 3 sS sC = true := by decide +kernel
theorem a8 : arcF 70 169984 210944 34315 1301 6 8 3 sS sC = true := by decide +kernel
theorem a9 : arcF 70 210944 251904 35616 1301 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 70 251904 259584 35616 36917 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 70 259584 261824 35616 36917 3 9 9 sS sC = true := by decide +kernel
theorem a12 : arcF 70 261824 262104 8341941 36917 2 8 12 sS sC = true := by decide +kernel
theorem a13 : arcF 70 262104 262134 35616 36917 0 6 14 sS sC = true := by decide +kernel
theorem hi : tailF 70 true 10 8415775 36917 sS sC = true := by decide +kernel
theorem ps : skipOk false 70 sS = true := by decide +kernel
theorem pc : skipOk true 70 sC = true := by decide +kernel

end S70
end AsIf.Sinf
