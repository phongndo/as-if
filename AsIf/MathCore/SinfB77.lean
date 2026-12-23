import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 77, 78, 79. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S77

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8900740, 9063750, 9272148, 9688799, 9698680, 10056285, 10449875, 10740834, 10998747, 11043088, 11200393, 11233872,
    11331813, 11469919, 12085794, 12193187, 12527853, 12579662, 12707235, 13763387, 13885301, 13987063, 14057429, 14305360,
    14384453, 14489931, 14496441, 14586750, 14798739, 15018784, 15188252, 15207258, 15327421, 15332037, 15567731, 15655640,
    16006314, 16131994, 16369429]

def sC : List Nat := [8483471, 8569851, 9003990, 9222526, 10288631, 10495072, 10773392, 10886897, 11418429, 11485389, 11560180, 12085501,
    12470111, 12853348, 13113509, 13163336, 13237738, 13421919, 13567480, 13699960, 13728294, 14085882, 14376110, 14556337,
    14684198, 15355307, 15447287, 15543972, 15568580, 15584802, 15684886, 15732697, 16092008, 16255843, 16281978, 16305415,
    16577896, 16733095]

theorem lo : tailF 77 false 10 555981 491098 sS sC = true := by decide +kernel
theorem a0 : arcF 77 10 80 555981 491098 5 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 77 80 640 555981 491098 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 77 640 2560 64883 166683 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 77 2560 10240 64883 36917 7 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 77 10240 40960 27966 8951 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 77 40960 81920 1113 8951 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 77 81920 122880 1113 8951 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 77 122880 169984 1113 8951 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 77 169984 210944 1113 8951 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 77 210944 251904 27966 8951 6 8 4 sS sC = true := by decide +kernel
theorem a10 : arcF 77 251904 259584 64883 36917 7 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 77 259584 261504 64883 166683 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 77 261504 262064 555981 491098 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 77 262064 262134 555981 491098 5 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 77 true 10 555981 491098 sS sC = true := by decide +kernel
theorem ps : skipOk false 77 sS = true := by decide +kernel
theorem pc : skipOk true 77 sC = true := by decide +kernel

end S77

namespace S78

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8770476, 8973825, 9111971, 9126352, 9227483, 9289153, 9438917, 9693144, 9761136, 10002132, 10012972, 10057487,
    10325106, 10475764, 10932473, 11680409, 11821686, 11872023, 11874662, 11912944, 12019582, 12420338, 12449949, 12451179,
    12531184, 12650953, 12665250, 12717072, 12717883, 13052253, 13221954, 13431659, 13710098, 13759518, 13834395, 14073611,
    14370302, 14540165, 14858445, 14956692, 15194509, 15864938]

def sC : List Nat := [8513103, 8727888, 8903879, 9353820, 9382031, 9588482, 9676203, 9725594, 9785015, 9811306, 10129994, 10246004, 10376792,
    10498487, 11751250, 11759929, 11797316, 11799628, 11850662, 11975561, 12490889, 12535400, 12551547, 12970894, 13144859,
    13198692, 13250332, 13698237, 13703663, 13760126, 13873263, 14158143, 14176755, 14201035, 14364824, 14368703, 15028114,
    15212271, 15241325, 15367589, 15622613, 15898600, 16355946, 16549587, 16621192]

theorem lo : tailF 78 false 10 555981 245549 sS sC = true := by decide +kernel
theorem a0 : arcF 78 10 40 555981 5249378 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 78 40 320 555981 245549 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 78 320 2560 64883 245549 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 78 2560 10240 64883 50900 7 7 6 sS sC = true := by decide +kernel
theorem a4 : arcF 78 10240 30720 13983 8951 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 78 30720 71680 5032 8951 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 78 71680 112640 5032 8951 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 78 112640 149504 5032 8951 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 78 149504 190464 5032 8951 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 78 190464 231424 5032 8951 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 78 231424 251904 13983 8951 8 6 4 sS sC = true := by decide +kernel
theorem a11 : arcF 78 251904 259584 64883 50900 7 7 6 sS sC = true := by decide +kernel
theorem a12 : arcF 78 259584 261824 64883 245549 6 5 9 sS sC = true := by decide +kernel
theorem a13 : arcF 78 261824 262104 555981 245549 6 4 12 sS sC = true := by decide +kernel
theorem a14 : arcF 78 262104 262134 555981 5249378 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 78 true 10 555981 245549 sS sC = true := by decide +kernel
theorem ps : skipOk false 78 sS = true := by decide +kernel
theorem pc : skipOk true 78 sC = true := by decide +kernel

end S78

namespace S79

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8549829, 8811357, 8890004, 8956942, 9189691, 9463405, 9624301, 9677537, 9893100, 9961414, 10206440, 10559340, 10578130,
    10681977, 10705076, 10940749, 11106159, 11167963, 11255988, 11468596, 11888597, 12106801, 12539171, 12927976, 12974201,
    13030250, 13098801, 13141603, 13172772, 13987763, 14039098, 14078579, 14211047, 14627968, 14642064, 14659124, 14993277,
    15414193, 15566640, 15646869, 15832057, 15956860]

def sC : List Nat := [8509208, 8592547, 8772126, 8777528, 9113627, 9519545, 9816849, 9849741, 9858363, 9871897, 10171708, 11238067, 11685066,
    12170469, 12401547, 12473022, 13002571, 13376393, 13836196, 14657476, 14763692, 14809509, 15313254, 15331948, 15743350,
    15832875, 15992774, 16073510, 16191448, 16241348, 16432377, 16748049, 16762673]

theorem lo : tailF 79 false 10 555981 400765 sS sC = true := by decide +kernel
theorem a0 : arcF 79 10 80 3736651 3180670 6 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 79 80 640 555981 400765 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 79 640 5120 155216 90333 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 79 5120 40960 39433 25450 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 79 40960 81920 2516 11467 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 79 81920 122880 2516 11467 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 79 122880 159744 2516 11467 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 79 159744 200704 2516 11467 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 79 200704 241664 2516 11467 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 79 241664 257024 13983 25450 6 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 79 257024 261504 155216 90333 7 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 79 261504 262064 555981 400765 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 79 262064 262134 3736651 3180670 6 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 79 true 10 555981 400765 sS sC = true := by decide +kernel
theorem ps : skipOk false 79 sS = true := by decide +kernel
theorem pc : skipOk true 79 sC = true := by decide +kernel

end S79
end AsIf.Sinf
