import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 35, 36, 37. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S35

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8536809, 8809742, 9222725, 9418000, 9552008, 9828824, 9858947, 10318607, 10482970, 10676108, 10725221, 12004957,
    12307268, 12430694, 12713342, 12992969, 13613699, 13868459, 14175120, 14415145, 14454792, 14524659, 14584244, 14687331,
    14766814, 14922050, 15353651, 15516065, 16267316, 16305592, 16445933, 16625561, 16740281]

def sC : List Nat := [8641136, 8759571, 8864495, 9000303, 9116106, 9597342, 10217690, 10400020, 10537780, 10668292, 10755775, 11679622,
    13142948, 13402218, 13656789, 13701936, 13733840, 13744177, 13941067, 14003954, 14583494, 14937596, 14954873, 14967281,
    15138933, 15268829, 16539800, 16627447, 16678747]

theorem lo : tailF 35 false 10 312689 208341 sS sC = true := by decide +kernel
theorem a0 : arcF 35 10 40 1146408 4272943 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 35 40 160 1146408 833719 6 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 35 160 1280 312689 208341 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 35 1280 5120 355 103993 6 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 35 5120 20480 355 103993 8 5 5 sS sC = true := by decide +kernel
theorem a5 : arcF 35 20480 61440 355 103993 10 4 4 sS sC = true := by decide +kernel
theorem a6 : arcF 35 61440 102400 355 103993 10 4 4 sS sC = true := by decide +kernel
theorem a7 : arcF 35 102400 149504 355 103993 10 4 4 sS sC = true := by decide +kernel
theorem a8 : arcF 35 149504 190464 355 103993 10 4 4 sS sC = true := by decide +kernel
theorem a9 : arcF 35 190464 231424 355 103993 10 4 4 sS sC = true := by decide +kernel
theorem a10 : arcF 35 231424 251904 355 103993 9 5 4 sS sC = true := by decide +kernel
theorem a11 : arcF 35 251904 259584 355 103993 7 6 6 sS sC = true := by decide +kernel
theorem a12 : arcF 35 259584 261984 312689 208341 6 5 10 sS sC = true := by decide +kernel
theorem a13 : arcF 35 261984 262104 1146408 833719 6 5 12 sS sC = true := by decide +kernel
theorem a14 : arcF 35 262104 262134 1146408 4272943 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 35 true 10 312689 208341 sS sC = true := by decide +kernel
theorem ps : skipOk false 35 sS = true := by decide +kernel
theorem pc : skipOk true 35 sC = true := by decide +kernel

end S35

namespace S36

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8875021, 8915510, 8941718, 9141068, 9309366, 9524856, 9950396, 10086412, 10099449, 10488561, 10563170, 10662166,
    10757642, 11024800, 11065958, 11127050, 11228650, 11544339, 11640203, 12157581, 12202891, 12273783, 12473331, 12764591,
    12956121, 13056524, 13271154, 13949870, 14190390, 14286307, 14527468, 15154119, 15339680, 15352933, 15811146, 16206300,
    16711981, 16714028]

def sC : List Nat := [8407831, 8554463, 8911407, 9136043, 9313420, 10070946, 10084434, 10205994, 10214960, 10532029, 10803074, 10997201,
    11198313, 11460832, 11477900, 11804503, 12045360, 12077539, 12421978, 12502692, 12832888, 12906572, 13290771, 13891374,
    14667130, 15060173, 15517022, 15593879, 15702530, 16106082, 16167814, 16232123, 16315549, 16502291, 16626376, 16768182]

theorem lo : tailF 36 false 10 573204 260515 sS sC = true := by decide +kernel
theorem a0 : arcF 36 10 40 573204 4846147 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 36 40 320 573204 260515 5 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 36 320 2560 52174 260515 6 5 9 sS sC = true := by decide +kernel
theorem a3 : arcF 36 2560 10240 355 51819 6 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 36 10240 51200 355 51819 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 36 51200 81920 355 51819 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 36 81920 122880 355 51819 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 36 122880 169984 355 51819 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 36 169984 210944 355 51819 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 36 210944 251904 355 51819 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 36 251904 259584 355 51819 6 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 36 259584 261824 52174 260515 6 5 9 sS sC = true := by decide +kernel
theorem a12 : arcF 36 261824 262104 573204 260515 5 4 12 sS sC = true := by decide +kernel
theorem a13 : arcF 36 262104 262134 573204 4846147 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 36 true 10 573204 260515 sS sC = true := by decide +kernel
theorem ps : skipOk false 36 sS = true := by decide +kernel
theorem pc : skipOk true 36 sC = true := by decide +kernel

end S36

namespace S37

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8565200, 8648790, 8824543, 8911526, 8940971, 9026563, 9333075, 9683811, 9758285, 9760596, 9820106, 10243660, 10386333,
    10521111, 11185996, 11508686, 11824325, 12214134, 12464965, 12768545, 12781244, 12930127, 13091630, 13163481, 14385326,
    15259037, 15290174, 15570348, 15605643, 16376504]

def sC : List Nat := [8548706, 8729097, 8828819, 8881196, 9054069, 9256994, 9537951, 9709309, 10071437, 10152968, 10224998, 10427465,
    10718159, 10924685, 11108877, 11592666, 13031721, 13145695, 13376421, 13493932, 13601802, 13626602, 13644644, 14514580,
    14565995, 15611622, 16411970, 16473592, 16509321, 16678997]

theorem lo : tailF 37 false 10 286602 260515 sS sC = true := by decide +kernel
theorem a0 : arcF 37 10 80 286602 5132749 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 37 80 640 286602 260515 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 37 640 5120 26087 260515 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 37 5120 20480 26087 25732 8 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 37 20480 61440 355 25732 7 7 4 sS sC = true := by decide +kernel
theorem a5 : arcF 37 61440 102400 355 25732 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 37 102400 149504 355 25732 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 37 149504 190464 355 25732 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 37 190464 231424 355 25732 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 37 231424 257024 26087 25732 8 6 5 sS sC = true := by decide +kernel
theorem a10 : arcF 37 257024 261504 26087 260515 7 5 8 sS sC = true := by decide +kernel
theorem a11 : arcF 37 261504 262064 286602 260515 6 4 11 sS sC = true := by decide +kernel
theorem a12 : arcF 37 262064 262134 286602 4846147 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 37 true 10 286602 260515 sS sC = true := by decide +kernel
theorem ps : skipOk false 37 sS = true := by decide +kernel
theorem pc : skipOk true 37 sC = true := by decide +kernel

end S37
end AsIf.Sinf
