import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 134, 135, 136. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S134

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8685495, 8695656, 8812445, 9088856, 9208554, 9511154, 9752938, 9911465, 9929993, 9985075, 10119770, 10555898, 10882468,
    10892004, 10948033, 11583544, 11709931, 12059992, 12175243, 12274486, 12341608, 13046519, 13110807, 13117857, 13515841,
    13529271, 13561786, 13604306, 13920602, 14095015, 14250094, 14628338, 14989626, 15057531, 15308638, 15380560, 15442762,
    15656519, 15968366, 16029690, 16442394, 16590379, 16597869, 16663034, 16687939]

def sC : List Nat := [9311831, 9447207, 9471359, 9661954, 9744451, 9833132, 10571820, 10605170, 10746271, 11187158, 11217075, 11472754,
    11790047, 11953559, 12165045, 12196180, 12485102, 12504459, 12689096, 13439369, 13791548, 14625097, 14705579, 15022739,
    15095326, 15277854, 15432936, 15544652, 15668407, 15863464, 15866628, 15902304, 16283643, 16321964, 16346466]

theorem lo : tailF 134 false 10 398913 289828 sS sC = true := by decide +kernel
theorem a0 : arcF 134 10 40 2465136 688741 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 134 40 160 398913 688741 4 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 134 160 640 109085 289828 5 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 134 640 5120 109085 71658 7 5 8 sS sC = true := by decide +kernel
theorem a4 : arcF 134 5120 20480 3196 34231 7 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 134 20480 61440 3196 34231 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 134 61440 102400 3196 18251 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 134 102400 149504 3196 18251 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 134 149504 190464 3196 18251 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 134 190464 231424 3196 18251 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 134 231424 257024 3196 34231 7 6 5 sS sC = true := by decide +kernel
theorem a11 : arcF 134 257024 261504 109085 71658 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 134 261504 262064 398913 688741 5 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 134 262064 262134 2465136 688741 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 134 true 10 398913 289828 sS sC = true := by decide +kernel
theorem ps : skipOk false 134 sS = true := by decide +kernel
theorem pc : skipOk true 134 sC = true := by decide +kernel

end S134

namespace S135

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8538444, 9030515, 9323932, 9413980, 9490844, 10162671, 10273922, 10497813, 11284666, 11300899, 11602344, 11648790,
    11907445, 12397940, 12625835, 12653178, 12707887, 12756188, 12797961, 12839728, 13140377, 13810760, 13859665, 13860961,
    14192831, 14255348, 14335025, 15151787, 15410072, 15432395, 15527099, 15932782, 16195083, 16386627, 16464862, 16673844]

def sC : List Nat := [8937016, 9056463, 9075182, 9171558, 9229994, 9270833, 9851380, 9875150, 9947635, 10048286, 10267747, 10767531,
    10928460, 11666389, 11725846, 11767218, 11810934, 12002572, 12028655, 12033148, 12435522, 12953415, 13090332, 13152261,
    13175985, 13827419, 13830332, 13941808, 14178130, 14223975, 14658825, 14882396, 15221779, 15271282, 16004339, 16321381,
    16636764, 16765684]

theorem lo : tailF 135 false 10 543827 144914 sS sC = true := by decide +kernel
theorem a0 : arcF 135 10 40 1232568 688741 6 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 135 40 320 1232568 688741 6 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 135 320 1280 109085 144914 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 135 1280 5120 109085 35829 6 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 135 5120 20480 1598 35829 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 135 20480 61440 1598 35829 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 135 61440 102400 1598 35829 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 135 102400 139264 1598 35829 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 135 139264 180224 1598 35829 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 135 180224 221184 1598 35829 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 135 221184 251904 1598 35829 8 6 4 sS sC = true := by decide +kernel
theorem a11 : arcF 135 251904 259584 1598 35829 6 6 6 sS sC = true := by decide +kernel
theorem a12 : arcF 135 259584 261504 109085 144914 6 6 8 sS sC = true := by decide +kernel
theorem a13 : arcF 135 261504 262064 543827 144914 4 5 11 sS sC = true := by decide +kernel
theorem a14 : arcF 135 262064 262134 1232568 688741 6 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 135 true 10 543827 144914 sS sC = true := by decide +kernel
theorem ps : skipOk false 135 sS = true := by decide +kernel
theorem pc : skipOk true 135 sC = true := by decide +kernel

end S135

namespace S136

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8562318, 8670620, 8949346, 9540923, 9611854, 9756641, 9991854, 10436685, 10566261, 10641729, 10686854, 10737018,
    10921260, 11002825, 11007370, 11250403, 11378620, 11486444, 11695419, 13333817, 13400848, 13742223, 13984972, 14232973,
    14264171, 14377648, 14450623, 14790687, 15676291, 15815041, 16377056, 16752413]

def sC : List Nat := [8634235, 8807669, 8889099, 9123737, 9286488, 9420877, 9573108, 9690402, 9874990, 10122274, 10230256, 10242034,
    10267978, 10521676, 10565783, 10595135, 10759756, 11003787, 11032039, 11159659, 11256758, 11310235, 11649358, 11678344,
    11694176, 11759481, 11906740, 12068894, 12129927, 12300661, 12497693, 12564718, 12760900, 12783160, 13308028, 14159285,
    14222071, 15074977, 15227299, 15272893, 15550464, 15574882, 16113922]

theorem lo : tailF 136 false 10 616284 72457 sS sC = true := by decide +kernel
theorem a0 : arcF 136 10 40 616284 72457 6 2 14 sS sC = true := by decide +kernel
theorem a1 : arcF 136 40 160 616284 72457 6 4 12 sS sC = true := by decide +kernel
theorem a2 : arcF 136 160 1280 616284 72457 5 6 10 sS sC = true := by decide +kernel
theorem a3 : arcF 136 1280 5120 36628 72457 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 136 5120 20480 799 35829 7 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 136 20480 61440 799 35829 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 136 61440 102400 799 35829 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 136 102400 149504 799 35829 9 5 3 sS sC = true := by decide +kernel
theorem a8 : arcF 136 149504 190464 799 35829 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 136 190464 231424 799 35829 9 5 3 sS sC = true := by decide +kernel
theorem a10 : arcF 136 231424 251904 799 35829 8 6 4 sS sC = true := by decide +kernel
theorem a11 : arcF 136 251904 259584 36628 72457 7 6 6 sS sC = true := by decide +kernel
theorem a12 : arcF 136 259584 261824 616284 72457 5 7 9 sS sC = true := by decide +kernel
theorem a13 : arcF 136 261824 262064 616284 72457 6 5 11 sS sC = true := by decide +kernel
theorem a14 : arcF 136 262064 262134 616284 72457 6 2 14 sS sC = true := by decide +kernel
theorem hi : tailF 136 true 10 616284 72457 sS sC = true := by decide +kernel
theorem ps : skipOk false 136 sS = true := by decide +kernel
theorem pc : skipOk true 136 sC = true := by decide +kernel

end S136
end AsIf.Sinf
