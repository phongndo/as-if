import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 20, 21, 22. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S20

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8712488, 9925807, 9966825, 9996128, 10562971, 11067881, 11146847, 11396049, 11447404, 11725052, 12144121, 12190851,
    12658102, 13134769, 13150049, 13420201, 13427387, 13971907, 14785289, 14951413, 14972907, 15331242, 15337884, 15752093,
    15930530, 16322132, 16383892, 16608004, 16628103]

def sC : List Nat := [8809343, 8903870, 9213124, 9469900, 10386842, 10847821, 11062876, 11117845, 11365431, 11626725, 12379349, 12544430,
    13027925, 13746214, 14239711, 14664333, 14938246, 14939887, 15363713, 15495986, 15590054, 15721027, 16083645, 16189457]

theorem lo : tailF 20 false 10 720606 308831 sS sC = true := by decide +kernel
theorem a0 : arcF 20 10 80 2470649 1750043 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 20 80 640 720606 308831 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 20 640 2560 102944 102943 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 20 2560 10240 1 102943 7 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 20 10240 40960 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 20 40960 81920 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a6 : arcF 20 81920 122880 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a7 : arcF 20 122880 169984 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a8 : arcF 20 169984 210944 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a9 : arcF 20 210944 251904 1 102943 9 5 4 sS sC = true := by decide +kernel
theorem a10 : arcF 20 251904 259584 1 102943 7 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 20 259584 261504 102944 102943 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 20 261504 262064 720606 308831 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 20 262064 262134 2470649 1750043 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 20 true 10 720606 308831 sS sC = true := by decide +kernel
theorem ps : skipOk false 20 sS = true := by decide +kernel
theorem pc : skipOk true 20 sC = true := by decide +kernel

end S20

namespace S21

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8705586, 8712018, 9261969, 9469917, 10080613, 10115906, 10260815, 10329753, 10704511, 11194296, 11374710, 11940285,
    12401644, 12576869, 12589905, 12987897, 13231207, 13332720, 13464646, 13589467, 14320289, 14372279, 14687466, 14697216,
    15211368, 15354860, 15573824, 16139253, 16493895]

def sC : List Nat := [9075294, 9445875, 9521275, 9919629, 10159733, 10759150, 10868526, 10920002, 11377991, 11767668, 11884934, 11965962,
    12431089, 12780540, 13242062, 13466915, 13536568, 13811860, 14048416, 14832773, 14923800, 15182696, 15363527, 15370170,
    16016153, 16072780, 16132426, 16171387, 16270606, 16621048]

theorem lo : tailF 21 false 10 360303 308831 sS sC = true := by decide +kernel
theorem a0 : arcF 21 10 80 2470649 2110346 5 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 21 80 640 360303 308831 6 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 21 640 2560 51472 257359 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 21 2560 10240 1 51471 6 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 21 10240 40960 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 21 40960 81920 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 21 81920 122880 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 21 122880 169984 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 21 169984 210944 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 21 210944 251904 1 51471 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 21 251904 259584 1 51471 6 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 21 259584 261504 51472 257359 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 21 261504 262064 360303 308831 6 4 11 sS sC = true := by decide +kernel
theorem a13 : arcF 21 262064 262134 2470649 2110346 5 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 21 true 10 360303 308831 sS sC = true := by decide +kernel
theorem ps : skipOk false 21 sS = true := by decide +kernel
theorem pc : skipOk true 21 sC = true := by decide +kernel

end S21

namespace S22

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8398484, 8644551, 9220460, 9326381, 9372665, 9494081, 9704062, 10058953, 10111330, 10539439, 10761444, 11495884,
    12486642, 12597956, 12754724, 12867724, 12879007, 13145079, 13165520, 13213769, 13399866, 13554895, 13956533, 14851324,
    14923473, 15720895, 15770723, 15810754, 15847893, 16282726, 16639918]

def sC : List Nat := [8441480, 8502655, 9119836, 9688860, 9745275, 10146319, 10255642, 10305874, 10354770, 10422375, 10446242, 10749697,
    11049547, 11054037, 11659048, 11793610, 12057288, 12186943, 12357282, 12514161, 13244629, 13417022, 13747030, 13822928,
    14023441, 14679095, 14860679, 15786230, 15801201, 15832847, 16140612, 16670268]

theorem lo : tailF 22 false 10 360303 334567 sS sC = true := by decide +kernel
theorem a0 : arcF 22 10 40 2470649 1055173 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 22 40 160 360303 1055173 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 22 160 1280 360303 334567 6 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 22 1280 5120 25736 102943 8 4 7 sS sC = true := by decide +kernel
theorem a4 : arcF 22 5120 20480 25736 25735 8 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 22 20480 61440 1 25735 7 7 4 sS sC = true := by decide +kernel
theorem a6 : arcF 22 61440 102400 1 25735 7 7 4 sS sC = true := by decide +kernel
theorem a7 : arcF 22 102400 149504 1 25735 7 7 4 sS sC = true := by decide +kernel
theorem a8 : arcF 22 149504 190464 1 25735 7 7 4 sS sC = true := by decide +kernel
theorem a9 : arcF 22 190464 231424 1 25735 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 22 231424 257024 25736 25735 8 6 5 sS sC = true := by decide +kernel
theorem a11 : arcF 22 257024 260864 25736 102943 8 4 7 sS sC = true := by decide +kernel
theorem a12 : arcF 22 260864 261984 360303 334567 6 5 10 sS sC = true := by decide +kernel
theorem a13 : arcF 22 261984 262104 360303 1055173 5 5 12 sS sC = true := by decide +kernel
theorem a14 : arcF 22 262104 262134 2470649 1055173 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 22 true 10 360303 334567 sS sC = true := by decide +kernel
theorem ps : skipOk false 22 sS = true := by decide +kernel
theorem pc : skipOk true 22 sC = true := by decide +kernel

end S22
end AsIf.Sinf
