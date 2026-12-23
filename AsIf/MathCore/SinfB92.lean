import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 92, 93, 94. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S92

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8416478, 8860349, 8900793, 9082918, 9168063, 9238165, 9305252, 9319116, 9789037, 10374909, 10466066, 10765223,
    10830116, 11070704, 11084843, 11349215, 11441039, 11970907, 12148176, 12364984, 12450642, 12621898, 12941743, 13098352,
    13242729, 13577947, 13738362, 13832151, 13867346, 13899613, 14017644, 14096829, 14294864, 14420803, 14508766, 14651251,
    14803411, 14858620, 15453151, 15721788, 16037930, 16045153, 16245948, 16342509, 16344660, 16570609, 16612403]

def sC : List Nat := [8620088, 8887951, 8999503, 9328097, 9596527, 9669663, 9677693, 9802630, 11130860, 11138192, 11164177, 11225834,
    11226775, 11503002, 11668099, 11792035, 11842030, 12256789, 12557050, 12767609, 12955884, 13077342, 13135155, 13328398,
    13740952, 14014936, 14045123, 14213090, 14279672, 14484532, 14626477, 14773279, 15529130, 15685855, 15948173, 16575851,
    16687614]

theorem lo : tailF 92 false 10 1126547 139637 sS sC = true := by decide +kernel
theorem a0 : arcF 92 10 80 1126547 139637 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 92 80 640 1126547 139637 5 6 11 sS sC = true := by decide +kernel
theorem a2 : arcF 92 640 2560 9451 139637 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 92 2560 10240 9451 120735 8 5 6 sS sC = true := by decide +kernel
theorem a4 : arcF 92 10240 40960 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 92 40960 81920 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 92 81920 122880 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 92 122880 169984 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 92 169984 210944 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 92 210944 251904 9451 7323 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 92 251904 259584 9451 120735 8 5 6 sS sC = true := by decide +kernel
theorem a11 : arcF 92 259584 261504 9451 139637 6 7 8 sS sC = true := by decide +kernel
theorem a12 : arcF 92 261504 262064 1126547 139637 5 6 11 sS sC = true := by decide +kernel
theorem a13 : arcF 92 262064 262134 1126547 139637 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 92 true 10 1126547 139637 sS sC = true := by decide +kernel
theorem ps : skipOk false 92 sS = true := by decide +kernel
theorem pc : skipOk true 92 sC = true := by decide +kernel

end S92

namespace S93

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8466928, 8622702, 8900836, 9063828, 9124256, 9301120, 9811760, 9928532, 10052863, 10061020, 10072635, 10412501,
    11013113, 11113693, 11201387, 11294223, 11870145, 12025544, 12651066, 12750018, 12781864, 12879264, 13175706, 13281659,
    13529583, 13556075, 13905052, 14488168, 14748353, 15070652, 15170850, 15352020, 15688979, 15804655, 15881024, 15942026,
    16302387, 16316603, 16593504, 16629640, 16702760]

def sC : List Nat := [9065736, 9076994, 9328891, 9332657, 9456924, 9598241, 9803405, 10217588, 10822317, 11003243, 11554223, 11696708,
    12232942, 12302157, 12432962, 13174754, 13184112, 13223794, 13225266, 13371461, 13706751, 13778209, 13849286, 14081140,
    14323397, 14356285, 14783326, 15600940, 15683805, 15870924, 15951867, 16684156]

theorem lo : tailF 93 false 10 493455 139637 sS sC = true := by decide +kernel
theorem a0 : arcF 93 10 40 1126547 633092 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 93 40 320 1126547 633092 6 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 93 320 2560 353818 139637 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 93 2560 10240 9451 65093 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 93 10240 51200 9451 17838 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 93 51200 92160 9451 8387 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 93 92160 139264 9451 8387 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 93 139264 180224 9451 8387 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 93 180224 210944 9451 8387 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 93 210944 251904 9451 17838 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 93 251904 259584 9451 65093 7 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 93 259584 261824 353818 139637 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 93 261824 262104 1126547 633092 6 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 93 262104 262134 1126547 633092 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 93 true 10 493455 139637 sS sC = true := by decide +kernel
theorem ps : skipOk false 93 sS = true := by decide +kernel
theorem pc : skipOk true 93 sC = true := by decide +kernel

end S93

namespace S94

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8548386, 8803610, 8894012, 9598793, 9716812, 9724739, 10100839, 10226293, 10366386, 10409847, 10466380, 10516137,
    10589559, 10694468, 10764067, 10881992, 11472569, 12030986, 12257638, 12580088, 13202769, 13217135, 13254175, 13362548,
    13398792, 13453168, 13987977, 14136187, 14207143, 14620270, 14852216, 14932978, 15044372]

def sC : List Nat := [8391288, 8661894, 8814418, 8940942, 9257006, 9288990, 9336953, 9349492, 9360392, 9370580, 10290317, 10525925, 10651885,
    10905754, 11017975, 11080196, 11097535, 11184660, 11490403, 11784234, 11888811, 11946100, 12158689, 12663025, 12676101,
    12814688, 13088813, 13275173, 13515725, 13806334, 14138471, 14308975, 15135783, 15307099, 15434898, 16047549, 16262097,
    16357434, 16644636, 16749349]

theorem lo : tailF 94 false 10 1126547 316546 sS sC = true := by decide +kernel
theorem a0 : arcF 94 10 40 1126547 316546 5 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 94 40 320 1126547 316546 6 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 94 320 1280 176909 316546 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 94 1280 5120 37272 139637 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 94 5120 20480 37272 27821 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 94 20480 61440 9451 8919 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 94 61440 102400 9451 8919 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 94 102400 149504 9451 8919 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 94 149504 190464 9451 8919 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 94 190464 231424 9451 8919 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 94 231424 251904 9451 27821 8 6 4 sS sC = true := by decide +kernel
theorem a11 : arcF 94 251904 259584 37272 27821 7 6 6 sS sC = true := by decide +kernel
theorem a12 : arcF 94 259584 261504 37272 139637 6 5 8 sS sC = true := by decide +kernel
theorem a13 : arcF 94 261504 262064 1126547 316546 6 6 11 sS sC = true := by decide +kernel
theorem a14 : arcF 94 262064 262134 1126547 316546 5 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 94 true 10 1126547 316546 sS sC = true := by decide +kernel
theorem ps : skipOk false 94 sS = true := by decide +kernel
theorem pc : skipOk true 94 sC = true := by decide +kernel

end S94
end AsIf.Sinf
