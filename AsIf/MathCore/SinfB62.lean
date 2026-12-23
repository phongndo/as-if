import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 62, 63, 64. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S62

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8859332, 9491456, 9601294, 9603945, 9846260, 9848784, 9884934, 9895527, 10152949, 10161019, 10419308, 10621985,
    10653914, 10688670, 11060273, 11363850, 11363933, 11420560, 11493411, 12044894, 12267011, 12605134, 13155878, 13188197,
    13219545, 14077549, 14117450, 14117780, 14471807, 14623496, 14659717, 14831111, 14912488, 14974108, 15050575, 15051209,
    15140040, 15251687, 15433385, 15777683, 15848567, 16686808]

def sC : List Nat := [8509009, 8620568, 8684130, 9070776, 9446732, 9739234, 9882366, 10282426, 10483244, 10529275, 10665917, 10695578,
    10779654, 10877731, 10943359, 10952636, 11075279, 11198715, 11508543, 11582561, 11609393, 12132044, 12138944, 12502831,
    13101268, 13106367, 13408290, 13430404, 13554220, 13613934, 13985701, 14681200, 15281552, 15950210, 16195938, 16201321,
    16325697, 16469873, 16496171]

theorem lo : tailF 62 false 10 511634 60335 sS sC = true := by decide +kernel
theorem a0 : arcF 62 10 80 511634 2106871 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 62 80 1280 511634 60335 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 62 1280 5120 89289 60335 6 7 7 sS sC = true := by decide +kernel
theorem a3 : arcF 62 5120 20480 28954 2427 7 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 62 20480 61440 28954 2427 6 8 4 sS sC = true := by decide +kernel
theorem a5 : arcF 62 61440 102400 28954 2427 6 8 4 sS sC = true := by decide +kernel
theorem a6 : arcF 62 102400 149504 28954 2427 6 8 4 sS sC = true := by decide +kernel
theorem a7 : arcF 62 149504 190464 28954 2427 6 8 4 sS sC = true := by decide +kernel
theorem a8 : arcF 62 190464 231424 28954 2427 6 8 4 sS sC = true := by decide +kernel
theorem a9 : arcF 62 231424 251904 28954 2427 7 7 4 sS sC = true := by decide +kernel
theorem a10 : arcF 62 251904 260864 89289 60335 6 7 7 sS sC = true := by decide +kernel
theorem a11 : arcF 62 260864 262064 511634 60335 5 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 62 262064 262134 511634 2106871 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 62 true 10 511634 60335 sS sC = true := by decide +kernel
theorem ps : skipOk false 62 sS = true := by decide +kernel
theorem pc : skipOk true 62 sC = true := by decide +kernel

end S62

namespace S63

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8914962, 9245090, 9284110, 9498423, 9588552, 9634250, 9827340, 9962406, 10182440, 10239197, 10349611, 10595114,
    10826521, 10954578, 11177088, 11528314, 11563734, 11649730, 11851875, 11886823, 12069536, 12403534, 12426928, 12624630,
    12791319, 12813865, 12873090, 13495460, 13738056, 13857619, 14011130, 14033422, 14106841, 14345964, 14908951, 15284119,
    15524745, 15967735, 16119679, 16404673, 16596111]

def sC : List Nat := [8438968, 8469637, 9282377, 9302750, 10337486, 10660480, 10706324, 10751184, 11086179, 11471674, 11539091, 11701115,
    11828015, 12439220, 12543110, 12627857, 12685508, 12796483, 12860426, 12911170, 12956497, 13008701, 13147103, 13252236,
    13258273, 13645144, 13693761, 13723764, 14075036, 14173742, 14205042, 14252509, 14491582, 15704159, 15713162, 16066637,
    16098402, 16320570]

theorem lo : tailF 63 false 10 255817 60335 sS sC = true := by decide +kernel
theorem a0 : arcF 63 10 80 255817 2362688 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 63 80 640 255817 1595237 7 4 11 sS sC = true := by decide +kernel
theorem a2 : arcF 63 640 5120 255817 60335 6 7 8 sS sC = true := by decide +kernel
theorem a3 : arcF 63 5120 20480 14477 60335 8 6 5 sS sC = true := by decide +kernel
theorem a4 : arcF 63 20480 61440 14477 2427 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 63 61440 102400 14477 2427 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 63 102400 149504 14477 2427 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 63 149504 190464 14477 2427 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 63 190464 231424 14477 2427 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 63 231424 251904 14477 2427 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 63 251904 261504 255817 60335 6 7 8 sS sC = true := by decide +kernel
theorem a11 : arcF 63 261504 262064 255817 1595237 7 4 11 sS sC = true := by decide +kernel
theorem a12 : arcF 63 262064 262134 255817 2362688 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 63 true 10 255817 60335 sS sC = true := by decide +kernel
theorem ps : skipOk false 63 sS = true := by decide +kernel
theorem pc : skipOk true 63 sC = true := by decide +kernel

end S63

namespace S64

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8721466, 8746505, 9216053, 9474531, 9980620, 10119691, 10176337, 10632038, 11117483, 11699177, 13066203, 13136346,
    13353852, 13642349, 14135686, 14213729, 14681595, 14938403, 14998871, 15685267, 15771715, 15921868]

def sC : List Nat := [8474377, 9396902, 9421084, 9556535, 9644513, 9934853, 10088850, 10128251, 10139331, 10169613, 10169753, 10197968,
    10234318, 10336600, 10384878, 10524275, 10558533, 10747484, 11137885, 11140222, 11530341, 11797569, 12450170, 12837563,
    13222738, 13237351, 13275185, 13389263, 13646065, 13830478, 14153724, 14256132, 14465699, 14507865, 15028525, 15535059,
    15742154, 15806655, 16007532, 16030833, 16074440, 16345871, 16503511, 16591009]

theorem lo : tailF 64 false 10 255817 158076 sS sC = true := by decide +kernel
theorem a0 : arcF 64 10 40 255817 1181344 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 64 40 160 255817 1181344 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 64 160 1280 255817 158076 5 5 10 sS sC = true := by decide +kernel
theorem a3 : arcF 64 1280 10240 97741 60335 7 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 64 10240 40960 14477 8452 7 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 64 40960 81920 14477 8452 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 64 81920 122880 14477 8452 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 64 122880 159744 6025 8452 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 64 159744 200704 14477 8452 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 64 200704 241664 14477 8452 7 7 3 sS sC = true := by decide +kernel
theorem a10 : arcF 64 241664 260864 97741 60335 7 6 7 sS sC = true := by decide +kernel
theorem a11 : arcF 64 260864 261984 255817 158076 5 5 10 sS sC = true := by decide +kernel
theorem a12 : arcF 64 261984 262104 255817 1181344 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 64 262104 262134 255817 1181344 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 64 true 10 255817 158076 sS sC = true := by decide +kernel
theorem ps : skipOk false 64 sS = true := by decide +kernel
theorem pc : skipOk true 64 sC = true := by decide +kernel

end S64
end AsIf.Sinf
