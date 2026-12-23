import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 53, 54, 55. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S53

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8441541, 8458575, 8930251, 9039279, 9076511, 9099335, 9276142, 9763368, 9789201, 9890439, 10481257, 10663214, 10882698,
    11281818, 11315243, 11482308, 11752210, 12172025, 12372148, 12444558, 12892440, 12965098, 13222517, 13356860, 13812213,
    14053157, 14292723, 14399284, 14564376, 14569897, 14588405, 14599824, 15166544, 15176369, 15538712, 15664645, 16084349,
    16191275]

def sC : List Nat := [8793663, 9222157, 9519151, 10107512, 10361275, 10410143, 10848759, 11384920, 11478698, 11655369, 12347524, 12363189,
    12545540, 12934894, 13031728, 13051045, 13575238, 13826394, 14134118, 14205368, 14269622, 14479528, 15682550, 15896126,
    16031555, 16113641, 16150879, 16546986]

theorem lo : tailF 53 false 10 229035 188966 sS sC = true := by decide +kernel
theorem a0 : arcF 53 10 80 3733319 876071 3 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 53 80 640 229035 876071 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 53 640 2560 40069 188966 6 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 53 2560 30720 40069 28690 7 6 6 sS sC = true := by decide +kernel
theorem a4 : arcF 53 30720 71680 11379 5932 7 7 3 sS sC = true := by decide +kernel
theorem a5 : arcF 53 71680 112640 11379 5932 7 7 3 sS sC = true := by decide +kernel
theorem a6 : arcF 53 112640 149504 11379 5932 7 7 3 sS sC = true := by decide +kernel
theorem a7 : arcF 53 149504 190464 11379 5932 7 7 3 sS sC = true := by decide +kernel
theorem a8 : arcF 53 190464 231424 11379 5932 7 7 3 sS sC = true := by decide +kernel
theorem a9 : arcF 53 231424 259584 40069 28690 7 6 6 sS sC = true := by decide +kernel
theorem a10 : arcF 53 259584 261504 40069 188966 6 6 8 sS sC = true := by decide +kernel
theorem a11 : arcF 53 261504 262064 229035 876071 6 5 11 sS sC = true := by decide +kernel
theorem a12 : arcF 53 262064 262134 3733319 876071 3 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 53 true 10 229035 188966 sS sC = true := by decide +kernel
theorem ps : skipOk false 53 sS = true := by decide +kernel
theorem pc : skipOk true 53 sC = true := by decide +kernel

end S53

namespace S54

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [9002793, 9008191, 9281325, 9567866, 9580134, 9830396, 11047623, 11205069, 11333216, 11653375, 11998394, 12251818,
    12491959, 12747349, 13415995, 13825517, 13833765, 13870633, 14073937, 14378767, 14467173, 14469136, 14549143, 14961091,
    15189082, 15279571, 15461744, 15539849, 15691685, 15834945, 15970296, 16141225, 16648359]

def sC : List Nat := [8394022, 9061557, 9127534, 9283437, 9381915, 9967677, 10765977, 10776007, 10781030, 11319688, 11567897, 11685719,
    12318028, 12358817, 12527023, 12852790, 13000654, 13400970, 13516184, 13607114, 13625362, 13804740, 13884254, 13954598,
    14252366, 14413375, 14534712, 14725249, 14801692, 14910704, 15161956, 16192358, 16222600, 16413627, 16545817]

theorem lo : tailF 54 false 10 552553 323518 sS sC = true := by decide +kernel
theorem a0 : arcF 54 10 40 4932908 876071 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 54 40 320 2304695 876071 5 6 12 sS sC = true := by decide +kernel
theorem a2 : arcF 54 320 1280 229035 94483 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 54 1280 5120 40069 94483 6 7 7 sS sC = true := by decide +kernel
theorem a4 : arcF 54 5120 40960 40069 14345 7 7 5 sS sC = true := by decide +kernel
theorem a5 : arcF 54 40960 81920 11379 2966 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 54 81920 122880 11379 2966 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 54 122880 169984 11379 2966 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 54 169984 210944 11379 2966 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 54 210944 251904 40069 14345 7 7 5 sS sC = true := by decide +kernel
theorem a10 : arcF 54 251904 259584 40069 14345 6 6 6 sS sC = true := by decide +kernel
theorem a11 : arcF 54 259584 261824 229035 94483 5 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 54 261824 262104 2304695 876071 5 6 12 sS sC = true := by decide +kernel
theorem a13 : arcF 54 262104 262134 4932908 876071 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 54 true 10 552553 323518 sS sC = true := by decide +kernel
theorem ps : skipOk false 54 sS = true := by decide +kernel
theorem pc : skipOk true 54 sC = true := by decide +kernel

end S54

namespace S55

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8851499, 8974484, 8979561, 9129215, 9281440, 9666786, 9840451, 9967325, 10249440, 10477050, 10525906, 10855783,
    10964891, 11025355, 11148817, 11771276, 11897439, 11949219, 12262260, 12282363, 12331543, 12556236, 12969073, 12996552,
    13118024, 13270502, 13503943, 13580360, 14004497, 14027909, 14571545, 14687713, 14776811, 14951712, 14998820, 15048361,
    15214244, 15248389, 15440582, 15525586, 15974025, 16127334, 16159654]

def sC : List Nat := [8439479, 8757153, 9733301, 9781337, 9844905, 9930634, 9938588, 10108378, 10447257, 11404680, 11649387, 11803254,
    12038508, 12102835, 12211126, 13142835, 13992694, 14031716, 14038359, 14199929, 14223514, 14333604, 14621248, 14731592,
    15370097, 15417577, 15818402, 15921519, 16066384, 16067378, 16260616, 16402729, 16457348, 16698916]

theorem lo : tailF 55 false 10 714312 161759 sS sC = true := by decide +kernel
theorem a0 : arcF 55 10 80 2466454 876071 4 4 14 sS sC = true := by decide +kernel
theorem a1 : arcF 55 80 320 714312 161759 5 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 55 320 1280 67276 161759 5 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 55 1280 5120 67276 27207 6 6 7 sS sC = true := by decide +kernel
theorem a4 : arcF 55 5120 30720 40069 27207 7 6 5 sS sC = true := by decide +kernel
theorem a5 : arcF 55 30720 71680 12862 1483 8 6 3 sS sC = true := by decide +kernel
theorem a6 : arcF 55 71680 112640 12862 1483 8 6 3 sS sC = true := by decide +kernel
theorem a7 : arcF 55 112640 159744 12862 1483 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 55 159744 200704 12862 1483 8 6 3 sS sC = true := by decide +kernel
theorem a9 : arcF 55 200704 241664 12862 1483 8 6 3 sS sC = true := by decide +kernel
theorem a10 : arcF 55 241664 259584 67276 27207 6 7 6 sS sC = true := by decide +kernel
theorem a11 : arcF 55 259584 261504 67276 161759 6 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 55 261504 262064 714312 161759 5 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 55 262064 262134 2466454 876071 4 4 14 sS sC = true := by decide +kernel
theorem hi : tailF 55 true 10 714312 161759 sS sC = true := by decide +kernel
theorem ps : skipOk false 55 sS = true := by decide +kernel
theorem pc : skipOk true 55 sC = true := by decide +kernel

end S55
end AsIf.Sinf
