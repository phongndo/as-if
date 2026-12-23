import AsIf.MathCore.SinfPoint

/-! The sweeps of `sinf` and `cosf` for the inputs `X*2^(t-35)`, `2^23 ≤ X < 2^24`, with t = 23, 24, 25. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace AsIf.Sinf

namespace S23

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8497645, 8806366, 8907684, 8984974, 9013428, 9108393, 9205835, 9335540, 9355058, 9381162, 9445437, 9601946, 10383693,
    10608324, 10969696, 10980617, 10984447, 11248460, 11353144, 11387241, 11434286, 12239737, 12414493, 12970966, 13191083,
    13313584, 13395839, 14495545, 14583146, 14801806, 15162522, 15397264, 16058978, 16215933, 16277070, 16485031, 16610810]

def sC : List Nat := [8434473, 8790918, 8894131, 9235923, 9653172, 10140772, 10163545, 10260117, 10339217, 10776730, 11790370, 12589123,
    12734008, 12901937, 13659432, 13677546, 14871724, 15072251, 15253876, 15479187, 15520075, 16224962, 16230101, 16417891,
    16550027]

theorem lo : tailF 23 false 10 707738 347435 sS sC = true := by decide +kernel
theorem a0 : arcF 23 10 80 707738 1762911 4 3 14 sS sC = true := by decide +kernel
theorem a1 : arcF 23 80 640 707738 347435 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 23 640 2560 12868 347435 7 5 8 sS sC = true := by decide +kernel
theorem a3 : arcF 23 2560 10240 12868 90075 9 4 6 sS sC = true := by decide +kernel
theorem a4 : arcF 23 10240 51200 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a5 : arcF 23 51200 81920 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a6 : arcF 23 81920 122880 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a7 : arcF 23 122880 169984 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a8 : arcF 23 169984 210944 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a9 : arcF 23 210944 251904 12868 12867 8 6 4 sS sC = true := by decide +kernel
theorem a10 : arcF 23 251904 259584 12868 90075 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 23 259584 261504 12868 347435 7 5 8 sS sC = true := by decide +kernel
theorem a12 : arcF 23 261504 262064 707738 347435 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 23 262064 262134 707738 1762911 4 3 14 sS sC = true := by decide +kernel
theorem hi : tailF 23 true 10 707738 347435 sS sC = true := by decide +kernel
theorem ps : skipOk false 23 sS = true := by decide +kernel
theorem pc : skipOk true 23 sC = true := by decide +kernel

end S23

namespace S24

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8704111, 8805212, 8811562, 9100016, 9132231, 9285018, 9348481, 9367859, 9776977, 9811918, 10114608, 10378097, 10594335,
    10703131, 10872617, 11054003, 11880379, 11974243, 12893358, 12980589, 13067379, 13204664, 13235148, 13241221, 13629591,
    13860104, 14167345, 14538246, 14632500, 14912366, 15331923, 16469029]

def sC : List Nat := [8427230, 8978372, 9371057, 9866687, 10185296, 10872104, 11355216, 11391474, 11771871, 11875661, 12222160, 12809613,
    12873414, 13072354, 13466097, 13572854, 13680778, 13713839, 14094407, 14394316, 14787911, 15045177, 16012966, 16457050,
    16502951]

theorem lo : tailF 24 false 10 353869 347435 sS sC = true := by decide +kernel
theorem a0 : arcF 24 10 80 5642602 1762911 4 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 24 80 640 353869 1055173 6 5 11 sS sC = true := by decide +kernel
theorem a2 : arcF 24 640 2560 6434 347435 7 6 8 sS sC = true := by decide +kernel
theorem a3 : arcF 24 2560 10240 6434 218755 9 4 6 sS sC = true := by decide +kernel
theorem a4 : arcF 24 10240 40960 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a5 : arcF 24 40960 81920 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a6 : arcF 24 81920 122880 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a7 : arcF 24 122880 169984 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a8 : arcF 24 169984 210944 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a9 : arcF 24 210944 251904 6434 6433 9 5 4 sS sC = true := by decide +kernel
theorem a10 : arcF 24 251904 259584 6434 218755 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 24 259584 261504 6434 347435 7 6 8 sS sC = true := by decide +kernel
theorem a12 : arcF 24 261504 262064 353869 1055173 6 5 11 sS sC = true := by decide +kernel
theorem a13 : arcF 24 262064 262134 5642602 1762911 4 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 24 true 10 353869 347435 sS sC = true := by decide +kernel
theorem ps : skipOk false 24 sS = true := by decide +kernel
theorem pc : skipOk true 24 sC = true := by decide +kernel

end S24

namespace S25

/-- The inputs that the error analysis leaves. -/
def sS : List Nat := [8395013, 8428624, 8761799, 8817075, 9766266, 10053348, 10066328, 10141773, 10153602, 10295427, 10378162, 10569135,
    10842288, 11054801, 11149881, 11163061, 11521492, 11751360, 11981356, 12436307, 12556683, 12580792, 13099649, 13712967,
    13737797, 14424813, 14725211, 14800083, 14948033, 15053576, 15113377, 15587157]

def sC : List Nat := [8598168, 8689724, 8808954, 9016756, 9022501, 9576373, 10226719, 10466776, 10935009, 10937041, 10997306, 11065771,
    11250590, 11407296, 11534110, 12255134, 12785176, 12815188, 12947887, 12990505, 13058876, 13063909, 13273747, 14930054,
    15005694, 15152634, 15201977, 15215709, 15231748, 15697395, 16304618, 16532713, 16735637]

theorem lo : tailF 25 false 10 353869 350652 sS sC = true := by decide +kernel
theorem a0 : arcF 25 10 40 2821301 4584212 5 5 14 sS sC = true := by decide +kernel
theorem a1 : arcF 25 40 320 1058390 704521 5 5 12 sS sC = true := by decide +kernel
theorem a2 : arcF 25 320 2560 3217 350652 6 6 9 sS sC = true := by decide +kernel
theorem a3 : arcF 25 2560 10240 3217 286312 9 4 6 sS sC = true := by decide +kernel
theorem a4 : arcF 25 10240 40960 3217 3216 10 4 4 sS sC = true := by decide +kernel
theorem a5 : arcF 25 40960 81920 3217 3216 9 5 3 sS sC = true := by decide +kernel
theorem a6 : arcF 25 81920 122880 3217 3216 9 5 3 sS sC = true := by decide +kernel
theorem a7 : arcF 25 122880 169984 3217 16084 8 6 3 sS sC = true := by decide +kernel
theorem a8 : arcF 25 169984 210944 3217 3216 9 5 3 sS sC = true := by decide +kernel
theorem a9 : arcF 25 210944 251904 3217 3216 10 4 4 sS sC = true := by decide +kernel
theorem a10 : arcF 25 251904 259584 3217 286312 9 4 6 sS sC = true := by decide +kernel
theorem a11 : arcF 25 259584 261824 3217 350652 6 6 9 sS sC = true := by decide +kernel
theorem a12 : arcF 25 261824 262104 1058390 704521 5 5 12 sS sC = true := by decide +kernel
theorem a13 : arcF 25 262104 262134 2821301 4584212 5 5 14 sS sC = true := by decide +kernel
theorem hi : tailF 25 true 10 353869 350652 sS sC = true := by decide +kernel
theorem ps : skipOk false 25 sS = true := by decide +kernel
theorem pc : skipOk true 25 sC = true := by decide +kernel

end S25
end AsIf.Sinf
