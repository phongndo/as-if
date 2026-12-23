import AsIf.MathCore.LambertWPoints

/-!
The inputs of `lambert_w0f` whose last iterate is exactly a rounding midpoint. Its two words add to a tie, and
round to even. The kernel computes each of these results, and `entryOk` compares it with `w * e^w`.
-/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def ties : List Tie := [
  ⟨0x33000000#32, 0x33000000#32, 0, 0⟩, ⟨0x3824a345#32, 0x3824a19e#32, 0, 0⟩, ⟨0x3d8f0c85#32, 0x3d85fd54#32, 0, 0⟩,
  ⟨0x3dcaaf9c#32, 0x3db92a26#32, 0, 0⟩, ⟨0x42dff411#32, 0x405e4918#32, 1083636797, 1069979085⟩,
  ⟨0x4c51bb6d#32, 0x4171b782#32, 1099863153, 1077434744⟩, ⟨0x5130352e#32, 0x41ac16f6#32, 1103405926, 1078783060⟩,
  ⟨0x51a5a9b1#32, 0x41b0eb74#32, 1103736982, 1078889448⟩, ⟨0x5239e7e1#32, 0x41b71cac#32, 1104160833, 1079021833⟩,
  ⟨0x53d330d8#32, 0x41c80f40#32, 1105317918, 1079363305⟩, ⟨0x53f7ab07#32, 0x41c9490a#32, 1105401451, 1079386913⟩,
  ⟨0x54de9ec4#32, 0x41d323ea#32, 1106072368, 1079571859⟩, ⟨0x599ecb81#32, 0x42031434#32, 1108412789, 1080413679⟩,
  ⟨0x5b73f277#32, 0x420cd3be#32, 1109070451, 1080694284⟩, ⟨0x5c2c8ebb#32, 0x4210dfc4#32, 1109343100, 1080805326⟩,
  ⟨0x6771b81d#32, 0x424dd094#32, 1113428951, 1082160795⟩, ⟨0x6a6b7822#32, 0x425e0abe#32, 1114512310, 1082311691⟩,
  ⟨0x6bbf3304#32, 0x42656576#32, 1115002828, 1082376598⟩, ⟨0x6d450069#32, 0x426db10c#32, 1115555778, 1082447436⟩,
  ⟨0x6fc42ff7#32, 0x427b50a6#32, 1116074039, 1082558738⟩, ⟨0x6ff7643a#32, 0x427c3a66#32, 1116104435, 1082565988⟩,
  ⟨0x716cdb19#32, 0x42821f92#32, 1116371287, 1082628580⟩, ⟨0x727c6985#32, 0x4284face#32, 1116561329, 1082672043⟩,
  ⟨0x7a75a185#32, 0x429acd52#32, 1118011395, 1082976981⟩, ⟨0x7dae0a0b#32, 0x42a3b486#32, 1118602199, 1083089537⟩,
  ⟨0x7e26610d#32, 0x42a4fc60#32, 1118687152, 1083105236⟩, ⟨0xb47ffffd#32, 0xb4800000#32, 0, 0⟩,
  ⟨0xb81ee445#32, 0xb81ee5d0#32, 0, 0⟩, ⟨0xb83f3df3#32, 0xb83f402e#32, 0, 0⟩, ⟨0xb8dcff95#32, 0xb8dd058c#32, 0, 0⟩,
  ⟨0xb9e51b24#32, 0xb9e534ca#32, 0, 0⟩]

theorem ties_ok : ties.all tieOk = true := by decide +kernel

theorem ties_entries : (ties.all fun t => entryOk (t.x, t.y)) = true := by decide +kernel

theorem ties_small : (ties.all fun t => Nat.blt t.y.toNat (2^31 + 0x3f800000)) = true := by decide +kernel

/-- The inputs that are computed one by one. -/
def exempt : List MathCore.W := hardWords ++ ties.map Tie.x

end AsIf.Lam
