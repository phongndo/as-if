import AsIf.MathCore.LogndtrRuns

/-! The spans of `logndtrf` cover the inputs, and the entries of its table are right. -/

namespace AsIf.Logndtr
open MathCore EFT.Lane Sweep Sigmoid1
open AsIf.Logerfc (coverAll)

set_option maxRecDepth 100000
set_option Elab.async false

theorem covers_pos : coverAll jobs false 0x33000000 0x4164cccd = true := by decide +kernel
theorem covers_neg : coverAll jobs true 0x33000000 0x4b000000 = true := by decide +kernel

theorem jobs_sound : (jobs.all fun u => u.r.sound) = true := by decide +kernel

/-- The kind, `j` and the grid for a magnitude. -/
def kindOf (neg : Bool) (c : Nat) : Nat × Nat × Nat :=
  cond neg (cond (Nat.blt c 0x41600000) (1, 0, 150 - c/2^23) (3, c/2^23 - 127, 23)) (2, 0, 150 - c/2^23)

/-- `y` is the magnitude of the value at `a`. -/
noncomputable def entryOk (neg : Bool) (a y : W) : Bool :=
  let k := kindOf neg a.toNat
  Nat.ble 0x33000000 a.toNat && Nat.blt a.toNat 0x4b000000 && Nat.ble 1 k.2.2 && Nat.ble k.2.2 60 &&
    pointIs (makeOf k.1 k.2.1 1 14) k.2.2 ((2^23 + a.toNat%2^23 : Nat) : Int) y.toNat

theorem entries_ok : (ASIF_HARD_LOGNDTR.all fun l =>
    entryOk (decide (2^31 ≤ (at1 l 0#32).toNat)) (at1 l 0#32 &&& 0x7fffffff#32) (at1 l 1#32 ^^^ 0x80000000#32)) = true := by decide +kernel

end AsIf.Logndtr
