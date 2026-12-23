import AsIf.MathCore.SeluRuns

/-! The inputs that the sweeps of `seluf` skip, part 3: each is computed on its own. -/

namespace AsIf.Selu

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span1_points_0 : points span1.g span1.lo span1.hi span1.skip 0 39 = true := by decide +kernel
theorem span1_points_1 : points span1.g span1.lo span1.hi span1.skip 39 40 = true := by decide +kernel
theorem span1_points_2 : points span1.g span1.lo span1.hi span1.skip 79 40 = true := by decide +kernel
theorem span1_points_3 : points span1.g span1.lo span1.hi span1.skip 119 40 = true := by decide +kernel
theorem span1_points_4 : points span1.g span1.lo span1.hi span1.skip 159 39 = true := by decide +kernel
theorem span1_points_5 : points span1.g span1.lo span1.hi span1.skip 198 40 = true := by decide +kernel
theorem span1_points_6 : points span1.g span1.lo span1.hi span1.skip 238 40 = true := by decide +kernel
theorem span1_points_7 : points span1.g span1.lo span1.hi span1.skip 278 40 = true := by decide +kernel
theorem span1_points_01 : points span1.g span1.lo span1.hi span1.skip 0 79 = true :=
  Power.pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points_02 : points span1.g span1.lo span1.hi span1.skip 0 119 = true :=
  Power.pointRange_join span1_points_01 span1_points_2 rfl rfl
theorem span1_points_03 : points span1.g span1.lo span1.hi span1.skip 0 159 = true :=
  Power.pointRange_join span1_points_02 span1_points_3 rfl rfl
theorem span1_points_04 : points span1.g span1.lo span1.hi span1.skip 0 198 = true :=
  Power.pointRange_join span1_points_03 span1_points_4 rfl rfl
theorem span1_points_05 : points span1.g span1.lo span1.hi span1.skip 0 238 = true :=
  Power.pointRange_join span1_points_04 span1_points_5 rfl rfl
theorem span1_points_06 : points span1.g span1.lo span1.hi span1.skip 0 278 = true :=
  Power.pointRange_join span1_points_05 span1_points_6 rfl rfl
theorem span1_points : points span1.g span1.lo span1.hi span1.skip 0 span1.skip.length = true :=
  Power.pointRange_join span1_points_06 span1_points_7 rfl rfl
theorem span2_points_0 : points span2.g span2.lo span2.hi span2.skip 0 37 = true := by decide +kernel
theorem span2_points_1 : points span2.g span2.lo span2.hi span2.skip 37 38 = true := by decide +kernel
theorem span2_points : points span2.g span2.lo span2.hi span2.skip 0 span2.skip.length = true :=
  Power.pointRange_join span2_points_0 span2_points_1 rfl rfl

end AsIf.Selu
