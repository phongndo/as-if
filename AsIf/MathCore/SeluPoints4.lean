import AsIf.MathCore.SeluRuns

/-! The inputs that the sweeps of `seluf` skip, part 4: each is computed on its own. -/

namespace AsIf.Selu

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span3_points_0 : points span3.g span3.lo span3.hi span3.skip 0 37 = true := by decide +kernel
theorem span3_points_1 : points span3.g span3.lo span3.hi span3.skip 37 38 = true := by decide +kernel
theorem span3_points_2 : points span3.g span3.lo span3.hi span3.skip 75 37 = true := by decide +kernel
theorem span3_points_3 : points span3.g span3.lo span3.hi span3.skip 112 38 = true := by decide +kernel
theorem span3_points_01 : points span3.g span3.lo span3.hi span3.skip 0 75 = true :=
  Power.pointRange_join span3_points_0 span3_points_1 rfl rfl
theorem span3_points_02 : points span3.g span3.lo span3.hi span3.skip 0 112 = true :=
  Power.pointRange_join span3_points_01 span3_points_2 rfl rfl
theorem span3_points : points span3.g span3.lo span3.hi span3.skip 0 span3.skip.length = true :=
  Power.pointRange_join span3_points_02 span3_points_3 rfl rfl
theorem span4_points : points span4.g span4.lo span4.hi span4.skip 0 span4.skip.length = true := by decide +kernel
theorem span5_points_0 : points span5.g span5.lo span5.hi span5.skip 0 33 = true := by decide +kernel
theorem span5_points_1 : points span5.g span5.lo span5.hi span5.skip 33 33 = true := by decide +kernel
theorem span5_points : points span5.g span5.lo span5.hi span5.skip 0 span5.skip.length = true :=
  Power.pointRange_join span5_points_0 span5_points_1 rfl rfl
theorem span6_points_0 : points span6.g span6.lo span6.hi span6.skip 0 25 = true := by decide +kernel
theorem span6_points_1 : points span6.g span6.lo span6.hi span6.skip 25 26 = true := by decide +kernel
theorem span6_points : points span6.g span6.lo span6.hi span6.skip 0 span6.skip.length = true :=
  Power.pointRange_join span6_points_0 span6_points_1 rfl rfl
theorem span7_points : points span7.g span7.lo span7.hi span7.skip 0 span7.skip.length = true := by decide +kernel
theorem span8_points : points span8.g span8.lo span8.hi span8.skip 0 span8.skip.length = true := by decide +kernel
theorem span9_points : points span9.g span9.lo span9.hi span9.skip 0 span9.skip.length = true := by decide +kernel
theorem span10_points : points span10.g span10.lo span10.hi span10.skip 0 span10.skip.length = true := by decide +kernel

end AsIf.Selu
