import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 3. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run53_clear_0 : run53.r.part run53.make 0 13 = true := by decide +kernel
theorem run53_clear_1 : run53.r.part run53.make 13 13 = true := by decide +kernel
theorem run53_clear_2 : run53.r.part run53.make 26 13 = true := by decide +kernel
theorem run53_clear_3 : run53.r.part run53.make 39 13 = true := by decide +kernel
theorem run53_clear_4 : run53.r.part run53.make 52 12 = true := by decide +kernel
theorem run53_clear_01 : run53.r.part run53.make 0 26 = true :=
  Span.join run53_clear_0 run53_clear_1 rfl rfl
theorem run53_clear_02 : run53.r.part run53.make 0 39 = true :=
  Span.join run53_clear_01 run53_clear_2 rfl rfl
theorem run53_clear_03 : run53.r.part run53.make 0 52 = true :=
  Span.join run53_clear_02 run53_clear_3 rfl rfl
theorem run53_clear : run53.r.part run53.make 0 run53.r.count = true :=
  Span.join run53_clear_03 run53_clear_4 rfl rfl
theorem run54_clear_0 : run54.r.part run54.make 0 11 = true := by decide +kernel
theorem run54_clear_1 : run54.r.part run54.make 11 11 = true := by decide +kernel
theorem run54_clear_2 : run54.r.part run54.make 22 10 = true := by decide +kernel
theorem run54_clear_01 : run54.r.part run54.make 0 22 = true :=
  Span.join run54_clear_0 run54_clear_1 rfl rfl
theorem run54_clear : run54.r.part run54.make 0 run54.r.count = true :=
  Span.join run54_clear_01 run54_clear_2 rfl rfl
theorem run55_clear_0 : run55.r.part run55.make 0 16 = true := by decide +kernel
theorem run55_clear_1 : run55.r.part run55.make 16 16 = true := by decide +kernel
theorem run55_clear : run55.r.part run55.make 0 run55.r.count = true :=
  Span.join run55_clear_0 run55_clear_1 rfl rfl
theorem run56_clear : run56.r.part run56.make 0 run56.r.count = true := by decide +kernel
theorem run57_clear : run57.r.part run57.make 0 run57.r.count = true := by decide +kernel
theorem run58_clear : run58.r.part run58.make 0 run58.r.count = true := by decide +kernel
theorem run59_clear : run59.r.part run59.make 0 run59.r.count = true := by decide +kernel
theorem run60_clear : run60.r.part run60.make 0 run60.r.count = true := by decide +kernel
theorem run61_clear : run61.r.part run61.make 0 run61.r.count = true := by decide +kernel
theorem run62_clear : run62.r.part run62.make 0 run62.r.count = true := by decide +kernel
theorem run63_clear : run63.r.part run63.make 0 run63.r.count = true := by decide +kernel
theorem run64_clear : run64.r.part run64.make 0 run64.r.count = true := by decide +kernel
theorem run65_clear : run65.r.part run65.make 0 run65.r.count = true := by decide +kernel
theorem run66_clear : run66.r.part run66.make 0 run66.r.count = true := by decide +kernel
theorem run67_clear : run67.r.part run67.make 0 run67.r.count = true := by decide +kernel
theorem run68_clear : run68.r.part run68.make 0 run68.r.count = true := by decide +kernel
theorem run69_clear : run69.r.part run69.make 0 run69.r.count = true := by decide +kernel
theorem run70_clear : run70.r.part run70.make 0 run70.r.count = true := by decide +kernel
theorem run71_clear : run71.r.part run71.make 0 run71.r.count = true := by decide +kernel
theorem run72_clear : run72.r.part run72.make 0 run72.r.count = true := by decide +kernel
theorem run73_clear : run73.r.part run73.make 0 run73.r.count = true := by decide +kernel
theorem run74_clear : run74.r.part run74.make 0 run74.r.count = true := by decide +kernel
theorem run75_clear : run75.r.part run75.make 0 run75.r.count = true := by decide +kernel
theorem run76_clear : run76.r.part run76.make 0 run76.r.count = true := by decide +kernel
theorem run77_clear : run77.r.part run77.make 0 run77.r.count = true := by decide +kernel
theorem run78_clear : run78.r.part run78.make 0 run78.r.count = true := by decide +kernel
theorem run79_clear : run79.r.part run79.make 0 run79.r.count = true := by decide +kernel
theorem run80_clear : run80.r.part run80.make 0 run80.r.count = true := by decide +kernel
theorem run81_clear_0 : run81.r.part run81.make 0 16 = true := by decide +kernel
theorem run81_clear_1 : run81.r.part run81.make 16 16 = true := by decide +kernel
theorem run81_clear_2 : run81.r.part run81.make 32 16 = true := by decide +kernel
theorem run81_clear_3 : run81.r.part run81.make 48 16 = true := by decide +kernel
theorem run81_clear_4 : run81.r.part run81.make 64 16 = true := by decide +kernel
theorem run81_clear_5 : run81.r.part run81.make 80 16 = true := by decide +kernel
theorem run81_clear_6 : run81.r.part run81.make 96 16 = true := by decide +kernel
theorem run81_clear_7 : run81.r.part run81.make 112 16 = true := by decide +kernel
theorem run81_clear_01 : run81.r.part run81.make 0 32 = true :=
  Span.join run81_clear_0 run81_clear_1 rfl rfl
theorem run81_clear_02 : run81.r.part run81.make 0 48 = true :=
  Span.join run81_clear_01 run81_clear_2 rfl rfl
theorem run81_clear_03 : run81.r.part run81.make 0 64 = true :=
  Span.join run81_clear_02 run81_clear_3 rfl rfl
theorem run81_clear_04 : run81.r.part run81.make 0 80 = true :=
  Span.join run81_clear_03 run81_clear_4 rfl rfl
theorem run81_clear_05 : run81.r.part run81.make 0 96 = true :=
  Span.join run81_clear_04 run81_clear_5 rfl rfl
theorem run81_clear_06 : run81.r.part run81.make 0 112 = true :=
  Span.join run81_clear_05 run81_clear_6 rfl rfl
theorem run81_clear : run81.r.part run81.make 0 run81.r.count = true :=
  Span.join run81_clear_06 run81_clear_7 rfl rfl
theorem run82_clear_0 : run82.r.part run82.make 0 16 = true := by decide +kernel
theorem run82_clear_1 : run82.r.part run82.make 16 16 = true := by decide +kernel
theorem run82_clear_2 : run82.r.part run82.make 32 16 = true := by decide +kernel
theorem run82_clear_3 : run82.r.part run82.make 48 16 = true := by decide +kernel
theorem run82_clear_01 : run82.r.part run82.make 0 32 = true :=
  Span.join run82_clear_0 run82_clear_1 rfl rfl
theorem run82_clear_02 : run82.r.part run82.make 0 48 = true :=
  Span.join run82_clear_01 run82_clear_2 rfl rfl
theorem run82_clear : run82.r.part run82.make 0 run82.r.count = true :=
  Span.join run82_clear_02 run82_clear_3 rfl rfl
theorem run83_clear_0 : run83.r.part run83.make 0 11 = true := by decide +kernel
theorem run83_clear_1 : run83.r.part run83.make 11 11 = true := by decide +kernel
theorem run83_clear_2 : run83.r.part run83.make 22 10 = true := by decide +kernel
theorem run83_clear_01 : run83.r.part run83.make 0 22 = true :=
  Span.join run83_clear_0 run83_clear_1 rfl rfl
theorem run83_clear : run83.r.part run83.make 0 run83.r.count = true :=
  Span.join run83_clear_01 run83_clear_2 rfl rfl
theorem run84_clear_0 : run84.r.part run84.make 0 14 = true := by decide +kernel
theorem run84_clear_1 : run84.r.part run84.make 14 14 = true := by decide +kernel
theorem run84_clear_2 : run84.r.part run84.make 28 14 = true := by decide +kernel
theorem run84_clear_3 : run84.r.part run84.make 42 14 = true := by decide +kernel
theorem run84_clear_4 : run84.r.part run84.make 56 14 = true := by decide +kernel
theorem run84_clear_5 : run84.r.part run84.make 70 14 = true := by decide +kernel
theorem run84_clear_6 : run84.r.part run84.make 84 12 = true := by decide +kernel
theorem run84_clear_01 : run84.r.part run84.make 0 28 = true :=
  Span.join run84_clear_0 run84_clear_1 rfl rfl
theorem run84_clear_02 : run84.r.part run84.make 0 42 = true :=
  Span.join run84_clear_01 run84_clear_2 rfl rfl
theorem run84_clear_03 : run84.r.part run84.make 0 56 = true :=
  Span.join run84_clear_02 run84_clear_3 rfl rfl
theorem run84_clear_04 : run84.r.part run84.make 0 70 = true :=
  Span.join run84_clear_03 run84_clear_4 rfl rfl
theorem run84_clear_05 : run84.r.part run84.make 0 84 = true :=
  Span.join run84_clear_04 run84_clear_5 rfl rfl
theorem run84_clear : run84.r.part run84.make 0 run84.r.count = true :=
  Span.join run84_clear_05 run84_clear_6 rfl rfl
theorem run85_clear_0 : run85.r.part run85.make 0 4 = true := by decide +kernel
theorem run85_clear_1 : run85.r.part run85.make 4 4 = true := by decide +kernel
theorem run85_clear : run85.r.part run85.make 0 run85.r.count = true :=
  Span.join run85_clear_0 run85_clear_1 rfl rfl

end AsIf.Log1pDiv
