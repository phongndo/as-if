import AsIf.MathCore.CloglogRuns

/-! The sweeps of the function, part 3. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk265_clear : walk265.r.part (backAt job.inv walk265.r.g walk265.u walk265.r.n 8 8) 0 walk265.r.count = true := by decide +kernel
theorem walk266_clear : walk266.r.part (backAt job.inv walk266.r.g walk266.u walk266.r.n 7 7) 0 walk266.r.count = true := by decide +kernel
theorem walk267_clear : walk267.r.part (backAt job.inv walk267.r.g walk267.u walk267.r.n 6 6) 0 walk267.r.count = true := by decide +kernel
theorem walk268_clear : walk268.r.part (backAt job.inv walk268.r.g walk268.u walk268.r.n 8 8) 0 walk268.r.count = true := by decide +kernel
theorem walk269_clear : walk269.r.part (backAt job.inv walk269.r.g walk269.u walk269.r.n 8 8) 0 walk269.r.count = true := by decide +kernel
theorem walk270_clear : walk270.r.part (backAt job.inv walk270.r.g walk270.u walk270.r.n 4 4) 0 walk270.r.count = true := by decide +kernel
theorem walk271_clear : walk271.r.part (backAt job.inv walk271.r.g walk271.u walk271.r.n 4 4) 0 walk271.r.count = true := by decide +kernel
theorem walk272_clear : walk272.r.part (backAt job.inv walk272.r.g walk272.u walk272.r.n 5 5) 0 walk272.r.count = true := by decide +kernel
theorem walk273_clear : walk273.r.part (backAt job.inv walk273.r.g walk273.u walk273.r.n 5 5) 0 walk273.r.count = true := by decide +kernel
theorem walk274_clear : walk274.r.part (backAt job.inv walk274.r.g walk274.u walk274.r.n 8 8) 0 walk274.r.count = true := by decide +kernel
theorem walk275_clear : walk275.r.part (backAt job.inv walk275.r.g walk275.u walk275.r.n 8 8) 0 walk275.r.count = true := by decide +kernel
theorem walk276_clear : walk276.r.part (backAt job.inv walk276.r.g walk276.u walk276.r.n 6 6) 0 walk276.r.count = true := by decide +kernel
theorem walk277_clear : walk277.r.part (backAt job.inv walk277.r.g walk277.u walk277.r.n 6 6) 0 walk277.r.count = true := by decide +kernel
theorem walk278_clear : walk278.r.part (backAt job.inv walk278.r.g walk278.u walk278.r.n 8 8) 0 walk278.r.count = true := by decide +kernel
theorem walk279_clear : walk279.r.part (backAt job.inv walk279.r.g walk279.u walk279.r.n 7 7) 0 walk279.r.count = true := by decide +kernel
theorem walk280_clear : walk280.r.part (backAt job.inv walk280.r.g walk280.u walk280.r.n 7 7) 0 walk280.r.count = true := by decide +kernel
theorem walk281_clear : walk281.r.part (backAt job.inv walk281.r.g walk281.u walk281.r.n 7 7) 0 walk281.r.count = true := by decide +kernel
theorem walk282_clear : walk282.r.part (backAt job.inv walk282.r.g walk282.u walk282.r.n 6 6) 0 walk282.r.count = true := by decide +kernel
theorem walk283_clear : walk283.r.part (backAt job.inv walk283.r.g walk283.u walk283.r.n 7 7) 0 walk283.r.count = true := by decide +kernel
theorem walk284_clear : walk284.r.part (backAt job.inv walk284.r.g walk284.u walk284.r.n 6 6) 0 walk284.r.count = true := by decide +kernel
theorem walk285_clear : walk285.r.part (backAt job.inv walk285.r.g walk285.u walk285.r.n 7 7) 0 walk285.r.count = true := by decide +kernel
theorem walk286_clear : walk286.r.part (backAt job.inv walk286.r.g walk286.u walk286.r.n 7 7) 0 walk286.r.count = true := by decide +kernel
theorem walk287_clear : walk287.r.part (backAt job.inv walk287.r.g walk287.u walk287.r.n 6 6) 0 walk287.r.count = true := by decide +kernel
theorem walk288_clear : walk288.r.part (backAt job.inv walk288.r.g walk288.u walk288.r.n 7 7) 0 walk288.r.count = true := by decide +kernel
theorem walk289_clear : walk289.r.part (backAt job.inv walk289.r.g walk289.u walk289.r.n 7 7) 0 walk289.r.count = true := by decide +kernel
theorem walk290_clear : walk290.r.part (backAt job.inv walk290.r.g walk290.u walk290.r.n 6 6) 0 walk290.r.count = true := by decide +kernel
theorem walk291_clear : walk291.r.part (backAt job.inv walk291.r.g walk291.u walk291.r.n 7 7) 0 walk291.r.count = true := by decide +kernel
theorem walk292_clear : walk292.r.part (backAt job.inv walk292.r.g walk292.u walk292.r.n 6 6) 0 walk292.r.count = true := by decide +kernel
theorem walk293_clear : walk293.r.part (backAt job.inv walk293.r.g walk293.u walk293.r.n 5 5) 0 walk293.r.count = true := by decide +kernel
theorem walk294_clear : walk294.r.part (backAt job.inv walk294.r.g walk294.u walk294.r.n 5 5) 0 walk294.r.count = true := by decide +kernel
theorem walk295_clear : walk295.r.part (backAt job.inv walk295.r.g walk295.u walk295.r.n 7 7) 0 walk295.r.count = true := by decide +kernel
theorem walk296_clear : walk296.r.part (backAt job.inv walk296.r.g walk296.u walk296.r.n 7 7) 0 walk296.r.count = true := by decide +kernel
theorem walk297_clear : walk297.r.part (backAt job.inv walk297.r.g walk297.u walk297.r.n 6 6) 0 walk297.r.count = true := by decide +kernel
theorem walk298_clear : walk298.r.part (backAt job.inv walk298.r.g walk298.u walk298.r.n 6 6) 0 walk298.r.count = true := by decide +kernel
theorem walk299_clear : walk299.r.part (backAt job.inv walk299.r.g walk299.u walk299.r.n 7 7) 0 walk299.r.count = true := by decide +kernel
theorem walk300_clear : walk300.r.part (backAt job.inv walk300.r.g walk300.u walk300.r.n 6 6) 0 walk300.r.count = true := by decide +kernel
theorem walk301_clear : walk301.r.part (backAt job.inv walk301.r.g walk301.u walk301.r.n 6 6) 0 walk301.r.count = true := by decide +kernel
theorem walk302_clear : walk302.r.part (backAt job.inv walk302.r.g walk302.u walk302.r.n 6 6) 0 walk302.r.count = true := by decide +kernel
theorem walk303_clear : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 6 6) 0 walk303.r.count = true := by decide +kernel
theorem walk304_clear : walk304.r.part (backAt job.inv walk304.r.g walk304.u walk304.r.n 6 6) 0 walk304.r.count = true := by decide +kernel
theorem walk305_clear : walk305.r.part (backAt job.inv walk305.r.g walk305.u walk305.r.n 6 6) 0 walk305.r.count = true := by decide +kernel
theorem walk306_clear : walk306.r.part (backAt job.inv walk306.r.g walk306.u walk306.r.n 6 6) 0 walk306.r.count = true := by decide +kernel
theorem walk307_clear_0 : walk307.r.part (backAt job.inv walk307.r.g walk307.u walk307.r.n 5 5) 0 18 = true := by decide +kernel
theorem walk307_clear_1 : walk307.r.part (backAt job.inv walk307.r.g walk307.u walk307.r.n 5 5) 18 17 = true := by decide +kernel
theorem walk307_clear : walk307.r.part (backAt job.inv walk307.r.g walk307.u walk307.r.n 5 5) 0 walk307.r.count = true :=
  Span.join walk307_clear_0 walk307_clear_1 rfl rfl
theorem walk308_clear : walk308.r.part (backAt job.inv walk308.r.g walk308.u walk308.r.n 5 5) 0 walk308.r.count = true := by decide +kernel
theorem walk309_clear : walk309.r.part (backAt job.inv walk309.r.g walk309.u walk309.r.n 5 5) 0 walk309.r.count = true := by decide +kernel
theorem walk310_clear : walk310.r.part (backAt job.inv walk310.r.g walk310.u walk310.r.n 5 5) 0 walk310.r.count = true := by decide +kernel
theorem walk311_clear : walk311.r.part (backAt job.inv walk311.r.g walk311.u walk311.r.n 5 5) 0 walk311.r.count = true := by decide +kernel
theorem walk312_clear : walk312.r.part (backAt job.inv walk312.r.g walk312.u walk312.r.n 6 6) 0 walk312.r.count = true := by decide +kernel
theorem walk313_clear : walk313.r.part (backAt job.inv walk313.r.g walk313.u walk313.r.n 5 5) 0 walk313.r.count = true := by decide +kernel
theorem walk314_clear : walk314.r.part (backAt job.inv walk314.r.g walk314.u walk314.r.n 5 5) 0 walk314.r.count = true := by decide +kernel

end AsIf.Cloglog
