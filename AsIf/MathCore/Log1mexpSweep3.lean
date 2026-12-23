import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 3. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk280_clear : walk280.r.part (backAt job.inv walk280.r.g walk280.u walk280.r.n 8 8) 0 walk280.r.count = true := by decide +kernel
theorem walk281_clear : walk281.r.part (backAt job.inv walk281.r.g walk281.u walk281.r.n 5 5) 0 walk281.r.count = true := by decide +kernel
theorem walk282_clear : walk282.r.part (backAt job.inv walk282.r.g walk282.u walk282.r.n 6 6) 0 walk282.r.count = true := by decide +kernel
theorem walk283_clear : walk283.r.part (backAt job.inv walk283.r.g walk283.u walk283.r.n 7 7) 0 walk283.r.count = true := by decide +kernel
theorem walk284_clear : walk284.r.part (backAt job.inv walk284.r.g walk284.u walk284.r.n 8 8) 0 walk284.r.count = true := by decide +kernel
theorem walk285_clear : walk285.r.part (backAt job.inv walk285.r.g walk285.u walk285.r.n 7 7) 0 walk285.r.count = true := by decide +kernel
theorem walk286_clear : walk286.r.part (backAt job.inv walk286.r.g walk286.u walk286.r.n 5 5) 0 walk286.r.count = true := by decide +kernel
theorem walk287_clear : walk287.r.part (backAt job.inv walk287.r.g walk287.u walk287.r.n 5 5) 0 walk287.r.count = true := by decide +kernel
theorem walk288_clear : walk288.r.part (backAt job.inv walk288.r.g walk288.u walk288.r.n 8 8) 0 walk288.r.count = true := by decide +kernel
theorem walk289_clear : walk289.r.part (backAt job.inv walk289.r.g walk289.u walk289.r.n 5 5) 0 walk289.r.count = true := by decide +kernel
theorem walk290_clear : walk290.r.part (backAt job.inv walk290.r.g walk290.u walk290.r.n 5 5) 0 walk290.r.count = true := by decide +kernel
theorem walk291_clear : walk291.r.part (backAt job.inv walk291.r.g walk291.u walk291.r.n 7 7) 0 walk291.r.count = true := by decide +kernel
theorem walk292_clear : walk292.r.part (backAt job.inv walk292.r.g walk292.u walk292.r.n 8 8) 0 walk292.r.count = true := by decide +kernel
theorem walk293_clear : walk293.r.part (backAt job.inv walk293.r.g walk293.u walk293.r.n 8 8) 0 walk293.r.count = true := by decide +kernel
theorem walk294_clear : walk294.r.part (backAt job.inv walk294.r.g walk294.u walk294.r.n 7 7) 0 walk294.r.count = true := by decide +kernel
theorem walk295_clear : walk295.r.part (backAt job.inv walk295.r.g walk295.u walk295.r.n 8 8) 0 walk295.r.count = true := by decide +kernel
theorem walk296_clear : walk296.r.part (backAt job.inv walk296.r.g walk296.u walk296.r.n 7 7) 0 walk296.r.count = true := by decide +kernel
theorem walk297_clear : walk297.r.part (backAt job.inv walk297.r.g walk297.u walk297.r.n 6 6) 0 walk297.r.count = true := by decide +kernel
theorem walk298_clear : walk298.r.part (backAt job.inv walk298.r.g walk298.u walk298.r.n 5 5) 0 walk298.r.count = true := by decide +kernel
theorem walk299_clear : walk299.r.part (backAt job.inv walk299.r.g walk299.u walk299.r.n 5 5) 0 walk299.r.count = true := by decide +kernel
theorem walk300_clear : walk300.r.part (backAt job.inv walk300.r.g walk300.u walk300.r.n 8 8) 0 walk300.r.count = true := by decide +kernel
theorem walk301_clear : walk301.r.part (backAt job.inv walk301.r.g walk301.u walk301.r.n 7 7) 0 walk301.r.count = true := by decide +kernel
theorem walk302_clear : walk302.r.part (backAt job.inv walk302.r.g walk302.u walk302.r.n 6 6) 0 walk302.r.count = true := by decide +kernel
theorem walk303_clear : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 6 6) 0 walk303.r.count = true := by decide +kernel
theorem walk304_clear : walk304.r.part (backAt job.inv walk304.r.g walk304.u walk304.r.n 7 7) 0 walk304.r.count = true := by decide +kernel
theorem walk305_clear : walk305.r.part (backAt job.inv walk305.r.g walk305.u walk305.r.n 6 6) 0 walk305.r.count = true := by decide +kernel
theorem walk306_clear : walk306.r.part (backAt job.inv walk306.r.g walk306.u walk306.r.n 7 7) 0 walk306.r.count = true := by decide +kernel
theorem walk307_clear : walk307.r.part (backAt job.inv walk307.r.g walk307.u walk307.r.n 6 6) 0 walk307.r.count = true := by decide +kernel
theorem walk308_clear : walk308.r.part (backAt job.inv walk308.r.g walk308.u walk308.r.n 7 7) 0 walk308.r.count = true := by decide +kernel
theorem walk309_clear : walk309.r.part (backAt job.inv walk309.r.g walk309.u walk309.r.n 5 5) 0 walk309.r.count = true := by decide +kernel
theorem walk310_clear : walk310.r.part (backAt job.inv walk310.r.g walk310.u walk310.r.n 6 6) 0 walk310.r.count = true := by decide +kernel
theorem walk311_clear : walk311.r.part (backAt job.inv walk311.r.g walk311.u walk311.r.n 7 7) 0 walk311.r.count = true := by decide +kernel
theorem walk312_clear : walk312.r.part (backAt job.inv walk312.r.g walk312.u walk312.r.n 6 6) 0 walk312.r.count = true := by decide +kernel
theorem walk313_clear : walk313.r.part (backAt job.inv walk313.r.g walk313.u walk313.r.n 7 7) 0 walk313.r.count = true := by decide +kernel
theorem walk314_clear : walk314.r.part (backAt job.inv walk314.r.g walk314.u walk314.r.n 6 6) 0 walk314.r.count = true := by decide +kernel
theorem walk315_clear : walk315.r.part (backAt job.inv walk315.r.g walk315.u walk315.r.n 7 7) 0 walk315.r.count = true := by decide +kernel
theorem walk316_clear : walk316.r.part (backAt job.inv walk316.r.g walk316.u walk316.r.n 6 6) 0 walk316.r.count = true := by decide +kernel
theorem walk317_clear : walk317.r.part (backAt job.inv walk317.r.g walk317.u walk317.r.n 7 7) 0 walk317.r.count = true := by decide +kernel
theorem walk318_clear : walk318.r.part (backAt job.inv walk318.r.g walk318.u walk318.r.n 6 6) 0 walk318.r.count = true := by decide +kernel
theorem walk319_clear : walk319.r.part (backAt job.inv walk319.r.g walk319.u walk319.r.n 7 7) 0 walk319.r.count = true := by decide +kernel
theorem walk320_clear : walk320.r.part (backAt job.inv walk320.r.g walk320.u walk320.r.n 7 7) 0 walk320.r.count = true := by decide +kernel
theorem walk321_clear : walk321.r.part (backAt job.inv walk321.r.g walk321.u walk321.r.n 6 6) 0 walk321.r.count = true := by decide +kernel
theorem walk322_clear : walk322.r.part (backAt job.inv walk322.r.g walk322.u walk322.r.n 7 7) 0 walk322.r.count = true := by decide +kernel
theorem walk323_clear : walk323.r.part (backAt job.inv walk323.r.g walk323.u walk323.r.n 6 6) 0 walk323.r.count = true := by decide +kernel
theorem walk324_clear : walk324.r.part (backAt job.inv walk324.r.g walk324.u walk324.r.n 7 7) 0 walk324.r.count = true := by decide +kernel
theorem walk325_clear : walk325.r.part (backAt job.inv walk325.r.g walk325.u walk325.r.n 6 6) 0 walk325.r.count = true := by decide +kernel
theorem walk326_clear : walk326.r.part (backAt job.inv walk326.r.g walk326.u walk326.r.n 5 5) 0 walk326.r.count = true := by decide +kernel
theorem walk327_clear : walk327.r.part (backAt job.inv walk327.r.g walk327.u walk327.r.n 6 6) 0 walk327.r.count = true := by decide +kernel
theorem walk328_clear : walk328.r.part (backAt job.inv walk328.r.g walk328.u walk328.r.n 6 6) 0 walk328.r.count = true := by decide +kernel
theorem walk329_clear : walk329.r.part (backAt job.inv walk329.r.g walk329.u walk329.r.n 5 5) 0 walk329.r.count = true := by decide +kernel
theorem walk330_clear : walk330.r.part (backAt job.inv walk330.r.g walk330.u walk330.r.n 5 5) 0 walk330.r.count = true := by decide +kernel
theorem walk331_clear : walk331.r.part (backAt job.inv walk331.r.g walk331.u walk331.r.n 5 5) 0 walk331.r.count = true := by decide +kernel
theorem walk332_clear : walk332.r.part (backAt job.inv walk332.r.g walk332.u walk332.r.n 6 6) 0 walk332.r.count = true := by decide +kernel
theorem walk333_clear : walk333.r.part (backAt job.inv walk333.r.g walk333.u walk333.r.n 6 6) 0 walk333.r.count = true := by decide +kernel
theorem walk334_clear : walk334.r.part (backAt job.inv walk334.r.g walk334.u walk334.r.n 7 7) 0 walk334.r.count = true := by decide +kernel
theorem walk335_clear : walk335.r.part (backAt job.inv walk335.r.g walk335.u walk335.r.n 8 8) 0 walk335.r.count = true := by decide +kernel

end AsIf.Log1mexp
