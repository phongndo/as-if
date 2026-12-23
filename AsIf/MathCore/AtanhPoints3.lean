import AsIf.MathCore.AtanhRuns

/-! The function is right at the listed inputs, part 3. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false



/-! The inputs after the last piece. -/

theorem top0 : topOk good (64*0) 64 = true := by decide +kernel
theorem top1 : topOk good (64*1) 64 = true := by decide +kernel
theorem top2 : topOk good (64*2) 64 = true := by decide +kernel
theorem top3 : topOk good (64*3) 64 = true := by decide +kernel
theorem top4 : topOk good (64*4) 64 = true := by decide +kernel
theorem top5 : topOk good (64*5) 64 = true := by decide +kernel
theorem top6 : topOk good (64*6) 64 = true := by decide +kernel
theorem top7 : topOk good (64*7) 64 = true := by decide +kernel
theorem top8 : topOk good (64*8) 64 = true := by decide +kernel
theorem top9 : topOk good (64*9) 64 = true := by decide +kernel
theorem top10 : topOk good (64*10) 64 = true := by decide +kernel
theorem top11 : topOk good (64*11) 64 = true := by decide +kernel
theorem top12 : topOk good (64*12) 64 = true := by decide +kernel
theorem top13 : topOk good (64*13) 64 = true := by decide +kernel
theorem top14 : topOk good (64*14) 64 = true := by decide +kernel
theorem top15 : topOk good (64*15) 64 = true := by decide +kernel

end AsIf.Atanh
