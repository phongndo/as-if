import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep5
import AsIf.MathCore.NormPdfSweep6

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_0_points : points r20e7_0 0 r20e7_0.skip.length = true := by decide +kernel

theorem r20e7_1_points : points r20e7_1 0 r20e7_1.skip.length = true := by decide +kernel

theorem r20e7_2_points : points r20e7_2 0 r20e7_2.skip.length = true := by decide +kernel

end AsIf.NormPdf
