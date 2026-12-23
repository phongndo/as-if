import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep6
import AsIf.MathCore.NormPdfSweep7

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_3_points : points r20e7_3 0 r20e7_3.skip.length = true := by decide +kernel

theorem r20e7_4_points : points r20e7_4 0 r20e7_4.skip.length = true := by decide +kernel

theorem r20e7_5_points : points r20e7_5 0 r20e7_5.skip.length = true := by decide +kernel

end AsIf.NormPdf
