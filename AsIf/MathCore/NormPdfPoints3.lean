import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep4

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e6_6_points : points r20e6_6 0 r20e6_6.skip.length = true := by decide +kernel

theorem r20e6_7_points : points r20e6_7 0 r20e6_7.skip.length = true := by decide +kernel

theorem r20e6_8_points : points r20e6_8 0 r20e6_8.skip.length = true := by decide +kernel

end AsIf.NormPdf
