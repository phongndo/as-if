import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep1
import AsIf.MathCore.NormPdfSweep2

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e6_0_points : points r20e6_0 0 r20e6_0.skip.length = true := by decide +kernel

theorem r20e6_1_points : points r20e6_1 0 r20e6_1.skip.length = true := by decide +kernel

theorem r20e6_2_points : points r20e6_2 0 r20e6_2.skip.length = true := by decide +kernel

end AsIf.NormPdf
