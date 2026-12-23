import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep15
import AsIf.MathCore.NormPdfSweep16

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e2_0_points : points r22e2_0 0 r22e2_0.skip.length = true := by decide +kernel

theorem r22e2_1_points : points r22e2_1 0 r22e2_1.skip.length = true := by decide +kernel

theorem r22e2_2_points : points r22e2_2 0 r22e2_2.skip.length = true := by decide +kernel

end AsIf.NormPdf
