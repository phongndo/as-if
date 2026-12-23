import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep17
import AsIf.MathCore.NormPdfSweep18

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e2_3_points : points r22e2_3 0 r22e2_3.skip.length = true := by decide +kernel

theorem r22e2_4_points : points r22e2_4 0 r22e2_4.skip.length = true := by decide +kernel

theorem r22e3_0_points : points r22e3_0 0 r22e3_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
