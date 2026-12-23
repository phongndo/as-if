import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep21
import AsIf.MathCore.NormPdfSweep22

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r23e0_0_points : points r23e0_0 0 r23e0_0.skip.length = true := by decide +kernel

theorem r23e0_1_points : points r23e0_1 0 r23e0_1.skip.length = true := by decide +kernel

theorem r23e1_0_points : points r23e1_0 0 r23e1_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
