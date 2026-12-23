import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep29
import AsIf.MathCore.NormPdfSweep30

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r29e0_1_points : points r29e0_1 0 r29e0_1.skip.length = true := by decide +kernel

theorem r30e0_0_points : points r30e0_0 0 r30e0_0.skip.length = true := by decide +kernel

theorem r30e0_1_points : points r30e0_1 0 r30e0_1.skip.length = true := by decide +kernel

end AsIf.NormPdf
