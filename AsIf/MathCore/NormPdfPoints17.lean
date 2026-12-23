import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep24
import AsIf.MathCore.NormPdfSweep25

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r24e0_1_points : points r24e0_1 0 r24e0_1.skip.length = true := by decide +kernel

theorem r24e0_2_points : points r24e0_2 0 r24e0_2.skip.length = true := by decide +kernel

theorem r25e0_0_points : points r25e0_0 0 r25e0_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
