import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep18
import AsIf.MathCore.NormPdfSweep19

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e3_1_points : points r22e3_1 0 r22e3_1.skip.length = true := by decide +kernel

theorem r22e3_2_points : points r22e3_2 0 r22e3_2.skip.length = true := by decide +kernel

theorem r22e3_3_points : points r22e3_3 0 r22e3_3.skip.length = true := by decide +kernel

end AsIf.NormPdf
