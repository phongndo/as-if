import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep22
import AsIf.MathCore.NormPdfSweep23

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r23e1_1_points : points r23e1_1 0 r23e1_1.skip.length = true := by decide +kernel

theorem r23e1_2_points : points r23e1_2 0 r23e1_2.skip.length = true := by decide +kernel

theorem r24e0_0_points : points r24e0_0 0 r24e0_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
