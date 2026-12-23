import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep9
import AsIf.MathCore.NormPdfSweep10

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e4_1_points : points r21e4_1 0 r21e4_1.skip.length = true := by decide +kernel

theorem r21e4_2_points : points r21e4_2 0 r21e4_2.skip.length = true := by decide +kernel

theorem r21e4_3_points : points r21e4_3 0 r21e4_3.skip.length = true := by decide +kernel

end AsIf.NormPdf
