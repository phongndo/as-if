import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep12
import AsIf.MathCore.NormPdfSweep13

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e5_1_points : points r21e5_1 0 r21e5_1.skip.length = true := by decide +kernel

theorem r21e5_2_points : points r21e5_2 0 r21e5_2.skip.length = true := by decide +kernel

theorem r21e5_3_points : points r21e5_3 0 r21e5_3.skip.length = true := by decide +kernel

end AsIf.NormPdf
