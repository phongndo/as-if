import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep11
import AsIf.MathCore.NormPdfSweep12

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e4_4_points : points r21e4_4 0 r21e4_4.skip.length = true := by decide +kernel

theorem r21e4_5_points : points r21e4_5 0 r21e4_5.skip.length = true := by decide +kernel

theorem r21e5_0_points : points r21e5_0 0 r21e5_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
