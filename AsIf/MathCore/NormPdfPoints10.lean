import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep14
import AsIf.MathCore.NormPdfSweep15

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r21e5_4_points : points r21e5_4 0 r21e5_4.skip.length = true := by decide +kernel

theorem r21e5_5_points : points r21e5_5 0 r21e5_5.skip.length = true := by decide +kernel

theorem r21e5_6_points : points r21e5_6 0 r21e5_6.skip.length = true := by decide +kernel

end AsIf.NormPdf
