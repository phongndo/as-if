import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep8
import AsIf.MathCore.NormPdfSweep9

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e7_6_points : points r20e7_6 0 r20e7_6.skip.length = true := by decide +kernel

theorem r20e7_7_points : points r20e7_7 0 r20e7_7.skip.length = true := by decide +kernel

theorem r21e4_0_points : points r21e4_0 0 r21e4_0.skip.length = true := by decide +kernel

end AsIf.NormPdf
