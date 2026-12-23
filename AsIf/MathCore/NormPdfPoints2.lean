import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep2
import AsIf.MathCore.NormPdfSweep3

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r20e6_3_points : points r20e6_3 0 r20e6_3.skip.length = true := by decide +kernel

theorem r20e6_4_points : points r20e6_4 0 r20e6_4.skip.length = true := by decide +kernel

theorem r20e6_5_points : points r20e6_5 0 r20e6_5.skip.length = true := by decide +kernel

end AsIf.NormPdf
