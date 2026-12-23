import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep20
import AsIf.MathCore.NormPdfSweep21

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r22e3_4_points : points r22e3_4 0 r22e3_4.skip.length = true := by decide +kernel

theorem r22e3_5_points : points r22e3_5 0 r22e3_5.skip.length = true := by decide +kernel

theorem r22e3_6_points : points r22e3_6 0 r22e3_6.skip.length = true := by decide +kernel

end AsIf.NormPdf
