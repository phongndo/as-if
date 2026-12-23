import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep35

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r35e0_1_points : points r35e0_1 0 r35e0_1.skip.length = true := by decide +kernel

theorem r36e0_0a_points : points r36e0_0a 0 r36e0_0a.skip.length = true := by decide +kernel

theorem r36e0_0ba_points : points r36e0_0ba 0 r36e0_0ba.skip.length = true := by decide +kernel

end AsIf.NormPdf
