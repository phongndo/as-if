import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep36
import AsIf.MathCore.NormPdfSweep37

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r36e0_1_points : points r36e0_1 0 r36e0_1.skip.length = true := by decide +kernel

theorem r37e0_0_points : points r37e0_0 0 r37e0_0.skip.length = true := by decide +kernel

theorem r37e0_1_points : points r37e0_1 0 r37e0_1.skip.length = true := by decide +kernel

end AsIf.NormPdf
