import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep35

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r36e0_0bba_points : points r36e0_0bba 0 r36e0_0bba.skip.length = true := by decide +kernel

theorem r36e0_0bbb_p0 : points r36e0_0bbb 0 60 = true := by decide +kernel

theorem r36e0_0bbb_p1 : points r36e0_0bbb 60 54 = true := by decide +kernel

end AsIf.NormPdf
