import AsIf.MathCore.NormPdfMain
import AsIf.MathCore.NormPdfSweep35
import AsIf.MathCore.NormPdfSweep36

/-! Skipped inputs of `norm_pdf_f`, run one by one. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)
set_option maxRecDepth 100000
set_option Elab.async false

theorem r36e0_0bbc_points : points r36e0_0bbc 0 r36e0_0bbc.skip.length = true := by decide +kernel

theorem r36e0_0bc_points : points r36e0_0bc 0 r36e0_0bc.skip.length = true := by decide +kernel

theorem r36e0_0c_points : points r36e0_0c 0 r36e0_0c.skip.length = true := by decide +kernel

end AsIf.NormPdf
