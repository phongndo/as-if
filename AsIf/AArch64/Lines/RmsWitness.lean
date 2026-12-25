import AsIf.AArch64.Lines.RmsRows
import AsIf.AArch64.Lines.Witness
import AsIf.Machine.Lines.MeanWitness

/-!
The theorem about `as_if_rms_ordered_rows` in the AArch64 image is about something: for each length
there is a state in which all its hypotheses hold, with one row and with two.
-/

namespace AsIf.AArch64.Lines.Witness

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.Lines.Witness

theorem rms_rows (same : Bool) (n eps : W64) : Met RmsRows.self fun args _ =>
    args.drop 2 = [n, eps] ∧ (args.getD 0 0#64 = args.getD 1 0#64 ↔ same = true) := by
  obtain ⟨h, x, y, p, e, up⟩ := rows_met same n
  exact met (args := [x, y, n, eps]) (h := h) (by decide) rfl p ⟨rfl, e⟩ up

end AsIf.AArch64.Lines.Witness
