import AsIf.MathCore.Log1pDivRuns

/-! The runs of `log1p_div_xf` cover all inputs from `2^-25` on, and the entries of its table are right. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option Elab.async false

/-- The rows belong to the exponent fields `E, E+1, ...`, below `z`, and each covers all significands. -/
def rowsOk (neg : Bool) (z : Nat) : Nat → List (List Run) → Bool
  | E, [] => Nat.beq E z
  | E, l::ls => l.all (fun d => d.fits && Nat.beq d.E E && (d.neg == neg)) && chain (2^24) (l.map (·.r)) (2^23) && rowsOk neg z (E+1) ls

theorem rows_spec {neg : Bool} {z E F m : Nat} {ls : List (List Run)} (h : rowsOk neg z E ls = true) (e1 : E ≤ F) (e2 : F < z)
    (m1 : 2^23 ≤ m) (m2 : m < 2^24) :
    ∃ l ∈ ls, ∃ d ∈ l, d.fits = true ∧ d.E = F ∧ d.neg = neg ∧ d.r.lo ≤ m ∧ (m : Int) < d.r.hi := by
  induction ls generalizing E with
  | nil => have := Nat.eq_of_beq_eq_true h; omega
  | cons l ls ih =>
    rw [rowsOk, Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases c : E = F
    · obtain ⟨r, hr, a, b⟩ := chain_spec (m := (m : Int)) h.1.2 (by omega) (by omega)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
      have p := List.all_eq_true.mp h.1.1 d hd
      rw [Bool.and_eq_true, Bool.and_eq_true] at p
      exact ⟨l, List.mem_cons_self, d, hd, p.1.1, (Nat.eq_of_beq_eq_true p.1.2).trans c, eq_of_beq p.2, a, b⟩
    · obtain ⟨l', hl, r⟩ := ih h.2 (by omega)
      exact ⟨l', List.mem_cons_of_mem _ hl, r⟩

theorem above_rows : rowsOk false 255 102 above = true := by decide +kernel
theorem below_rows : rowsOk true 127 102 below = true := by decide +kernel

/-- The entries of the table are right. -/
theorem entries_ok : (hardWords.all fun x => rightAt x (as_if_log1p_div_xf_cr x).toNat) = true := by decide +kernel

end AsIf.Log1pDiv
