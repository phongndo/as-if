import AsIf.MathCore.NormPdfMain

/-! The runs of `norm_pdf_f` cover every input of the arithmetic, each with a bound `2^e` on `x^2/2`. -/

namespace AsIf.NormPdf
open AsIf.ExpNegSq (Run)

/-- The bound `x^2/2 ≤ 2^e*(1-2^-24)` of the run holds up to its end. -/
def fits (r : Run) : Bool := Nat.ble r.e 7 && Nat.ble ((r.hi-1)*(r.hi-1)*16777216) (2^(r.e+2*r.g+1)*16777215)

/-- How far the runs of binade `g` reach from `a` on, without a gap. -/
def reach (g : Nat) : Nat → List Run → Nat
  | a, [] => a
  | a, r::l => reach g (cond (Nat.beq r.g g && Nat.ble r.lo a && fits r) (max a r.hi) a) l

theorem reach_sound {g : Nat} : ∀ {l : List Run} {a m : Nat}, a ≤ m → m < reach g a l →
    ∃ r ∈ l, r.g = g ∧ r.lo ≤ m ∧ m < r.hi ∧ fits r = true := by
  intro l
  induction l with
  | nil => intro a m h1 h2; simp only [reach] at h2; omega
  | cons r l ih =>
    intro a m h1 h2
    simp only [reach] at h2
    cases hc : (Nat.beq r.g g && Nat.ble r.lo a && fits r) with
    | false =>
      rw [hc, Bool.cond_false] at h2
      obtain ⟨s, ms, p⟩ := ih h1 h2
      exact ⟨s, List.mem_cons_of_mem _ ms, p⟩
    | true =>
      rw [hc, Bool.cond_true] at h2
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
      by_cases lt : m < r.hi
      · exact ⟨r, List.mem_cons_self, hc.1.1, by omega, lt, hc.2⟩
      · obtain ⟨s, ms, p⟩ := ih (a := max a r.hi) (by omega) h2
        exact ⟨s, List.mem_cons_of_mem _ ms, p⟩

def topOf (g : Nat) : Nat := if g = 20 then 0xE80000 else 2^24

/-- Each binade from `g = 20` to `37` is covered. -/
def coverOk (l : List Run) : Bool := (List.range 18).all fun i => Nat.ble (topOf (20+i)) (reach (20+i) (2^23) l)

theorem located_of {l : List Run} (ok : ∀ r ∈ l, swept r = true ∧ points r 0 r.skip.length = true)
    (cov : coverOk l = true) {g m : Nat} (g1 : 20 ≤ g) (g2 : g ≤ 37) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (top : g = 20 → m < 0xE80000) : Located g m := by
  have h := List.all_eq_true.mp cov (g-20) (List.mem_range.mpr (by omega))
  rw [show 20 + (g-20) = g by omega, Nat.ble_eq] at h
  have hm : m < reach g (2^23) l := by
    unfold topOf at h
    by_cases e : g = 20
    · rw [ite_eq_left e] at h; have := top e; omega
    · rw [ite_eq_right e] at h; omega
  obtain ⟨r, mem, rg, lo, hi, f⟩ := reach_sound m1 hm
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at f
  exact ⟨r, (ok r mem).1, (ok r mem).2, rg, lo, hi, f.1, by rw [← rg]; exact f.2⟩

end AsIf.NormPdf
