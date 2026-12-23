import AsIf.MathCore.AtanhSweep1
import AsIf.MathCore.AtanhSweep2
import AsIf.MathCore.AtanhSweep3
import AsIf.MathCore.AtanhSweep4
import AsIf.MathCore.AtanhSweep5
import AsIf.MathCore.AtanhSweep6
import AsIf.MathCore.AtanhSweep7
import AsIf.MathCore.AtanhPoints1
import AsIf.MathCore.AtanhPoints2
import AsIf.MathCore.AtanhPoints3

/-! All pieces together. -/

namespace AsIf.Atanh
open Asinh (goodAt)

theorem clear_ok : pieces.all (·.clear) = true := by
  unfold pieces
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨run0_clear, run1_clear, run2_clear, run3_clear, run4_clear, run5_clear, run6_clear, run7_clear,
    run8_clear, run9_clear, run10_clear, run11_clear, run12_clear, run13_clear, run14_clear, run15_clear,
    run16_clear, run17_clear⟩

theorem hits_ok : pieces.all (·.hits good) = true := by
  unfold pieces
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨run0_hits, run1_hits, run2_hits, run3_hits, run4_hits, run5_hits, run6_hits, run7_hits, run8_hits,
    run9_hits, run10_hits, run11_hits, run12_hits, run13_hits, run14_hits, run15_hits, run16_hits,
    run17_hits⟩

/-- The inputs after the last piece. -/
theorem top_ok {j : Nat} (h : j < 1024) : goodAt good (((2^24-1-j)*2^125 : Nat) : Int) = true := by
  have go {i : Nat} (t : topOk good (64*i) 64 = true) (a : 64*i ≤ j) (b : j < 64*i+64) :
      goodAt good (((2^24-1-j)*2^125 : Nat) : Int) = true := by
    have t := List.all_eq_true.mp t (j-64*i) (List.mem_range.mpr (by omega))
    rwa [show 64*i+(j-64*i) = j by omega] at t
  have k : j/64 < 16 := by omega
  match e : j/64, k with
  | 0, _ => exact go top0 (by omega) (by omega)
  | 1, _ => exact go top1 (by omega) (by omega)
  | 2, _ => exact go top2 (by omega) (by omega)
  | 3, _ => exact go top3 (by omega) (by omega)
  | 4, _ => exact go top4 (by omega) (by omega)
  | 5, _ => exact go top5 (by omega) (by omega)
  | 6, _ => exact go top6 (by omega) (by omega)
  | 7, _ => exact go top7 (by omega) (by omega)
  | 8, _ => exact go top8 (by omega) (by omega)
  | 9, _ => exact go top9 (by omega) (by omega)
  | 10, _ => exact go top10 (by omega) (by omega)
  | 11, _ => exact go top11 (by omega) (by omega)
  | 12, _ => exact go top12 (by omega) (by omega)
  | 13, _ => exact go top13 (by omega) (by omega)
  | 14, _ => exact go top14 (by omega) (by omega)
  | 15, _ => exact go top15 (by omega) (by omega)
  | n+16, k => omega

/-- **What the kernel proves about each piece.** -/
theorem pieces_ok : ∀ p ∈ pieces, p.inside = true ∧ p.tolerant = true ∧ p.clear = true ∧ p.hits good = true :=
  fun p mem => ⟨List.all_eq_true.mp inside_ok p mem, List.all_eq_true.mp tolerant_ok p mem,
    List.all_eq_true.mp clear_ok p mem, List.all_eq_true.mp hits_ok p mem⟩

end AsIf.Atanh
