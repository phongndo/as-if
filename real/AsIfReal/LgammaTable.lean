import AsIfReal.LgammaPoint
import AsIf.MathCore.LgammaTable

/-! The entries of the table are right. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {x : AsIf.MathCore.W}

theorem part_mem {l : List AsIf.MathCore.W} (h : l ∈ ASIF_HARD_LGAMMA) : ∃ i < 35, l ∈ (ASIF_HARD_LGAMMA.drop (3*i)).take 3 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  have n : ASIF_HARD_LGAMMA.length = 105 := by decide +kernel
  refine ⟨j/3, by omega, List.mem_iff_getElem.mpr ⟨j%3, ?_, ?_⟩⟩
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]; congr 1; omega

theorem hard_right (h : x ∈ hardWords) : Rounds (lgam (real x)) (as_if_lgammaf_cr x) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  rw [lookup_hit l hl]
  obtain ⟨i, hi, m⟩ := part_mem hl
  have t := table_right i hi
  unfold entries AsIf.Digamma.withLog at t
  rw [AsIf.Digamma.ratioF_eq, List.all_eq_true] at t
  have t := t l m
  simp only [forceWord_eq, forceInt_eq] at t
  cases c : decide (val (at1 l 0#32) < 0) <;> rw [c] at t
  · exact posTest_sound two_log (by decide) t rfl
  · exact negTest_sound two_log (by decide) t rfl

end AsIfReal.Lgamma
