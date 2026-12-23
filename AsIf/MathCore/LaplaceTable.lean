import AsIf.MathCore.LaplaceSweep1
import AsIf.MathCore.LaplaceSweep2
import AsIf.MathCore.LaplaceSweep3
import AsIf.MathCore.LaplaceSweep4
import AsIf.MathCore.LaplacePoints1
import AsIf.MathCore.LaplacePoints2

/-! All ranges of `laplace_cdff`, and the range of an input. -/

namespace AsIf.Laplace
open MathCore EFT.Lane Hyp

set_option maxRecDepth 100000

theorem all_patches : ∀ r ∈ patches, r.swept = true ∧ r.points 2 mirrored highP 0 r.skip.length = true :=
  List.forall_mem_cons.mpr ⟨⟨patch0_clear, patch0_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch1_clear, patch1_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch2_clear, patch2_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch3_clear, patch3_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch4_clear, patch4_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch5_clear, patch5_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch6_clear, patch6_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch7_clear, patch7_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch8_clear, patch8_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch9_clear, patch9_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch10_clear, patch10_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch11_clear, patch11_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch12_clear, patch12_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch13_clear, patch13_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch14_clear, patch14_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch15_clear, patch15_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch16_clear, patch16_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch17_clear, patch17_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch18_clear, patch18_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch19_clear, patch19_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch20_clear, patch20_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch21_clear, patch21_points⟩,
  List.forall_mem_cons.mpr ⟨⟨patch22_clear, patch22_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem all_spans : ∀ r ∈ spans, r.part 0 r.count = true ∧ r.points 2 mirrored highP 0 r.skip.length = true :=
  List.forall_mem_cons.mpr ⟨⟨span0_clear, span0_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span1_clear, span1_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span2_clear, span2_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span3_clear, span3_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span4_clear, span4_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span5_clear, span5_points⟩,
  List.forall_mem_cons.mpr ⟨⟨span6_clear, span6_points⟩,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

theorem patches_fit : ((List.range 23).all fun i => patches.any fun r => Nat.beq r.g (26+i) && r.sound &&
    decide (r.mix = highMix) && decide (r.K = 0) && Nat.beq r.d 0 && Nat.beq r.rel 118 &&
    decide (r.lo ≤ -2^24+1) && decide (-2^23+1 ≤ r.hi)) = true := by decide +kernel

theorem spans_fit : ((List.range 7).all fun i => spans.any fun r => Nat.beq r.g (19+i) && r.sound &&
    decide (r.mix = highMix) && decide (r.K = 0) && Nat.beq r.r1 (94+21*2^(24-(19+i))) && Nat.beq r.r2 9 &&
    decide (r.lo ≤ cond (Nat.beq i 0) (-10485759) (-2^24+1)) && decide (-2^23+1 ≤ r.hi)) = true := by decide +kernel

/-- The patch of `-1/4 < s/2^g ≤ -2^-25`. -/
theorem find_patch {g : Nat} {s : Int} (g1 : 26 ≤ g) (g2 : g ≤ 48) (s1 : -2^24 < s) (s2 : s ≤ -2^23) :
    ∃ r ∈ patches, r.g = g ∧ r.sound = true ∧ r.mix = highMix ∧ r.K = 0 ∧ r.d = 0 ∧ r.rel = 118 ∧
      r.lo ≤ s ∧ s < r.hi := by
  have h := List.all_eq_true.mp patches_fit (g-26) (List.mem_range.mpr (by omega))
  obtain ⟨r, m, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, i⟩, j⟩ := h
  exact ⟨r, m, by omega, b, c, d, e, f, by omega, by omega⟩

/-- The span of `-20 < s/2^g ≤ -1/4`. -/
theorem find_span {g : Nat} {s : Int} (g1 : 19 ≤ g) (g2 : g ≤ 25) (s1 : -2^24 < s) (s2 : s ≤ -2^23)
    (low : g = 19 → -10485760 < s) :
    ∃ r ∈ spans, r.g = g ∧ r.sound = true ∧ r.mix = highMix ∧ r.K = 0 ∧ r.r1 = 94+21*2^(24-g) ∧ r.r2 = 9 ∧
      r.lo ≤ s ∧ s < r.hi := by
  have h := List.all_eq_true.mp spans_fit (g-19) (List.mem_range.mpr (by omega))
  obtain ⟨r, m, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, i⟩, j⟩ := h
  rw [show 19 + (g-19) = g by omega] at a e
  refine ⟨r, m, a, b, c, d, e, f, ?_, by omega⟩
  cases z : Nat.beq (g-19) 0 with
  | true => rw [z, cond_t] at i; have := low (by have := Nat.eq_of_beq_eq_true z; omega); omega
  | false => rw [z, cond_f] at i; omega

theorem tail_fit : tail.sound = true ∧ tail.g = 17 ∧ tail.step = 2^63 ∧ tail.rel = 2764 ∧ tail.lo = -13893631 ∧
    tail.hi = -11355000 := by decide +kernel

/-- The hard inputs of `expf` that are not hard here, and `-2^-25`, which the runs of `expf` leave out. -/
theorem exp_hard : (0xb3000000#32 :: Exp.hardWords).all (fun x =>
    Nat.blt x.toNat (2^31) || hardWords.contains x || direct x) = true := by decide +kernel

theorem exp_direct {x : W} (h : x = 0xb3000000#32 ∨ x ∈ Exp.hardWords) (s : 2^31 ≤ x.toNat) (soft : x ∉ hardWords) :
    direct x = true := by
  have h := List.all_eq_true.mp exp_hard x (List.mem_cons.mpr h)
  rw [Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  rcases h with (h | h) | h
  · omega
  · exact absurd (List.contains_iff_mem.mp h) soft
  · exact h

end AsIf.Laplace
