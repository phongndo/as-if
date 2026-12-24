import AsIf.MathCore.TanpiDiv

/-!
# The remainders of a quotient of pairs

`asif_df_div a b` adds three quotients `q1`, `q2` and `q3`. The second and the third one divide a
remainder, which is much smaller than `a`. Interval arithmetic does not see this, because the
remainder is a difference of two numbers of the size of `a`. `rest` bounds the remainder, and
`quotients` the last two quotients. The low word of `b` is at most `2^-16` of the high word; the low
word of `a` has its own bound `L`.
-/

namespace AsIf.Machine.Math32.PairDiv

open AsIf.MathCore EFT EFT.Lane Real32 Model Tanpi

theorem scaled {β b q B : Rat} (β0 : 0 ≤ β) (le : β ≤ b) (h : Within (b*q) B) : Within (β*q) B := by
  rcases Rat.le_total (a := 0) (b := q) with s | s
  · have := Rat.mul_le_mul_of_nonneg_right le s
    have := Rat.mul_nonneg β0 s
    unfold Within at *; constructor <;> grind
  · have a := Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ -q by grind)
    have b := Rat.mul_nonneg β0 (show 0 ≤ -q by grind)
    unfold Within at *; constructor <;> grind

theorem unscale {β x B : Rat} (β0 : 0 < β) (h : Within (β*x) (β*B)) : Within x B := by
  constructor <;> apply Rat.le_of_mul_le_mul_left _ β0
  · have := h.1; grind
  · exact h.2

/-- One quotient and the remainder after it. -/
theorem rest {a b : DF} {X L Y β : Rat} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (hx : Within (rv a.hi) X) (hl : Within (rv a.lo) L)
    (hy : Within (rv b.hi) Y) (low : 1/2^40 ≤ β) (le : β ≤ rv b.hi) (hb : Within (rv b.lo) (β/2^16))
    (x0 : 1/2^70 ≤ X) (x1 : X ≤ 2^40) (l0 : 0 ≤ L) (l1 : L ≤ 2^40) (y1 : Y ≤ 2^40) :
    let q := fdiv a.hi b.hi
    let p := asif_df_mul_f b q
    let r := asif_df_add a ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ Within (β*rv q) (X + X/2^20) ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv r.hi) (X/2^15 + 2*L) ∧ Within (rv r.lo) (X/2^32 + L/2^20) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  dsimp only
  obtain ⟨fq, near⟩ := quot_near f1 f3 hx hy x1 (.inl (Rat.le_trans low le))
  generalize fdiv a.hi b.hi = q at *
  have near : Within (rv b.hi*rv q - rv a.hi) (X/2^23) := near.mono (by grind)
  have size : Within (rv b.hi*rv q) (X + X/2^20) := by unfold Within at *; constructor <;> grind
  have size1 : Within (β*rv q) (X + X/2^20) := scaled (by grind) le size
  have thin : Within (rv b.lo*rv q) ((X + X/2^20)/2^16) := by
    have β0 : 0 < β := by grind
    have h := hb.mul size1
    refine unscale β0 ?_
    rw [show β*(rv b.lo*rv q) = rv b.lo*(β*rv q) by grind]
    exact h.mono (by grind)
  have m := mulf_near (h := b.hi) (l := b.lo) (X := 2^9*X) f3 f4 fq (size.mono (by grind))
    (thin.mono (by grind)) (by grind) (by grind)
  dsimp only at m
  obtain ⟨g1, g2, m1, m2, m3⟩ := m
  change finite (asif_df_mul_f b q).hi at g1
  change finite (asif_df_mul_f b q).lo at g2
  change Within (rv (asif_df_mul_f b q).hi - _) _ at m1
  change Within (rv (asif_df_mul_f b q).lo) _ at m2
  change Within (rv (asif_df_mul_f b q).hi + rv (asif_df_mul_f b q).lo - _) _ at m3
  generalize asif_df_mul_f b q = p at *
  have n1 : rv (EFT.Lane.neg p.hi) = -rv p.hi := rv_neg _
  have n2 : rv (EFT.Lane.neg p.lo) = -rv p.lo := rv_neg _
  generalize rv b.hi*rv q = S at *
  generalize rv b.lo*rv q = T at *
  have s := sum_near (Z := X/2^10) (T := L + X/2^14) f1 f2 (finite_neg g1) (finite_neg g2)
    (by unfold Within at *; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
    (by rw [n1]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [n2]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [n1]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [n2]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by grind) (by grind) (by grind) (by grind)
  dsimp only at s
  obtain ⟨s1, s2, s3, s4⟩ := s
  rw [n1, n2] at s4
  change Within (rv (asif_df_add a ⟨fneg p.hi, fneg p.lo⟩).lo) _ at s3
  change Within (rv (asif_df_add a ⟨fneg p.hi, fneg p.lo⟩).hi +
    rv (asif_df_add a ⟨fneg p.hi, fneg p.lo⟩).lo - _) _ at s4
  refine ⟨fq, size1, s1, s2, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind

/-- The quotient is the sum of three words, and the last two are small. -/
theorem quotients {a b : DF} {X L Y β : Rat} (f1 : finite a.hi) (f2 : finite a.lo)
    (f3 : finite b.hi) (f4 : finite b.lo) (hx : Within (rv a.hi) X) (hl : Within (rv a.lo) L)
    (hy : Within (rv b.hi) Y) (low : 1/2^40 ≤ β) (le : β ≤ rv b.hi) (hb : Within (rv b.lo) (β/2^16))
    (x0 : 1/2^70 ≤ X) (x1 : X ≤ 2^30) (l0 : 0 ≤ L) (l1 : L ≤ 2^30) (y1 : Y ≤ 2^40) :
    ∃ q2 q3 : W, asif_df_div a b = asif_df_add_f (asif_df_fast2sum (fdiv a.hi b.hi) q2) q3 ∧
      finite q2 ∧ finite q3 ∧ Within (β*rv q2) (X/2^14 + 3*L + 1/2^69) ∧
      Within (β*rv q3) (X/2^14 + 3*L + 1/2^69) := by
  obtain ⟨-, -, g1, g2, h1, h2⟩ := rest f1 f2 f3 f4 hx hl hy low le hb x0 (by grind) l0
    (by grind) y1
  unfold asif_df_div
  dsimp only
  generalize asif_df_add a _ = r at *
  obtain ⟨k1, s1, g3, g4, h3, h4⟩ := rest (X := X/2^15 + 2*L + 1/2^70) (L := X/2^32 + L/2^20)
    g1 g2 f3 f4 (h1.mono (by grind)) h2 hy low le hb (by grind) (by grind) (by grind) (by grind) y1
  generalize asif_df_add r _ = s at *
  obtain ⟨k2, s2, -⟩ := rest (X := (X/2^15 + 2*L + 1/2^70)/2^15 + 2*(X/2^32 + L/2^20) + 1/2^70)
    (L := (X/2^15 + 2*L + 1/2^70)/2^32 + (X/2^32 + L/2^20)/2^20) g3 g4 f3 f4
    (h3.mono (by grind)) h4 hy low le hb (by grind) (by grind) (by grind) (by grind) y1
  exact ⟨_, _, rfl, k1, k2, s1.mono (by grind), s2.mono (by grind)⟩

end AsIf.Machine.Math32.PairDiv
