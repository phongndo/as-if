import AsIf.MathCore.SigmoidDerivMain
import AsIf.MathCore.Coshm1Far
import AsIf.MathCore.SinhOverPair

/-! The error of `as_if_sigmoid_derivf_cr` below 36, apart from the core. -/

namespace AsIf.SigmoidDeriv
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

/-- 1 plus two words, the second one far below the first. -/
theorem one_plus {h l : W} (fh : finite h) (fl : finite l) {H : Rat} (h0 : 0 ≤ rv h) (hH : rv h ≤ H) (H1 : H ≤ 102/100)
    (wl : Within (rv l) (H*(1001/1000)/2^24)) :
    let r := asif_df_add_f ⟨h, l⟩ 0x3f800000#32
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi - (1 + rv h)) (1/2^20) ∧
      Within (rv r.hi + rv r.lo - (1 + rv h + rv l)) (102/100*(2*H+1)/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  dsimp only [asif_df_add_f]
  have s := two_near (S := 1 + H) fh one.1 (by constructor <;> grind) (by rw [one.2]; constructor <;> grind)
    (by rw [one.2]; constructor <;> grind)
  dsimp only at s
  rw [one.2] at s
  generalize asif_df_2sum h 0x3f800000#32 = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := add_near (B := u*(1 + H) + tiny + H*(1001/1000)/2^24) s2 fl (s4.add wl) (by rw [hu]; grind)
  generalize fadd s.lo l = c at *
  have wc : Within (rv c) (1/2^21) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : 9/10 ≤ rv s.hi := by rw [hu] at *; unfold Within at *; grind
  have q := fast_exact (S := 211/100) s1 c1 (order_words wc (.inl ws) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_fast2sum s.hi c = q at *
  obtain ⟨q1, q2, q3⟩ := q
  refine ⟨q1, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [q2]
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The denominator** `1 + v*P` for `P = 2^k`. -/
theorem under_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 0)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat} (hP : P*2^(-k.toInt).toNat = 1)
    (room : rv v.hi*P ≤ 102/100) :
    Exp.Pair (under v k).hi (under v k).lo ∧ 99/100 ≤ rv (under v k).hi ∧ rv (under v k).hi ≤ 21/10 ∧
      Within (rv (under v k).hi + rv (under v k).lo - (1 + (rv v.hi + rv v.lo)*P))
        ((102/100 + 306/100*(rv v.hi*P))/2^48) := by
  obtain ⟨fs, vs⟩ := Coshm1.power_wide k1 k2
  obtain ⟨g1, g2, e1, P0, -, n2⟩ := Coshm1.shift_wide p.hi p.lo fs vs (by omega) p.ratio (by grind) (by grind) hP
  have wl : Within (rv v.lo*P) (rv v.hi*P/2^24) := by
    have wl : Within (rv v.lo) (rv v.hi/2^24) := by
      have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; constructor <;> grind)
      rwa [Rat.one_mul] at this
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (Rat.le_of_lt P0)
    constructor <;> grind
  have H0 : 0 ≤ rv v.hi*P := Rat.mul_nonneg (by grind) (Rat.le_of_lt P0)
  have whole : (rv v.hi + rv v.lo)*P = rv v.hi*P + rv v.lo*P := by grind
  rw [whole]
  unfold under Sech.shifted
  generalize fmul v.hi (Sech.power k) = a at *
  generalize fmul v.lo (Sech.power k) = b at *
  generalize rv v.lo*P = y at *
  generalize rv v.hi*P = x at *
  have r := one_plus (H := x) g1 g2 (by rw [e1]; exact H0) (by rw [e1]; exact Rat.le_refl) room
    (by unfold Within at *; constructor <;> grind)
  dsimp only at r
  rw [e1] at r
  generalize asif_df_add_f ⟨a, b⟩ 0x3f800000#32 = r at *
  obtain ⟨r1, r2, r3⟩ := r
  refine ⟨r1, ?_, ?_, ?_⟩
  · unfold Within at r2; grind
  · unfold Within at r2; grind
  · unfold Within at *; constructor <;> grind

/-- **The quotient**, with its denominator `E`, which is nearly the square of `under v k`. -/
theorem ratio_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100)
    (d : Exp.Pair (under v k).hi (under v k).lo) (d1 : 99/100 ≤ rv (under v k).hi) (d2 : rv (under v k).hi ≤ 21/10) :
    Exp.Pair (ratio v k).hi (ratio v k).lo ∧ ∃ E : Rat,
      Within (E - (rv (under v k).hi + rv (under v k).lo)*(rv (under v k).hi + rv (under v k).lo))
        (603/100*(rv (under v k).hi*rv (under v k).hi)/2^48) ∧
      Within ((rv (ratio v k).hi + rv (ratio v k).lo)*E - (rv v.hi + rv v.lo)) (rv v.hi/2^44) := by
  have s := Coshm1.square_near d (by grind) (by grind)
  unfold ratio
  have wl : Within (rv (under v k).lo) (rv (under v k).hi/2^24) := by
    have := thin_word d.ratio 1 (B := rv (under v k).hi) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  generalize under v k = D at *
  obtain ⟨h, l⟩ := D
  dsimp only at s d d1 d2 wl ⊢
  generalize asif_df_mul ⟨h, l⟩ ⟨h, l⟩ = E at *
  obtain ⟨q, near⟩ := s
  have x0 : 98/100 ≤ rv h*rv h := by
    have := Rat.mul_nonneg (show 0 ≤ rv h - 99/100 by grind) (show 0 ≤ rv h + 99/100 by grind); grind
  have x1 : rv h*rv h ≤ 441/100 := by
    have := Rat.mul_nonneg (show 0 ≤ 21/10 - rv h by grind) (show 0 ≤ 21/10 + rv h by grind); grind
  have wh : Within (rv h) (21/10) := by constructor <;> grind
  have hl := wh.mul (wl.mono (show rv h/2^24 ≤ 21/10/2^24 by grind))
  have ll := (wl.mono (show rv h/2^24 ≤ 21/10/2^24 by grind)).mul (wl.mono (show rv h/2^24 ≤ 21/10/2^24 by grind))
  have split : (rv h + rv l)*(rv h + rv l) = rv h*rv h + 2*(rv h*rv l) + rv l*rv l := by grind
  -- The high word of the square is between 1/2 and 5.
  have wEl : Within (rv E.lo) (1/2^10*(1 + rv E.hi)) ∨ rv E.hi < 0 := by
    by_cases s : 0 ≤ rv E.hi
    · left
      have := thin_word q.ratio 1 (B := rv E.hi) (by rw [Rat.one_mul]; constructor <;> grind)
      rw [Rat.one_mul] at this
      unfold Within at *; constructor <;> grind
    · right; grind
  have wEn : rv E.hi < 0 → Within (rv E.lo) (-rv E.hi/2^24) := by
    intro s
    have := thin_word q.ratio 1 (B := -rv E.hi) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have e1 : 1/2 ≤ rv E.hi := by
    rw [split] at near
    rcases wEl with w | n
    · unfold Within at *; grind
    · have := wEn n; unfold Within at *; grind
  have e2 : rv E.hi ≤ 5 := by
    rw [split] at near
    rcases wEl with w | n
    · unfold Within at *; grind
    · grind
  have hy : Within (rv E.hi) (2^20) := by constructor <;> grind
  have away : 1/2^40 ≤ rv E.hi ∨ rv E.hi ≤ -(1/2^40) := .inl (by grind)
  have r := div_near p.hi p.lo q.hi q.lo p.ratio q.ratio (.inl rfl) (by grind) (by grind) hy away
  have t := Quot.div_pair p.hi p.lo q.hi q.lo p.ratio q.ratio (.inl rfl) (by grind) (by grind) hy away
  dsimp only at r
  exact ⟨t, _, near, r.2.2⟩

end AsIf.SigmoidDeriv
