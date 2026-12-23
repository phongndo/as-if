import AsIf.MathCore.TanhOverMain
import AsIf.MathCore.SigmoidDerivFar

/-! The error of `as_if_tanh_over_xf_cr` between `1/4` and 20, apart from the core. -/

namespace AsIf.TanhOver
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp
open AsIf.SigmoidDeriv (under)

set_option exponentiation.threshold 500

/-- 1 minus a word, plus a word far below. -/
theorem one_minus {h l : W} (fh : finite h) (fl : finite l) {x : Rat} (e : rv h = -x) (h0 : 0 ≤ x) (h1 : x ≤ 7/10)
    (wl : Within (rv l) (x*(1001/1000)/2^24)) :
    let r := asif_df_add_f ⟨h, l⟩ 0x3f800000#32
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi - (1 - x)) (1/2^20) ∧
      Within (rv r.hi + rv r.lo - (1 - x + rv l)) (102/100*(1+x)/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  dsimp only [asif_df_add_f]
  have s := two_near (S := 1) fh one.1 (by rw [e]; constructor <;> grind) (by rw [one.2]; constructor <;> grind)
    (by rw [one.2, e]; constructor <;> grind)
  dsimp only at s
  rw [one.2, e] at s
  generalize asif_df_2sum h 0x3f800000#32 = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := add_near (B := u*1 + tiny + x*(1001/1000)/2^24) s2 fl (s4.add wl) (by rw [hu]; grind)
  generalize fadd s.lo l = c at *
  have wc : Within (rv c) (1/2^21) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : 1/4 ≤ rv s.hi := by rw [hu] at *; unfold Within at *; grind
  have q := fast_exact (S := 11/10) s1 c1 (order_words wc (.inl ws) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_fast2sum s.hi c = q at *
  obtain ⟨q1, q2, q3⟩ := q
  refine ⟨q1, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [q2]
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The numerator** `1 - v*P` for `P = 2^k`. -/
theorem less_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 0)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat} (hP : P*2^(-k.toInt).toNat = 1)
    (room : rv v.hi*P ≤ 7/10) :
    Exp.Pair (less v k).hi (less v k).lo ∧ 29/100 ≤ rv (less v k).hi ∧ rv (less v k).hi ≤ 101/100 ∧
      Within (rv (less v k).hi + rv (less v k).lo - (1 - (rv v.hi + rv v.lo)*P))
        ((102/100 + 204/100*(rv v.hi*P))/2^48) := by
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
  unfold less Sech.shifted
  dsimp only
  generalize fmul v.hi (Sech.power k) = a at *
  generalize fmul v.lo (Sech.power k) = b at *
  generalize rv v.lo*P = y at *
  generalize rv v.hi*P = x at *
  have m1 : finite (fneg a) ∧ rv (fneg a) = -rv a := ⟨finite_neg g1, rv_neg a⟩
  have m2 : finite (fneg b) ∧ rv (fneg b) = -rv b := ⟨finite_neg g2, rv_neg b⟩
  have R := one_minus (x := x) m1.1 m2.1 (by rw [m1.2, e1]) H0 room
    (by rw [m2.2]; unfold Within at *; constructor <;> grind)
  dsimp only at R
  rw [m2.2] at R
  generalize asif_df_add_f ⟨fneg a, fneg b⟩ 0x3f800000#32 = r at *
  obtain ⟨r1, r2, r3⟩ := R
  refine ⟨r1, ?_, ?_, ?_⟩
  · unfold Within at r2; grind
  · unfold Within at r2; grind
  · unfold Within at *; constructor <;> grind

/-- **A pair times a word.** `X` is the product of the high words. -/
theorem times_near {h l a : W} (p : Exp.Pair h l) (fa : finite a) (h1 : 1/2 ≤ rv h) (h2 : rv h ≤ 4)
    (a1 : 1/2^4 ≤ rv a) (a2 : rv a ≤ 2^10) :
    let r := asif_df_mul_f ⟨h, l⟩ a
    Exp.Pair r.hi r.lo ∧ 99/100*(rv h*rv a) ≤ rv r.hi ∧ rv r.hi ≤ 101/100*(rv h*rv a) ∧
      Within (rv r.hi + rv r.lo - (rv h + rv l)*rv a) (202/100*(rv h*rv a)/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have wl : Within (rv l) (rv h/2^24) := by
    have := thin_word p.ratio 1 (B := rv h) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have x0 : 1/2^5 ≤ rv h*rv a := by
    have := Rat.mul_nonneg (show 0 ≤ rv h - 1/2 by grind) (show 0 ≤ rv a by grind); grind
  have x1 : rv h*rv a ≤ 2^12 := by
    have := Rat.mul_nonneg (show 0 ≤ 4 - rv h by grind) (show 0 ≤ rv a by grind); grind
  have wy : Within (rv l*rv a) (rv h*rv a/2^24) := by
    have c1 := Rat.mul_le_mul_of_nonneg_right wl.1 (show 0 ≤ rv a by grind)
    have c2 := Rat.mul_le_mul_of_nonneg_right wl.2 (show 0 ≤ rv a by grind)
    constructor <;> grind
  rw [Rat.add_mul]
  obtain ⟨g1, n1⟩ := mul_near (B := rv h*rv a) p.hi fa (by constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := Coshm1.prod_rv p.hi fa g1
  dsimp only [asif_df_mul_f]
  rw [show (asif_df_2prod h a).hi = fmul h a from rfl]
  generalize (asif_df_2prod h a).lo = e at *
  generalize fmul h a = q at *
  obtain ⟨g3, n3⟩ := fma_near (c := e) (B := 2001/1000*(rv h*rv a)/2^24) p.lo fa g2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  generalize fmaf l a e = c at *
  generalize rv h*rv a = X at *
  generalize rv l*rv a = Y at *
  have wc : Within (rv c) (1/2^10*X) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wq : 1/2*X ≤ rv q := by rw [hu] at *; unfold Within at *; grind
  have R := fast_exact (S := 102/100*X) g1 g3 (order_words wc (.inl wq) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at R
  generalize asif_df_fast2sum q c = r at *
  obtain ⟨r1, r2, r3⟩ := R
  refine ⟨r1, ?_, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; grind
  · rw [hu] at *; unfold Within at *; grind
  · rw [r2]
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The quotient**, with its denominator `E`. -/
theorem ratio_near {v : DF} {k a : W} (n : Exp.Pair (less v k).hi (less v k).lo) (n1 : 29/100 ≤ rv (less v k).hi)
    (n2 : rv (less v k).hi ≤ 101/100) (d : Exp.Pair (under v k).hi (under v k).lo) (d1 : 99/100 ≤ rv (under v k).hi)
    (d2 : rv (under v k).hi ≤ 21/10) (fa : finite a) (a1 : 1/2^3 ≤ rv a) (a2 : rv a ≤ 2^5) :
    Exp.Pair (ratio v k a).hi (ratio v k a).lo ∧ ∃ E : Rat,
      Within (E - (rv (under v k).hi + rv (under v k).lo)*rv a) (202/100*(rv (under v k).hi*rv a)/2^48) ∧
      Within ((rv (ratio v k a).hi + rv (ratio v k a).lo)*E - (rv (less v k).hi + rv (less v k).lo))
        (rv (less v k).hi/2^44) := by
  have s := times_near d fa (by grind) (by grind) (by grind) (by grind)
  unfold ratio
  have x0 : 1/2^4 ≤ rv (under v k).hi*rv a := by
    have := Rat.mul_nonneg (show 0 ≤ rv (under v k).hi - 1/2 by grind) (show 0 ≤ rv a by grind); grind
  have x1 : rv (under v k).hi*rv a ≤ 2^7 := by
    have := Rat.mul_nonneg (show 0 ≤ 4 - rv (under v k).hi by grind) (show 0 ≤ rv a by grind); grind
  generalize under v k = D at *
  obtain ⟨h, l⟩ := D
  dsimp only at s d d1 d2 x0 x1 ⊢
  generalize asif_df_mul_f ⟨h, l⟩ a = E at *
  obtain ⟨q, e1, e2, near⟩ := s
  generalize less v k = N at *
  have hy : Within (rv E.hi) (2^20) := by constructor <;> grind
  have away : 1/2^40 ≤ rv E.hi ∨ rv E.hi ≤ -(1/2^40) := .inl (by grind)
  have r := div_near n.hi n.lo q.hi q.lo n.ratio q.ratio (.inl rfl) (by grind) (by grind) hy away
  have t := Quot.div_pair n.hi n.lo q.hi q.lo n.ratio q.ratio (.inl rfl) (by grind) (by grind) hy away
  dsimp only at r
  exact ⟨t, _, near, r.2.2⟩

end AsIf.TanhOver
