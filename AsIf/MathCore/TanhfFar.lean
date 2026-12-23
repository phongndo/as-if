import AsIf.MathCore.TanhfMain
import AsIf.MathCore.TanhfDiv
import AsIf.MathCore.Coshm1Far

/-! The error of `as_if_tanhf_cr` from `1/8` on, apart from the core. -/

namespace AsIf.Tanhf
open MathCore Real32 Model EFT EFT.Lane Grid Hyp
open AsIf.Tanpi (add_near two_near thin_word)

set_option exponentiation.threshold 500

/-- `2^k` for the exponents that occur here. -/
theorem power_up {k : W} (k1 : 0 ≤ k.toInt) (k2 : k.toInt ≤ 26) :
    finite (Sech.power k) ∧ val (Sech.power k) = 2^(149 + k.toInt.toNat) := by
  have all : ((List.range 27).all fun i => decide ((Sech.power (BitVec.ofInt 32 (i:Int))).toNat % 2^31 < F.inf ∧
      val (Sech.power (BitVec.ofInt 32 (i:Int))) = 2^(149 + i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all k.toInt.toNat (List.mem_range.mpr (by omega)))
  rwa [show ((k.toInt.toNat : Nat) : Int) = k.toInt by omega, BitVec.ofInt_toInt] at h

/-- A word times `2^n`. -/
theorem raised {w s : W} {n : Nat} (fw : finite w) (fs : finite s) (vs : val s = 2^(149+n)) (n26 : n ≤ 26)
    (size : (val w).natAbs ≤ 2^160) : finite (fmul w s) ∧ rv (fmul w s) = rv w*2^n := by
  obtain ⟨m, t, e, m1, m2, t1⟩ := mantissa fw
  have t2 : t ≤ 160 := by
    rcases m2 with h | h
    · omega
    · apply Nat.le_of_not_lt
      intro lt
      have : 1*2^161 ≤ m*2^t := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← e] at this
      exact absurd (Nat.le_trans this size) (by decide)
  obtain ⟨g, v⟩ := mul_exact (y := val w*2^n) fw fs (by rw [vs, Int.pow_add]; grind)
    (fits_of m (t+n) (by rw [Int.natAbs_mul, e, Int.natAbs_pow, Nat.pow_add, Nat.mul_assoc]; rfl) (by omega) (by omega))
  refine ⟨g, ?_⟩
  change rv (EFT.Lane.mul w s) = _
  unfold rv
  rw [v]; push_cast; grind

/-- **A pair plus or minus 1.** The high word is above 1. -/
theorem offset_near {h l o : W} {σ : Rat} (fh : finite h) (fl : finite l) (fo : finite o) (eo : rv o = σ)
    (sg : σ = 1 ∨ σ = -1) (h1 : 127/100 ≤ rv h) (h2 : rv h ≤ 2^27*(102/100)) (wl : Within (rv l) (rv h/2^24)) :
    let r := asif_df_add_f ⟨h, l⟩ o
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi - (rv h + σ)) ((rv h + σ)/2^19) ∧
      Within (rv r.hi + rv r.lo - (rv h + rv l + σ)) (102/100*(2*rv h + σ)/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have S0 : 27/100 ≤ rv h + σ := by rcases sg with e | e <;> rw [e] <;> grind
  have S1 : 21/100*rv h ≤ rv h + σ := by rcases sg with e | e <;> rw [e] <;> grind
  have S2 : rv h + σ ≤ 2*rv h := by rcases sg with e | e <;> rw [e] <;> grind
  have so : Within σ 1 := by rcases sg with e | e <;> rw [e] <;> constructor <;> grind
  dsimp only [asif_df_add_f]
  have s := two_near (S := rv h + σ) fh fo (by constructor <;> grind)
    (by rw [eo]; unfold Within at *; constructor <;> grind) (by rw [eo]; constructor <;> grind)
  dsimp only at s
  rw [eo] at s
  generalize asif_df_2sum h o = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  generalize rv h = H at *
  obtain ⟨c1, c2⟩ := add_near (B := u*(H + σ) + tiny + H/2^24) s2 fl (s4.add wl) (by rw [hu]; grind)
  generalize fadd s.lo l = c at *
  have wc : Within (rv c) (1/10*H) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : 2/10*H ≤ rv s.hi := by rw [hu] at *; unfold Within at *; grind
  have q := fast_exact (S := 101/100*(H + σ)) s1 c1 (order_words wc (.inl ws) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_fast2sum s.hi c = q at *
  obtain ⟨q1, q2, q3⟩ := q
  refine ⟨q1, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [q2]
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- **The quotient** `(v*P - 1)/(v*P + 1)` for `P = 2^k`, with its numerator `N` and its denominator `D`. -/
theorem ratio_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : 0 ≤ k.toInt) (k2 : k.toInt ≤ 26)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat} (hP : P = 2^k.toInt.toNat)
    (room : 127/100 ≤ rv v.hi*P) :
    Exp.Pair (ratio v k).hi (ratio v k).lo ∧ ∃ N D : Rat,
      Within (N - ((rv v.hi + rv v.lo)*P - 1)) (102/100*(2*(rv v.hi*P) - 1)/2^48) ∧
      Within (D - ((rv v.hi + rv v.lo)*P + 1)) (102/100*(2*(rv v.hi*P) + 1)/2^48) ∧
      Within ((rv (ratio v k).hi + rv (ratio v k).lo)*D - N) ((1 + 1/2^19)*(rv v.hi*P - 1)/2^44) := by
  obtain ⟨fs, vs⟩ := power_up k1 k2
  have P1 : 1 ≤ P ∧ P ≤ 2^26 := by
    have a := Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := k.toInt.toNat))
    have b := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) (show k.toInt.toNat ≤ 26 by omega))
    push_cast at a b
    rw [hP]; exact ⟨a, b⟩
  have wl : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have size {w : W} (h : Within (rv w) 3) : (val w).natAbs ≤ 2^160 := by
    have := natAbs_le h
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  obtain ⟨g1, e1⟩ := raised p.hi fs vs (by omega) (size (by constructor <;> grind))
  obtain ⟨g2, e2⟩ := raised p.lo fs vs (by omega) (size (by unfold Within at *; constructor <;> grind))
  rw [← hP] at e1 e2
  have wy : Within (rv v.lo*P) (rv v.hi*P/2^24) := by
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (show 0 ≤ P by grind)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (show 0 ≤ P by grind)
    constructor <;> grind
  have H1 : rv v.hi*P ≤ 2^27*(102/100) := by
    have := Rat.mul_nonneg (show 0 ≤ 203/100 - rv v.hi by grind) (show 0 ≤ P by grind); grind
  have whole : (rv v.hi + rv v.lo)*P = rv v.hi*P + rv v.lo*P := by grind
  rw [whole]
  unfold ratio Sech.shifted
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  have less : finite (fneg 0x3f800000#32) ∧ rv (fneg 0x3f800000#32) = -1 := ⟨by unfold finite; decide, by decide +kernel⟩
  have a := offset_near (h := fmul v.hi (Sech.power k)) (l := fmul v.lo (Sech.power k)) (o := fneg 0x3f800000#32) (σ := -1)
    g1 g2 less.1 less.2 (.inr rfl) (by rw [e1]; exact room) (by rw [e1]; exact H1)
    (by rw [e1, e2]; exact wy)
  have b := offset_near (h := fmul v.hi (Sech.power k)) (l := fmul v.lo (Sech.power k)) (σ := 1) g1 g2 one.1 one.2
    (.inl rfl) (by rw [e1]; exact room) (by rw [e1]; exact H1) (by rw [e1, e2]; exact wy)
  rw [e1, e2] at a b
  dsimp only at a b
  generalize asif_df_add_f ⟨fmul v.hi (Sech.power k), fmul v.lo (Sech.power k)⟩ (fneg 0x3f800000#32) = n at *
  generalize asif_df_add_f ⟨fmul v.hi (Sech.power k), fmul v.lo (Sech.power k)⟩ 0x3f800000#32 = d at *
  generalize rv v.hi*P = H at *
  generalize rv v.lo*P = L at *
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  have hy : Within (rv d.hi) (2^28) := by unfold Within at *; constructor <;> grind
  have away : 1/2^40 ≤ rv d.hi ∨ rv d.hi ≤ -(1/2^40) := .inl (by unfold Within at *; grind)
  have x0 : 1/2^40 ≤ rv n.hi := by unfold Within at *; grind
  have x1 : rv n.hi ≤ 2^28 := by unfold Within at *; grind
  have r := div_near a1.hi a1.lo b1.hi b1.lo a1.ratio b1.ratio (.inl rfl) x0 x1 hy away
  have t := div_pair a1.hi a1.lo b1.hi b1.lo a1.ratio b1.ratio (.inl rfl) x0 x1 hy away
  dsimp only at r
  refine ⟨t, rv n.hi + rv n.lo, rv d.hi + rv d.lo, ?_, ?_, r.2.2.mono ?_⟩
  · unfold Within at a3 ⊢; constructor <;> grind
  · unfold Within at b3 ⊢; constructor <;> grind
  · unfold Within at a2; grind

end AsIf.Tanhf
