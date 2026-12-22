import AsIf.MathCore.SinhSteps

/-! The error of `v ± 1/(v*4^k)`, the step that `sinhf` and `coshf` take after the core. -/

namespace AsIf.Hyp
open MathCore Real32 Model Fused EFT EFT.Lane Tanpi Grid

/-- A rounded sum of two words, of either sign. -/
theorem add_code {h l : W} (fh : finite h) (fl : finite l) (ne : val h + val l ≠ 0) :
    (fadd h l).toNat = round F 1 (val h + val l).natAbs + (if val h + val l < 0 then 2^31 else 0) := by
  have this := congrArg BitVec.toNat (show fadd h l = add h l from rfl)
  rw [this, add_val fh fl, stored]
  unfold negative
  simp only [Format.pack]
  by_cases s : val h + val l < 0
  · rw [ite_eq_left s, ite_eq_left (by simp [s])]; rw [F_sign, Nat.add_comm]
  · rw [ite_eq_right s, ite_eq_right (by simp [s, ne]), Nat.add_zero]

/-- `1` or `-1`. -/
def sigma (neg : Bool) : Rat := cond neg (-1) 1

theorem flip_words (neg : Bool) {v : DF} {k : W} :
    ∃ q : DF, q = asif_df_div ⟨0x3f800000#32, 0#32⟩ v ∧
      flip neg v k = ⟨fmul (cond neg (fneg q.hi) q.hi) (square k), fmul (cond neg (fneg q.lo) q.lo) (square k)⟩ := by
  refine ⟨_, rfl, ?_⟩
  cases neg <;> rfl

theorem signed_word (neg : Bool) {w : W} (f : finite w) : finite (cond neg (fneg w) w) ∧
    rv (cond neg (fneg w) w) = sigma neg*rv w ∧ (val (cond neg (fneg w) w)).natAbs = (val w).natAbs := by
  cases neg
  · refine ⟨f, ?_, rfl⟩
    change rv w = 1*rv w
    rw [Rat.one_mul]
  · refine ⟨finite_neg f, ?_, ?_⟩
    · change rv (fneg w) = -1*rv w
      rw [show rv (fneg w) = -rv w from rv_neg w]; grind
    · change (val (EFT.Lane.neg w)).natAbs = _
      rw [neg_val, Int.natAbs_neg]

/-- **The sum of the core and its scaled reciprocal.** `Q = 1/v` and `P = 4^-k`. -/
theorem both_near (neg : Bool) {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : 0 ≤ k.toInt) (k2 : k.toInt ≤ 26)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P Q : Rat} (hP : P*2^(2*k.toInt.toNat) = 1)
    (hQ : Q*(rv v.hi + rv v.lo) = 1) (P0 : 0 < P) (room : P*Q ≤ 3/5*rv v.hi) :
    let r := asif_df_add v (flip neg v k)
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi + rv r.lo - (rv v.hi + rv v.lo + sigma neg*(P*Q)))
      ((31/10*rv v.hi + 264/10*(P*Q))/2^48) := by
  obtain ⟨h, l⟩ := v
  dsimp only at *
  have one : finite 0x3f800000#32 ∧ finite 0#32 ∧ rv 0x3f800000#32 = 1 ∧ rv 0#32 = 0 :=
    ⟨by unfold finite; decide, by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  have ratio := p.ratio
  have hl : Within (rv l) (rv h/2^24) := by
    have := thin_word ratio 1 (B := rv h) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  obtain ⟨q, hq, fl⟩ := flip_words neg (v := ⟨h, l⟩) (k := k)
  have thin : 2^24*(val (0#32 : W)).natAbs ≤ (val (0x3f800000#32 : W)).natAbs := by decide +kernel
  have d := div_near (a := ⟨0x3f800000#32, 0#32⟩) (b := ⟨h, l⟩) (X := 1) one.1 one.2.1 p.hi p.lo thin ratio
    (.inl one.2.2.1) (by decide +kernel) (by decide +kernel) (by constructor <;> grind) (by left; grind)
  have dr := div_ratio (a := ⟨0x3f800000#32, 0#32⟩) (b := ⟨h, l⟩) (X := 1) one.1 one.2.1 p.hi p.lo thin ratio
    (.inl one.2.2.1) (by decide +kernel) (by decide +kernel) (by constructor <;> grind) (by left; grind)
  dsimp only at d
  rw [← hq] at d dr
  rw [one.2.2.1, one.2.2.2] at d
  rw [fl]
  clear hq fl one thin
  obtain ⟨q1, q2⟩ := q
  dsimp only at *
  obtain ⟨f1, f2, d⟩ := d
  have Q0 : 0 < Q := by
    apply Rat.not_le.mp; intro n
    have := Rat.mul_nonneg (show 0 ≤ -Q by grind) (show 0 ≤ rv h + rv l by unfold Within at hl; grind)
    grind
  -- The quotient is `Q` up to `Q/2^44`.
  have near : Within (rv q1 + rv q2 - Q) (Q/2^44) := by
    have a := Rat.mul_le_mul_of_nonneg_right d.1 (Rat.le_of_lt Q0)
    have b := Rat.mul_le_mul_of_nonneg_right d.2 (Rat.le_of_lt Q0)
    have e : ((rv q1 + rv q2)*(rv h + rv l) - (1 + 0))*Q = rv q1 + rv q2 - Q := by
      have : (rv q1 + rv q2)*(rv h + rv l)*Q = (rv q1 + rv q2)*(Q*(rv h + rv l)) := by grind
      rw [hQ] at this; grind
    rw [e] at a b
    constructor <;> grind
  have Qs : 49/100 ≤ Q ∧ Q ≤ 104/100 := by
    unfold Within at hl
    constructor <;> apply Rat.not_lt.mp <;> intro n
    · have := Rat.mul_lt_mul_of_pos_right n (show 0 < rv h + rv l by grind); grind
    · have := Rat.mul_lt_mul_of_pos_right n (show 0 < rv h + rv l by grind); grind
  have thin : Within (rv q2) (Q*(10001/10000)/2^24) ∧ 0 < rv q1 := by
    have c := Rat.natCast_le_natCast.mpr dr
    push_cast at c
    have h := natAbs_cases (val q2)
    have k := natAbs_cases (val q1)
    have l0 : (0:Rat) ≤ ((val q2).natAbs : Nat) := Rat.natCast_nonneg
    have h0 : (0:Rat) ≤ ((val q1).natAbs : Nat) := Rat.natCast_nonneg
    unfold rv Within at near ⊢
    rcases h with h | h <;> rcases k with k | k <;> rw [h] at c l0 <;> rw [k] at c h0 <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind
  obtain ⟨thin, q0⟩ := thin
  have q1b : 48/100 ≤ rv q1 ∧ rv q1 ≤ 105/100 := by unfold Within at near thin; grind
  obtain ⟨g1, e1, n1⟩ := signed_word neg f1
  obtain ⟨g2, e2, n2⟩ := signed_word neg f2
  have sg : sigma neg = 1 ∨ sigma neg = -1 := by cases neg <;> decide
  have s := scaled_pair (k := k) g1 g2 (by rw [n1, n2]; exact dr) k1 k2
    (by rw [e1]; rcases sg with s | s <;> rw [s] <;> grind)
    (by rw [e1]; unfold Within; rcases sg with s | s <;> rw [s] <;> constructor <;> grind) hP
  rw [e1, e2] at s
  generalize fmul (cond neg (fneg q1) q1) (square k) = w1 at *
  generalize fmul (cond neg (fneg q2) q2) (square k) = w2 at *
  generalize sigma neg = σ at *
  obtain ⟨s1, s2, s3, s4, s5⟩ := s
  clear dr n1 n2 e1 e2 g1 g2 ratio hP
  -- Everything is linear in the products with `P`.
  have m1 := Rat.mul_le_mul_of_nonneg_left near.1 (Rat.le_of_lt P0)
  have m2 := Rat.mul_le_mul_of_nonneg_left near.2 (Rat.le_of_lt P0)
  have m3 := Rat.mul_le_mul_of_nonneg_left thin.1 (Rat.le_of_lt P0)
  have m4 := Rat.mul_le_mul_of_nonneg_left thin.2 (Rat.le_of_lt P0)
  have PQ0 : 0 < P*Q := Rat.mul_pos P0 Q0
  have bP : P ≤ 2031/1000*(P*Q) := by
    have := Rat.mul_nonneg (show 0 ≤ 2031/1000 - (rv h + rv l) by unfold Within at hl; grind) (Rat.le_of_lt PQ0)
    have e : (rv h + rv l)*(P*Q) = P*(Q*(rv h + rv l)) := by grind
    rw [hQ] at e; grind
  have pq1 : 0 < P*rv q1 := Rat.mul_pos P0 q0
  have hi1 : rv w1 = σ*(P*rv q1) := by rw [s3]; grind
  have lo1 : Within (rv w2 - σ*(P*rv q2)) (P*(101/100)/2^47) := by
    rw [show σ*(P*rv q2) = σ*rv q2*P by grind]; exact s5
  have m1 : -(P*Q/2^44) ≤ P*rv q1 + P*rv q2 - P*Q := by grind
  have m2 : P*rv q1 + P*rv q2 - P*Q ≤ P*Q/2^44 := by grind
  have m3 : -(P*Q*(10001/10000)/2^24) ≤ P*rv q2 := by grind
  have m4 : P*rv q2 ≤ P*Q*(10001/10000)/2^24 := by grind
  clear s3 s5 hQ d near thin q1b Qs q0 Q0
  generalize P*rv q1 = a at *
  generalize P*rv q2 = b at *
  generalize P*Q = R at *
  have aR : a ≤ 1001/1000*R := by grind
  have t := add_tight (ah := h) (al := l) (bh := w1) (bl := w2) (S := rv h + 1001/1000*R)
    (T := rv h/2^24 + P*(1001/1000)/2^23) p.hi p.lo s1 s2 (by constructor <;> grind)
    (by rw [hi1]; unfold Within; rcases sg with s | s <;> rw [s] <;> constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
    (by rw [hi1]; unfold Within; rcases sg with s | s <;> rw [s] <;> constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by grind) (by grind) (by grind) (by grind)
    (by left; rw [hi1]; rcases sg with s | s <;> rw [s] <;> grind)
  dsimp only at t
  refine ⟨t.1, ?_⟩
  have t := t.2
  rw [hi1] at t
  generalize rv (asif_df_add ⟨h, l⟩ ⟨w1, w2⟩).hi = r1 at *
  generalize rv (asif_df_add ⟨h, l⟩ ⟨w1, w2⟩).lo = r2 at *
  have pq : Within (a + b - R) (R/2^44) := ⟨m1, m2⟩
  clear s4 hl m1 m2 m3 m4 aR pq1 hi1 s1 s2 room h2 k1 k2 p
  generalize rv h = h at *
  generalize rv l = l at *
  generalize rv w2 = w at *
  rcases sg with s | s <;> subst s <;> unfold Within at * <;> constructor <;> grind

end AsIf.Hyp
