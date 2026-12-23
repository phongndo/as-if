import AsIf.MathCore.TanhOverMain
import AsIf.MathCore.SinhOverPair

/-!
`1/m` for a word `m` between 1 and 2, by the quotient of pairs. The first remainder is exact, so the error is close to
`2^-48`, where the general bound is `2^-44`. The results of `as_if_tanh_over_xf_cr` below `2^-126` need that.
-/

namespace AsIf.TanhOver
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

/-! Sums without rounding. -/

theorem sum_left {a b : W} (fa : finite a) (fb : finite b) (z : val a = 0) :
    finite (fadd a b) ∧ val (fadd a b) = val b := by
  have := Alg.fadd_exact fa fb (by rw [z, Int.zero_add]; exact fits fb)
  exact ⟨this.1, by rw [this.2, z, Int.zero_add]⟩

theorem sum_right {a b : W} (fa : finite a) (fb : finite b) (z : val b = 0) :
    finite (fadd a b) ∧ val (fadd a b) = val a := by
  have := Alg.fadd_exact fa fb (by rw [z, Int.add_zero]; exact fits fa)
  exact ⟨this.1, by rw [this.2, z, Int.add_zero]⟩

/-- `TwoSum` of words whose sum is a word. -/
theorem two_exact {a b : W} (fa : finite a) (fb : finite b) (fit : Fits F (val a + val b)) :
    finite (asif_df_2sum a b).hi ∧ finite (asif_df_2sum a b).lo ∧ val (asif_df_2sum a b).hi = val a + val b ∧
      val (asif_df_2sum a b).lo = 0 := by
  have e := Alg.fadd_exact fa fb fit
  have v := Alg.fsub_exact e.1 fa (by
    rw [e.2, show val a + val b - val a = val b by omega]; exact fits fb)
  have p := Alg.pair_2sum fa fb e.1 v.1
  have h : val (asif_df_2sum a b).hi = val a + val b := e.2
  have s := p.sum
  exact ⟨p.hi, p.lo, h, by omega⟩

/-- **The first remainder** `x - (h + l)` is exact when `h` is close to `x`. -/
theorem remainder {x z h l : W} (fx : finite x) (fz : finite z) (z0 : val z = 0)
    (p : Alg.Pair (val h + val l) ⟨h, l⟩) (sign : (0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0))
    (r1 : (val h).natAbs ≤ 2*(val x).natAbs) (r2 : (val x).natAbs ≤ 2*(val h).natAbs)
    (big : (val x).natAbs ≤ 2^250) :
    let r := asif_df_add ⟨x, z⟩ ⟨fneg h, fneg l⟩
    finite r.hi ∧ finite r.lo ∧ val r.hi + val r.lo = val x - (val h + val l) ∧
      2^24*(val r.lo).natAbs ≤ (val r.hi).natAbs := by
  obtain ⟨c1, c2, c3⟩ := Alg.cancel fx p sign r1 r2
  have nh : val (fneg h) = -val h := neg_val h
  have nl : val (fneg l) = -val l := neg_val l
  have small : 2^24*(val l).natAbs ≤ (val h).natAbs := p.small
  have fl : finite (fneg l) := finite_neg p.lo
  have fh : finite (fneg h) := finite_neg p.hi
  obtain ⟨s1, s2, s3, s4⟩ := two_exact fx fh (by
    rw [nh, show val x + -val h = val x - val h by omega, ← c2]; exact fits c1)
  obtain ⟨t1, t2, t3, t4⟩ := two_exact fz fl (by rw [z0, Int.zero_add]; exact fits fl)
  dsimp only [asif_df_add]
  generalize asif_df_2sum x (fneg h) = s at *
  generalize asif_df_2sum z (fneg l) = t at *
  obtain ⟨g1, v1⟩ := sum_left s2 t1 s4
  generalize fadd s.lo t.hi = c at *
  have v := Alg.pair_fast s1 g1 (Alg.fadd_finite s1 g1 (by omega))
    (by rcases c3 with c | c; exact .inl (by omega); exact .inr (by omega))
  generalize asif_df_fast2sum s.hi c = v' at *
  have vs := v.small
  have sum := v.sum
  obtain ⟨g2, v2⟩ := sum_right v.lo t2 t4
  generalize fadd v'.lo t.lo = d at *
  have w := Alg.pair_fast v.hi g2 (Alg.fadd_finite v.hi g2 (by omega)) (.inl (by omega))
  refine ⟨w.hi, w.lo, ?_, w.small⟩
  rw [w.sum]; omega

/-- **A product of two words** as a pair, without error. -/
theorem product {m q : W} (fm : finite m) (fq : finite q) (m1 : 1 ≤ rv m) (q1 : 1/4 ≤ rv q)
    (near : Within (rv m*rv q - 1) (1/2^10)) :
    let p := asif_df_mul_f ⟨m, 0#32⟩ q
    Alg.Pair (val p.hi + val p.lo) p ∧ rv p.hi + rv p.lo = rv m*rv q ∧ Within (rv p.hi - 1) (1/2^8) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have z : finite 0#32 ∧ val 0#32 = 0 := ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨g1, n1⟩ := mul_near (B := 2) fm fq (by unfold Within at *; constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := Program.prodError_exact fm fq g1 (by grind) (by grind)
  obtain ⟨g3, n3⟩ := fused_exact (a := 0#32) (b := q) (c := prodError m q) (y := val (prodError m q)) z.1 fq g2
    (by rw [z.2, Int.zero_mul, Int.zero_add]) (fits g2)
  have e3 : rv (fmaf 0#32 q (prodError m q)) = rv (prodError m q) := by
    change rv (fused 0#32 q (prodError m q)) = _
    unfold rv; rw [n3]
  change let p := asif_df_fast2sum (fmul m q) (fmaf 0#32 q (prodError m q))
    Alg.Pair (val p.hi + val p.lo) p ∧ rv p.hi + rv p.lo = rv m*rv q ∧ Within (rv p.hi - 1) (1/2^8)
  change finite (fmaf 0#32 q (prodError m q)) at g3
  change rv (prodError m q) = rv m*rv q - rv (fmul m q) at n2
  rw [n2] at e3
  generalize fmaf 0#32 q (prodError m q) = c at *
  generalize fmul m q = h at *
  generalize rv m*rv q = X at *
  have wc : Within (rv c) (1/2^20) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have order := order_words (a := h) (A := 1/2) wc (.inl (by rw [hu] at *; unfold Within at *; grind)) (by grind)
  have p := Alg.pair_fast g1 g3 (add_near (B := 2) g1 g3 (by
    rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)).1 (.inl (by omega))
  dsimp only
  generalize asif_df_fast2sum h c = r at *
  have s : rv r.hi + rv r.lo = X := by
    have := congrArg (fun n : Int => (n:Rat)) p.sum
    push_cast at this
    unfold rv at *; grind
  refine ⟨by rw [p.sum]; exact p, s, ?_⟩
  have b := p.near.best (fits g1)
  have b : (val r.lo).natAbs ≤ (val c).natAbs := by have := p.sum; omega
  have wl : Within (rv r.lo) (1/2^20) := by
    have k : 2^24*(val r.lo).natAbs ≤ (2^24*val c).natAbs := by omega
    have := thin k (1/2^149) (B := 2^24*(1/2^20)) (by
      push_cast; unfold rv at wc; unfold Within at *; constructor <;> grind)
    unfold rv; unfold Within at *; constructor <;> grind
  unfold Within at *; constructor <;> grind

theorem val_between {w : W} (h1 : 1/2 ≤ rv w) (h2 : rv w ≤ 2) : 2^148 ≤ val w ∧ val w ≤ 2^150 := by
  unfold rv at *
  constructor <;> apply Rat.intCast_le_intCast.mp
  · rw [show (((2^148 : Int)) : Rat) = 2^148 by decide +kernel]; grind
  · rw [show (((2^150 : Int)) : Rat) = 2^150 by decide +kernel]; grind

/-- A word that is not larger than another one, after scaling. -/
theorem scaled_le {l h : W} (s : (val l).natAbs ≤ (val h).natAbs) (y : Rat) {B : Rat} (w : Within (y*rv h) B) :
    Within (y*rv l) B := by
  have t := thin (p := val l) (r := 2^24*val h) (by omega) (y/2^149) (B := 2^24*B) (by
    push_cast; rw [scaled] at w; unfold Within at *; constructor <;> grind)
  rw [scaled]; unfold Within at *; constructor <;> grind

/-- **The quotient** `1/m`. -/
theorem reciprocal_near {m : W} (fm : finite m) (m1 : 1 ≤ rv m) (m2 : rv m ≤ 2) :
    let r := asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨m, 0#32⟩
    Exp.Pair r.hi r.lo ∧ Within ((rv r.hi + rv r.lo)*rv m - 1) (11/10/2^48) := by
  have hu : u = 8388609 / 140737488355328 := rfl
  have z : finite 0#32 ∧ val 0#32 = 0 := ⟨by unfold finite; decide, by decide +kernel⟩
  have zr : rv 0#32 = 0 := by decide +kernel
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 ∧ val 0x3f800000#32 = 2^149 :=
    ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
  have hy : Within (rv m) (2^20) := by constructor <;> grind
  have away : 1/2^40 ≤ rv m ∨ rv m ≤ -(1/2^40) := .inl (by grind)
  have lb : 2^24*(val (0#32 : W)).natAbs ≤ (val m).natAbs := by rw [z.2]; exact Nat.zero_le _
  refine ⟨Quot.div_pair (a := ⟨0x3f800000#32, 0#32⟩) (b := ⟨m, 0#32⟩) (X := 1) one.1 z.1 fm z.1
    (by rw [z.2]; exact Nat.zero_le _) lb (.inl one.2.1) (by grind) (by grind) hy away, ?_⟩
  dsimp only [asif_df_div]
  -- The first digit, its product and the remainder.
  obtain ⟨g1, n1⟩ := quot_near (X := 1) (Y := 2) one.1 fm (by rw [one.2.1]; constructor <;> grind)
    (by constructor <;> grind) (by grind) away
  rw [one.2.1] at n1
  have n1 := n1.mono (show (1 + 2/2^126)/(2^24-1) ≤ 1001/1000*u by rw [hu]; grind)
  generalize fdiv 0x3f800000#32 m = q1 at *
  have b1 : 1/4 ≤ rv q1 := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (show 0 ≤ rv m by grind)
    rw [hu] at *; unfold Within at n1; grind
  obtain ⟨p1, p2, p3⟩ := product fm g1 m1 b1 (n1.mono (by rw [hu]; grind))
  generalize asif_df_mul_f ⟨m, 0#32⟩ q1 = p at *
  obtain ⟨v1, v2⟩ := val_between (w := p.hi) (by unfold Within at p3; grind) (by unfold Within at p3; grind)
  have r := remainder one.1 z.1 z.2 p1 (.inl ⟨by rw [one.2.2]; omega, by omega⟩) (by rw [one.2.2]; omega)
    (by rw [one.2.2]; omega) (by rw [one.2.2]; decide)
  dsimp only at r
  generalize asif_df_add ⟨0x3f800000#32, 0#32⟩ ⟨fneg p.hi, fneg p.lo⟩ = r1 at *
  obtain ⟨s1, s2, s3, s4⟩ := r
  have s3 : rv r1.hi + rv r1.lo = 1 - rv m*rv q1 := by
    have := congrArg (fun n : Int => (n:Rat)) s3
    push_cast at this
    rw [← p2, ← one.2.1]
    unfold rv; grind
  have w1 : Within (rv r1.hi) (1002/1000*u) := by
    rcases Rat.le_total (a := 0) (b := rv r1.hi) with h | h
    · have := thin_word s4 1 (B := rv r1.hi) (by rw [Rat.one_mul]; constructor <;> grind)
      rw [Rat.one_mul] at this
      rw [hu] at *; unfold Within at *; constructor <;> grind
    · have := thin_word s4 1 (B := -rv r1.hi) (by rw [Rat.one_mul]; constructor <;> grind)
      rw [Rat.one_mul] at this
      rw [hu] at *; unfold Within at *; constructor <;> grind
  have w2 : Within (rv r1.lo) (1002/1000*u/2^24) := by
    have := thin_word s4 1 (by rw [Rat.one_mul]; exact w1)
    rwa [Rat.one_mul] at this
  -- The second digit.
  have s := step_near s1 s2 fm z.1 w1 w2 (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
    hy away lb
  change let q := fdiv r1.hi m
    let p := asif_df_mul_f ⟨m, 0#32⟩ q
    let r := asif_df_add r1 ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv m*rv q - rv r1.hi) _ ∧ Within (rv 0#32*rv q) _ ∧
      Within (rv r.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo + (rv m*rv q + rv 0#32*rv q) - (rv r1.hi + rv r1.lo)) _ at s
  dsimp only at s
  generalize fdiv r1.hi m = q2 at *
  generalize asif_df_mul_f ⟨m, 0#32⟩ q2 = p' at *
  generalize asif_df_add r1 ⟨fneg p'.hi, fneg p'.lo⟩ = r2 at *
  obtain ⟨g2, t1, t2, t3, -, t4, t5, t6⟩ := s
  rw [zr, Rat.zero_mul, Rat.add_zero] at t6
  -- The third digit.
  obtain ⟨g3, n3⟩ := quot_near (X := 9*u^2) (Y := 2) t1 fm (t4.mono (by rw [hu]; grind)) (by constructor <;> grind)
    (by rw [hu]; grind) away
  generalize fdiv r2.hi m = q3 at *
  have m0 : rv m ≠ 0 := by grind
  have y1 : Within (rv m*rv q1) (1001/1000) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have y2 : Within (rv m*rv q2) (1/2^20) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have y3 : Within (rv m*rv q3) (10*u^2) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have low : 999/1000 ≤ rv m*rv q1 := by rw [hu] at *; unfold Within at n1; grind
  -- The digits are added up.
  have w3 := unscale away y1
  have w4 := unscale away y2
  have w5 := unscale away y3
  have fin {a b : W} (fa : finite a) (fb : finite b) (h : Within (rv a + rv b) (2^70)) :
      finite (fadd a b) := (Tanpi.add_near fa fb h (by decide +kernel)).1
  have p := Alg.pair_fast g1 g2 (fin g1 g2 (by unfold Within at *; constructor <;> grind))
    (.inl (order_of m0 y2 (.inl (by grind))))
  have s := pair_scaled p (rv m) (A := 1002/1000) (by unfold Within at *; constructor <;> grind)
  have fh := p.hi
  have fl := p.lo
  dsimp only [asif_df_add_f]
  generalize asif_df_fast2sum q1 q2 = a at *
  obtain ⟨a1, a2, a3⟩ := s
  have w6 := unscale away a2
  have w7 := unscale away a3
  have wide : Within (rv a.hi + rv q3) (2^70) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have n := Tanpi.add_near fh g3 wide (by decide +kernel)
  have t0 : u*2^70 + tiny ≤ 2^50 := by decide +kernel
  have back := (sub_near (B := 2^71) n.1 fh (by
    rw [show rv (fadd a.hi q3) - rv a.hi = (rv (fadd a.hi q3) - (rv a.hi + rv q3)) + rv q3 by grind]
    exact (n.2.add w5).mono (by rw [hu] at *; grind)) (by decide +kernel)).1
  have p := Alg.pair_2sum fh g3 n.1 back
  have b := p.near.best (fits fh)
  have b : (val (asif_df_2sum a.hi q3).lo).natAbs ≤ (val q3).natAbs := by have := p.sum; omega
  have s := pair_scaled p (rv m) (A := 1003/1000) (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  have gh := p.hi
  have gl := p.lo
  have c3 := scaled_le b (rv m) y3
  generalize asif_df_2sum a.hi q3 = t at *
  obtain ⟨c1, c2, -⟩ := s
  have w8 := unscale away c3
  have fd := fin gl fl (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  have d := add_scaled gl fl fd (rv m) (B := 10*u^2 + 1002/1000*(1+1/2^23)/2^24) (by
    unfold Within at *; constructor <;> grind)
  generalize fadd t.lo a.lo = d' at *
  have w9 := unscale away d.1
  have e1 : rv m*(rv t.hi + rv t.lo) = rv m*rv a.hi + rv m*rv q3 := by rw [c1]; grind
  have e2 : rv m*(rv a.hi + rv a.lo) = rv m*rv q1 + rv m*rv q2 := by rw [a1]; grind
  have w10 := unscale away c2
  have p := Alg.pair_fast gh fd (fin gh fd (by rw [hu] at *; unfold Within at *; constructor <;> grind))
    (.inl (order_of m0 d.1 (.inl (by rw [hu] at *; unfold Within at *; grind))))
  have s := (pair_scaled p (rv m) (A := 2) (by rw [hu] at *; unfold Within at *; constructor <;> grind)).1
  have d := d.2
  generalize asif_df_fast2sum t.hi d' = r at *
  rw [s, show (rv t.hi + rv d')*rv m = rv m*rv t.hi + rv m*rv d' by grind]
  rw [Rat.mul_add] at e1 e2
  clear w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 s y1 y2 y3 c2 c3 a2 a3 t3 t4 p2 p3 wide n away hy low b1
  rw [hu] at *
  generalize rv m*rv q1 = Q1 at *
  generalize rv m*rv q2 = Q2 at *
  generalize rv m*rv q3 = Q3 at *
  generalize rv m*rv t.hi = T1 at *
  generalize rv m*rv t.lo = T2 at *
  generalize rv m*rv a.hi = A1 at *
  generalize rv m*rv a.lo = A2 at *
  generalize rv m*rv d' = D at *
  unfold Within at *
  constructor <;> grind

end AsIf.TanhOver
