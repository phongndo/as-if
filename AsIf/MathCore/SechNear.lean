import AsIf.MathCore.SechMain
import AsIf.MathCore.SinhPair

/-! The error of `as_if_sechf_cr` below 20. -/

namespace AsIf.Sech
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

theorem power_word {k : W} (k1 : -52 ≤ k.toInt) (k2 : k.toInt ≤ 0) :
    finite (power k) ∧ val (power k) = 2^(149 - (-k.toInt).toNat) := by
  have all : ((List.range 53).all fun i => decide ((power (BitVec.ofInt 32 (-(i:Int)))).toNat % 2^31 < F.inf ∧
      val (power (BitVec.ofInt 32 (-(i:Int)))) = 2^(149 - i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (-k.toInt).toNat (List.mem_range.mpr (by omega)))
  rwa [show -(((-k.toInt).toNat : Nat) : Int) = k.toInt by omega, BitVec.ofInt_toInt] at h

/-- A pair near 1 times a power of 2. The high word is exact. -/
theorem shift_pair {h l w : W} {n : Nat} (fh : finite h) (fl : finite l) (fs : finite w) (vs : val w = 2^(149-n))
    (n52 : n ≤ 52) (ratio : 2^24*(val l).natAbs ≤ (val h).natAbs) (lo' : 1/4 ≤ rv h) (hi' : rv h ≤ 3)
    {P : Rat} (hP : P*2^n = 1) :
    finite (fmul h w) ∧ finite (fmul l w) ∧ rv (fmul h w) = rv h*P ∧ 0 < P ∧ 1/2^52 ≤ P ∧
      Within (rv (fmul l w) - rv l*P) (rv h*P*(101/100)/2^48) := by
  have lo : 1/4 ≤ rv h ∨ rv h ≤ -(1/4) := .inl lo'
  have hi : Within (rv h) 3 := by constructor <;> grind
  have N0 : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have P0 : 0 < P := by
    have := Rat.mul_pos (show (0:Rat) < 1 by decide) (Rat.inv_pos.mpr N0)
    grind
  have split : (2:Int)^149 = 2^(149-n)*2^n := by rw [← Int.pow_add]; congr 1; omega
  have rw_ : rv w = P := by
    have : (2:Rat)^149 = 2^(149-n)*2^n := by
      have := congrArg (fun n : Int => (n : Rat)) split
      push_cast at this; exact this
    unfold rv
    rw [vs]; push_cast
    rw [this]
    have a : (0:Rat) < 2^(149-n) := Rat.pow_pos (by decide)
    grind
  have PN : P ≤ 1 := by
    have : (1:Rat) ≤ 2^n := by
      have := Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := n))
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  have PL : 1/2^52 ≤ P := by
    have : (2:Rat)^n ≤ 2^52 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) n52)
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  -- The high word keeps its significand.
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fh
  have big : 2^147 ≤ (val h).natAbs := by
    have := le_natAbs lo
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have s2 : 52 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^51 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have dv : (2:Int)^n ∣ val h := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [e, Int.natAbs_pow]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) m
  obtain ⟨y, hy⟩ := dv
  have ya : y.natAbs = m*2^(s-n) := by
    have : 2^n*y.natAbs = 2^n*(m*2^(s-n)) := by
      have a : (val h).natAbs = 2^n*y.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [← a, e, Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) this
  obtain ⟨g1, v1⟩ := mul_exact (y := y) fh fs (by rw [hy, vs, split]; grind)
    (fits_of m (s-n) ya (by omega) (by
      apply Nat.le_of_not_lt
      intro lt
      have hh := natAbs_le hi
      have : (val h).natAbs ≤ 2^151 := by
        apply Rat.natCast_le_natCast.mp
        push_cast; grind
      have : 1*2^253 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      omega))
  have wl : Within (rv l) (rv h/2^24) := by
    have := thin_word ratio 1 (B := rv h) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have wp : Within (rv l*rv w) (rv h*P/2^24) := by
    rw [rw_]
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (Rat.le_of_lt P0)
    constructor <;> grind
  have hp3 : 1/2^54 ≤ rv h*P ∧ rv h*P ≤ 3 := by
    have a := Rat.mul_nonneg (show 0 ≤ rv h - 1/4 by grind) (Rat.le_of_lt P0)
    have b := Rat.mul_nonneg (show 0 ≤ 3 - rv h by grind) (Rat.le_of_lt P0)
    constructor <;> grind
  obtain ⟨g2, n2⟩ := mul_near fl fs wp (by grind)
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  rw [rw_] at n2 wp
  refine ⟨g1, g2, ?_, P0, PL, ?_⟩
  · change rv (mul h w) = _
    unfold rv
    rw [v1, hy]; push_cast
    grind
  · clear hi lo ratio hy ya e hP rw_ split wl vs v1
    generalize rv l*P = Z at *
    generalize rv h*P = H at *
    change Within (rv (mul l w) - Z) _
    change Within (rv (mul l w) - Z) _ at n2
    generalize rv (mul l w) = R at *
    rw [hu] at *; unfold Within at *; constructor <;> grind

/-- The denominator. -/
def under (v : DF) (k : W) : DF :=
  asif_df_add_f (asif_df_mul (shifted v k) (shifted v k)) 0x3f800000#32

/-- **The denominator** is `1 + y` for the square `y` of the shifted pair. -/
theorem under_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -30 ≤ k.toInt) (k2 : k.toInt ≤ 0)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat} (hP : P*2^(-k.toInt).toNat = 1)
    (room : rv v.hi*P ≤ 101/100) :
    Exp.Pair (under v k).hi (under v k).lo ∧ Within (rv (under v k).hi - 3/2) (6/10) ∧
      Within (rv (under v k).hi + rv (under v k).lo - (1 + (rv v.hi + rv v.lo)*P*((rv v.hi + rv v.lo)*P)))
        ((102/100 + 165/10*(rv v.hi*P*(rv v.hi*P)))/2^48) := by
  obtain ⟨fs, vs⟩ := power_word (k := k) (by omega) k2
  obtain ⟨h, l⟩ := v
  dsimp only at *
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have one : finite 0x3f800000#32 ∧ rv 0x3f800000#32 = 1 := ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨g1, g2, e1, P0, -, n2⟩ := shift_pair p.hi p.lo fs vs (by omega) p.ratio (by grind) (by grind) hP
  have low : 1/2^31 ≤ rv h*P := by
    have big : (2:Rat)^(-k.toInt).toNat ≤ 2^30 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) (show (-k.toInt).toNat ≤ 30 by omega))
      push_cast at this; exact this
    have a := Rat.mul_le_mul_of_nonneg_left big (Rat.le_of_lt P0)
    have b := Rat.mul_nonneg (show 0 ≤ rv h - 97/100 by grind) (Rat.le_of_lt P0)
    grind
  have wl : Within (rv l*P) (rv h*P/2^24) := by
    have wl : Within (rv l) (rv h/2^24) := by
      have := thin_word p.ratio 1 (B := rv h) (by rw [Rat.one_mul]; constructor <;> grind)
      rwa [Rat.one_mul] at this
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (Rat.le_of_lt P0)
    constructor <;> grind
  unfold under shifted
  dsimp only
  generalize power k = w at *
  generalize fmul h w = a at *
  generalize fmul l w = b at *
  have whole : (rv h + rv l)*P = rv h*P + rv l*P := by grind
  rw [whole]
  clear whole fs vs hP
  generalize rv l*P = B at *
  rw [← e1] at n2 room low wl ⊢
  clear e1 h1 h2 p k1 k2 P0
  generalize hA : rv a = A at *
  -- Products of bounded factors.
  have wA : Within A A := by constructor <;> grind
  have wb : Within (rv b) (A*(10001/10000)/2^24) := by unfold Within at *; constructor <;> grind
  have y0 : 1/2^62 ≤ A*A := by
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^31 by grind) (show 0 ≤ A + 1/2^31 by grind)
    grind
  have y1 : A*A ≤ 1021/1000 := by
    have := Rat.mul_nonneg (show 0 ≤ 101/100 - A by grind) (show 0 ≤ 101/100 + A by grind)
    grind
  have ab := wA.mul wb
  have bb := wb.mul wb
  have r := dfmul_near (ah := a) (al := b) (bh := a) (bl := b) (X := 1001/1000*(A*A)) g1 g2 g1 g2
    (by rw [hA]; exact (wA.mul wA).mono (by grind)) (by rw [hA, Rat.mul_comm]; exact ab.mono (by grind))
    (by rw [hA]; exact ab.mono (by grind)) (bb.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  rw [hA] at r
  generalize asif_df_mul ⟨a, b⟩ ⟨a, b⟩ = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  -- The square of the rounded low word against that of the exact one.
  have sq : Within ((A + rv b)*(A + rv b) - (A + B)*(A + B)) (204/100*(A*A)/2^48) := by
    have c := n2.mul (show Within (2*A + rv b + B) (A*(20001/10000)) by unfold Within at *; constructor <;> grind)
    rw [show (A + rv b)*(A + rv b) - (A + B)*(A + B) = (rv b - B)*(2*A + rv b + B) by grind]
    exact c.mono (by grind)
  have near : Within (rv r.hi + rv r.lo - (A + B)*(A + B)) (1427/100*(A*A)/2^48) := by
    rw [hu] at r5; unfold Within at *; constructor <;> grind
  clear r5 sq ab bb wb wA n2 wl hA low room
  generalize (A + B)*(A + B) = y at *
  generalize A*A = Y at *
  dsimp only [asif_df_add_f]
  have s := two_near (S := 1 + 1002/1000*Y) r1 one.1 (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [one.2]; constructor <;> grind) (by rw [one.2, hu] at *; unfold Within at *; constructor <;> grind)
  dsimp only at s
  rw [one.2] at s
  generalize asif_df_2sum r.hi 0x3f800000#32 = s at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨c1, c2⟩ := add_near (B := u*(1 + 1002/1000*Y) + tiny + 11/10*u*(1001/1000*Y)) s2 r2
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fadd s.lo r.lo = c at *
  have wc : Within (rv c) (1/2^20) := by rw [hu] at *; unfold Within at *; constructor <;> grind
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

/-- The three digits of a quotient near 1 give a pair. -/
theorem digits_sum {q1 q2 q3 : W} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3) (h1 : 2/5 ≤ rv q1)
    (h1' : rv q1 ≤ 5/2) (h2 : Within (rv q2) (1/2^15)) (h3 : Within (rv q3) (1/2^30)) :
    let r := asif_df_add_f (asif_df_fast2sum q1 q2) q3
    Exp.Pair r.hi r.lo := by
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  dsimp only [asif_df_add_f]
  have s := fast_exact (S := 26/10) f1 f2 (order_words h2 (.inl h1) (by grind))
    (by unfold Within at *; constructor <;> grind) (h2.mono (by grind)) (by grind) (by grind)
  dsimp only at s
  generalize asif_df_fast2sum q1 q2 = s at *
  obtain ⟨sp, se, sn⟩ := s
  have wl : Within (rv s.lo) (1/2^20) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wh : 39/100 ≤ rv s.hi ∧ rv s.hi ≤ 27/10 := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have t := two_near (S := 28/10) sp.hi f3 (by unfold Within; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
  dsimp only at t
  generalize asif_df_2sum s.hi q3 = t at *
  obtain ⟨g1, g2, te, tl⟩ := t
  obtain ⟨c1, c2⟩ := add_near (B := 1/2^18) g2 sp.lo (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by grind)
  generalize fadd t.lo s.lo = c at *
  have wc : Within (rv c) (1/2^16) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wt : 38/100 ≤ rv t.hi := by rw [hu] at *; unfold Within at *; grind
  exact (fast_exact (S := 3) g1 c1 (order_words wc (.inl wt) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)).1

/-- A factor of a small product with a number near 1. -/
theorem of_product {y x B : Rat} (y0 : 9/10 ≤ y) (h : Within (y*x) (9/10*B)) (B0 : 0 ≤ B) : Within x B := by
  have b := Rat.mul_le_mul_of_nonneg_right y0 B0
  have yp : 0 < y := by grind
  constructor <;> apply Rat.le_of_mul_le_mul_left _ yp
  · have := h.1; grind
  · have := h.2; grind

theorem quotient_pair {a b : DF} (p : Exp.Pair a.hi a.lo) (q : Exp.Pair b.hi b.lo) (h1 : 97/100 ≤ rv a.hi)
    (h2 : rv a.hi ≤ 203/100) (h3 : 9/10 ≤ rv b.hi) (h4 : rv b.hi ≤ 21/10) :
    Exp.Pair (asif_df_div a b).hi (asif_df_div a b).lo := by
  obtain ⟨ah, al⟩ := a
  obtain ⟨bh, bl⟩ := b
  dsimp only at *
  have hu : u = 8388609 / 140737488355328 := rfl
  have wx : Within (rv ah) (203/100) := by unfold Within; constructor <;> grind
  have wl : Within (rv al) (203/100/2^24) := by
    have := thin_word p.ratio 1 (B := 203/100) (by rw [Rat.one_mul]; exact wx)
    rwa [Rat.one_mul] at this
  have hy : Within (rv bh) (2^20) := by unfold Within; constructor <;> grind
  have away : 1/2^40 ≤ rv bh ∨ rv bh ≤ -(1/2^40) := .inl (by grind)
  have s := step_near p.hi p.lo q.hi q.lo wx wl (by grind) (by grind) (by grind) (by grind) hy away q.ratio
  dsimp only [asif_df_div]
  dsimp only at s
  generalize fdiv ah bh = q1 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q1 = p1 at *
  generalize asif_df_add ⟨ah, al⟩ ⟨fneg p1.hi, fneg p1.lo⟩ = r1 at *
  obtain ⟨g1, s1, s2, s3, -, s4, s5, -⟩ := s
  have s := step_near (X := 1/2^18) (L := 1/2^40) s1 s2 q.hi q.lo
    (s4.mono (by rw [hu]; grind)) (s5.mono (by rw [hu]; grind)) (by grind) (by grind) (by grind) (by grind)
    hy away q.ratio
  change let q := fdiv r1.hi bh
    let p := asif_df_mul_f ⟨bh, bl⟩ q
    let r := asif_df_add r1 ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv bh*rv q - rv r1.hi) _ ∧ Within (rv bl*rv q) _ ∧
      Within (rv r.hi) _ ∧ Within (rv r.lo) _ ∧ _ at s
  dsimp only at s
  generalize fdiv r1.hi bh = q2 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q2 = p2 at *
  generalize asif_df_add r1 ⟨fneg p2.hi, fneg p2.lo⟩ = r2 at *
  obtain ⟨g2, t1, -, t3, -, t4, -, -⟩ := s
  have r := quot_near (X := 1/2^34) t1 q.hi (t4.mono (by rw [hu]; grind)) hy (by grind) away
  generalize fdiv r2.hi bh = q3 at *
  obtain ⟨g3, n3⟩ := r
  have b1 : 2/5 ≤ rv q1 := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (show 0 ≤ rv bh by grind)
    rw [hu] at *; unfold Within at s3; grind
  have b2 : rv q1 ≤ 5/2 := by
    apply Rat.not_lt.mp
    intro lt
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (show 0 ≤ rv bh by grind)
    rw [hu] at *; unfold Within at s3; grind
  exact digits_sum g1 g2 g3 b1 b2
    (of_product h3 (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind))
    (of_product h3 (by unfold Within at *; constructor <;> grind) (by grind))

/-- **The quotient.** -/
theorem ratio_near {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (d : Exp.Pair (under v k).hi (under v k).lo)
    (size : Within (rv (under v k).hi - 3/2) (6/10)) (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) :
    Exp.Pair (ratio v k).hi (ratio v k).lo ∧ Within ((rv (ratio v k).hi + rv (ratio v k).lo)*
      (rv (under v k).hi + rv (under v k).lo) - (rv v.hi + rv v.lo)) (rv v.hi/2^44) := by
  have e : ratio v k = asif_df_div v (under v k) := rfl
  rw [e]
  have hy : Within (rv (under v k).hi) (2^20) := by unfold Within at *; constructor <;> grind
  have away : 1/2^40 ≤ rv (under v k).hi ∨ rv (under v k).hi ≤ -(1/2^40) := by left; unfold Within at *; grind
  have a := div_near p.hi p.lo d.hi d.lo p.ratio d.ratio (.inl rfl) (by grind) (by grind) hy away
  exact ⟨quotient_pair p d h1 h2 (by unfold Within at size; grind) (by unfold Within at size; grind), a.2.2⟩

end AsIf.Sech
