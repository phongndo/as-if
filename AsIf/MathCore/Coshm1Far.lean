import AsIf.MathCore.Coshm1Main
import AsIf.MathCore.SechNear

/-! The error of `(v - w*2^k)^2`, the step of `as_if_coshm1f_cr` after its two exponentials. -/

namespace AsIf.Coshm1
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

/-- Half of a word. -/
theorem half_word {a : W} (fa : finite a) (lo : 2^30 ≤ (val a).natAbs) :
    finite (fmul 0x3f000000#32 a) ∧ 2*val (fmul 0x3f000000#32 a) = val a := by
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have s2 : 1 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : s = 0 := by omega
    subst this
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le s2
  have e' : m*2^(1+r) = 2*(m*2^r) := by rw [Nat.pow_add]; grind
  rw [e'] at e
  obtain ⟨y, hy⟩ : ∃ y : Int, val a = 2*y := ⟨val a/2, by omega⟩
  have h : finite 0x3f000000#32 ∧ val 0x3f000000#32 = 2^148 := ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨g, v⟩ := mul_exact (y := y) h.1 fa (by rw [h.2, hy]; grind) (fits_of m r (by omega) (by omega) (by omega))
  refine ⟨g, ?_⟩
  change 2*val (mul 0x3f000000#32 a) = _
  omega

/-- The product with a negated word. -/
theorem negated {h w : W} (fh : finite h) (fw : finite w) (g : finite (fmul h w))
    (exact : rv (fmul h w) = rv h*rv w) : finite (fmul (fneg h) w) ∧ rv (fmul (fneg h) w) = -(rv h*rv w) := by
  have e : val h*val w = val (fmul h w)*2^149 := by
    unfold rv at exact
    have : (0:Rat) < 2^149 := by decide +kernel
    have : ((val h*val w : Int) : Rat) = ((val (fmul h w)*2^149 : Int) : Rat) := by push_cast; grind
    exact Rat.intCast_inj.mp this
  obtain ⟨g', v⟩ := mul_exact (a := fneg h) (b := w) (y := val (fneg (fmul h w))) (finite_neg fh) fw
    (by change val (neg h)*_ = val (neg _)*_; rw [neg_val, neg_val, Int.neg_mul, Int.neg_mul, e]) (fits (finite_neg g))
  refine ⟨g', ?_⟩
  rw [← exact, ← rv_neg]
  change rv (mul (fneg h) w) = _
  unfold rv
  rw [v]
  rfl

/-- `2^k` for the exponents that occur here. -/
theorem power_wide {k : W} (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 0) :
    finite (Sech.power k) ∧ val (Sech.power k) = 2^(149 - (-k.toInt).toNat) := by
  have all : ((List.range 71).all fun i => decide ((Sech.power (BitVec.ofInt 32 (-(i:Int)))).toNat % 2^31 < F.inf ∧
      val (Sech.power (BitVec.ofInt 32 (-(i:Int)))) = 2^(149 - i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (-k.toInt).toNat (List.mem_range.mpr (by omega)))
  rwa [show -(((-k.toInt).toNat : Nat) : Int) = k.toInt by omega, BitVec.ofInt_toInt] at h

/-- A pair near 1 times a power of 2. The high word is exact. -/
theorem shift_wide {h l w : W} {n : Nat} (fh : finite h) (fl : finite l) (fs : finite w) (vs : val w = 2^(149-n))
    (n70 : n ≤ 70) (ratio : 2^24*(val l).natAbs ≤ (val h).natAbs) (lo' : 1/4 ≤ rv h) (hi' : rv h ≤ 3)
    {P : Rat} (hP : P*2^n = 1) :
    finite (fmul h w) ∧ finite (fmul l w) ∧ rv (fmul h w) = rv h*P ∧ 0 < P ∧ 1/2^70 ≤ P ∧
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
  have PL : 1/2^70 ≤ P := by
    have : (2:Rat)^n ≤ 2^70 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) n70)
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  -- The high word keeps its significand.
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fh
  have big : 2^147 ≤ (val h).natAbs := by
    have := le_natAbs lo
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have s2 : 71 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^70 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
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
  have hp3 : 1/2^72 ≤ rv h*P ∧ rv h*P ≤ 3 := by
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

/-- **The difference** of the two exponentials. `P` is `2^k`. -/
theorem minus_near {v w : DF} {k : W} (p : Exp.Pair v.hi v.lo) (q : Exp.Pair w.hi w.lo) (k1 : -70 ≤ k.toInt)
    (k2 : k.toInt ≤ 0) (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) (h3 : 97/100 ≤ rv w.hi)
    (h4 : rv w.hi ≤ 203/100) {P : Rat} (hP : P*2^(-k.toInt).toNat = 1) (room : rv w.hi*P ≤ 7/10*rv v.hi) :
    Exp.Pair (minus v w k).hi (minus v w k).lo ∧
      Within (rv (minus v w k).hi + rv (minus v w k).lo - (rv v.hi + rv v.lo - (rv w.hi + rv w.lo)*P))
        (304/100*rv v.hi/2^48) := by
  obtain ⟨fs, vs⟩ := power_wide k1 k2
  obtain ⟨g1, g2, e1, P0, -, n2⟩ := shift_wide q.hi q.lo fs vs (by omega) q.ratio (by grind) (by grind) hP
  have rw_ : rv (Sech.power k) = P := by
    have split : (2:Rat)^149 = 2^(149-(-k.toInt).toNat)*2^(-k.toInt).toNat := by
      have := congrArg (fun n : Nat => (n : Rat)) (Nat.pow_sub_mul_pow 2 (show (-k.toInt).toNat ≤ 149 by omega))
      push_cast at this; exact this.symm
    have a : (0:Rat) < 2^(149-(-k.toInt).toNat) := Rat.pow_pos (by decide)
    have b : (0:Rat) < 2^(-k.toInt).toNat := Rat.pow_pos (by decide)
    unfold rv
    rw [vs]; push_cast
    rw [split]
    grind
  obtain ⟨n1, e3⟩ := negated q.hi fs g1 (by rw [rw_]; exact e1)
  rw [rw_] at e3
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have wv : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have ww : Within (rv w.lo*P) (rv w.hi*P/2^24) := by
    have := thin_word q.ratio 1 (B := rv w.hi) (by rw [Rat.one_mul]; constructor <;> grind)
    rw [Rat.one_mul] at this
    have a := Rat.mul_le_mul_of_nonneg_right this.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right this.2 (Rat.le_of_lt P0)
    constructor <;> grind
  have z0 : 1/2^71 ≤ rv w.hi*P := by
    have big : (2:Rat)^(-k.toInt).toNat ≤ 2^70 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) (show (-k.toInt).toNat ≤ 70 by omega))
      push_cast at this; exact this
    have a := Rat.mul_le_mul_of_nonneg_left big (Rat.le_of_lt P0)
    have b := Rat.mul_nonneg (show 0 ≤ rv w.hi - 97/100 by grind) (Rat.le_of_lt P0)
    grind
  obtain ⟨n3, n4⟩ := mul_near (a := fneg w.lo) (b := Sech.power k) (B := rv w.hi*P/2^24) (finite_neg q.lo) fs
    (by rw [show rv (fneg w.lo) = -rv w.lo from rv_neg _, rw_]; unfold Within at *; constructor <;> grind) (by grind)
  rw [show rv (fneg w.lo) = -rv w.lo from rv_neg _, rw_, show -rv w.lo*P = -(rv w.lo*P) by grind] at n4
  unfold minus
  have whole : (rv w.hi + rv w.lo)*P = rv w.hi*P + rv w.lo*P := by grind
  rw [whole]
  clear whole e1 n2 g1 g2 fs vs hP
  generalize fmul (fneg w.hi) (Sech.power k) = a at *
  generalize fmul (fneg w.lo) (Sech.power k) = b at *
  obtain ⟨vh, vl⟩ := v
  dsimp only at *
  generalize rv w.hi*P = z at *
  generalize rv w.lo*P = y at *
  have wb : Within (rv b) (z*(1001/1000)/2^24) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have r := add_tight (S := rv vh - z) (T := (rv vh + 1001/1000*z)/2^24) p.hi p.lo n1 n3
    (by constructor <;> grind) (by rw [e3]; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by rw [e3]; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by grind) (by grind) (by grind) (by grind)
    (by left; rw [e3]; grind)
  dsimp only at r
  generalize asif_df_add ⟨vh, vl⟩ ⟨a, b⟩ = r at *
  refine ⟨r.1, ?_⟩
  have r := r.2
  rw [e3] at r
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

/-- The two words of a product, in units of a step below every normal number. -/
theorem prod_rv {a b : W} (fa : finite a) (fb : finite b) (hp : finite (fmul a b)) :
    finite (asif_df_2prod a b).lo ∧
      Within (rv (fmul a b) + rv (asif_df_2prod a b).lo - rv a*rv b) (1/2^149) := by
  have r := product_result fa fb hp
  refine ⟨r.low, ?_⟩
  have c := r.closest
  unfold Product.Closest at c
  change Within (rv (EFT.Lane.mul a b) + rv (prodError a b) - _) _
  generalize EFT.Lane.mul a b = p at *
  generalize prodError a b = e at *
  rw [show Product.scale F = 2^149 by decide] at c
  have cast {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  have k : (((2^149 : Nat) : Int) : Rat) = 2^149 := by decide +kernel
  have c1 := cast (show val a*val b - ((2^149 : Nat) : Int)*(val p + val e) ≤ ((2^149 : Nat) : Int) by omega)
  have c2 := cast (show -((2^149 : Nat) : Int) ≤ val a*val b - ((2^149 : Nat) : Int)*(val p + val e) by omega)
  rw [Rat.intCast_neg] at c2
  rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, k] at c1 c2
  unfold rv
  constructor <;> grind

/-- **The square** of a pair. -/
theorem square_near {h l : W} (p : Exp.Pair h l) (h1 : 1/5 ≤ rv h) (h2 : rv h ≤ 3) :
    let r := asif_df_mul ⟨h, l⟩ ⟨h, l⟩
    Exp.Pair r.hi r.lo ∧
      Within (rv r.hi + rv r.lo - (rv h + rv l)*(rv h + rv l)) (603/100*(rv h*rv h)/2^48) := by
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have wl : Within (rv l) (rv h/2^24) := by
    have := thin_word p.ratio 1 (B := rv h) (by rw [Rat.one_mul]; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have wh : Within (rv h) (rv h) := by constructor <;> grind
  have x0 : 1/25 ≤ rv h*rv h := by
    have := Rat.mul_nonneg (show 0 ≤ rv h - 1/5 by grind) (show 0 ≤ rv h + 1/5 by grind); grind
  have x1 : rv h*rv h ≤ 9 := by
    have := Rat.mul_nonneg (show 0 ≤ 3 - rv h by grind) (show 0 ≤ 3 + rv h by grind); grind
  have hl : Within (rv h*rv l) (rv h*rv h/2^24) := by
    have := wh.mul wl
    rwa [show rv h*(rv h/2^24) = rv h*rv h/2^24 by grind] at this
  have ll : Within (rv l*rv l) (rv h*rv h/2^48) := by
    have := wl.mul wl
    rwa [show rv h/2^24*(rv h/2^24) = rv h*rv h/2^48 by grind] at this
  have split : (rv h + rv l)*(rv h + rv l) = rv h*rv h + 2*(rv h*rv l) + rv l*rv l := by grind
  rw [split]
  obtain ⟨g1, n1⟩ := mul_near (B := rv h*rv h) p.hi p.hi (by constructor <;> grind) (by grind)
  obtain ⟨g2, n2⟩ := prod_rv p.hi p.hi g1
  dsimp only [asif_df_mul]
  rw [show (asif_df_2prod h h).hi = fmul h h from rfl]
  generalize (asif_df_2prod h h).lo = e at *
  generalize fmul h h = q at *
  obtain ⟨g3, n3⟩ := fma_near (c := e) (B := 2001/1000*(rv h*rv h)/2^24) p.lo p.hi g2
    (by rw [Rat.mul_comm (rv l), hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  rw [Rat.mul_comm (rv l)] at n3
  generalize fmaf l h e = d at *
  obtain ⟨g4, n4⟩ := fma_near (c := d) (B := 3002/1000*(rv h*rv h)/2^24) p.hi p.lo g3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  generalize fmaf h l d = c at *
  generalize rv h*rv h = X at *
  generalize rv h*rv l = Y at *
  generalize rv l*rv l = Z at *
  have wc : Within (rv c) (1/2^18) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wq : 1/26 ≤ rv q := by rw [hu] at *; unfold Within at *; grind
  have r := fast_exact (S := 10) g1 g4 (order_words wc (.inl wq) (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  generalize asif_df_fast2sum q c = r at *
  refine ⟨r.1, ?_⟩
  rw [r.2.1]
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

end AsIf.Coshm1
