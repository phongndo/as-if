import AsIf.MathCore.AtanMain
import AsIf.MathCore.LogfOdd

/-!
`as_if_log_norm_pdf_f_cr` in integers. The square of the input is exact, the constant has three words, and the
sum is rounded once. Values are in units of `2^-149`.
-/

namespace AsIf.LogNormPdf
open MathCore EFT EFT.Lane Alg Grid Fused
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

set_option exponentiation.threshold 700
set_option maxRecDepth 100000

/-! ### The branches -/

/-- The three words of `log(√(2π))`. -/
def c0 : W := 0x3f6b3f8e#32
def c1 : W := 0x32864beb#32
def c2 : W := 0x2614d253#32

/-- Half of the square of the input. -/
def h0 (a : W) : W := fmul 0x3f000000#32 (asif_df_2prod a a).hi
def h1 (a : W) : W := fmul 0x3f000000#32 (asif_df_2prod a a).lo

/-- Below `2^8`. -/
def near (a : W) : W :=
  let s1 := asif_df_2sum (h0 a) c0
  let s2 := asif_df_2sum (h1 a) c1
  let t1 := asif_df_2sum s1.lo s2.hi
  asif_mc_rto_add3 s1.hi t1.hi (fadd (fadd t1.lo s2.lo) c2)

/-- From `2^8` two words of the constant are enough. -/
def wide (a : W) : W :=
  let low := asif_df_2sum (h1 a) c0
  asif_mc_rto_add3 (h0 a) low.hi (fadd low.lo c1)

/-- From `2^61` the constant only breaks ties, and the square needs scaling. -/
def far (a : W) : W :=
  let m2 := asif_df_2prod (fmul a 0x1f800000#32) (fmul a 0x1f800000#32)
  asif_mc_scale_df_pow2 ⟨asif_mc_rto_add3 m2.hi m2.lo 0x21800000#32, 0#32⟩ 127#32

def outcome (a : W) : W := cond (BitVec.ule 0x5e000000#32 a) (far a) (cond (BitVec.ule 0x43800000#32 a) (wide a) (near a))

attribute [local irreducible] fadd fsub fmul fneg asif_df_2sum asif_df_2prod asif_mc_rto_add3 asif_mc_scale_df_pow2 in
theorem shape (x : W) : as_if_log_norm_pdf_f_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) 0xff800000#32 (cond (BitVec.ult (mag x) 0x39000000#32) 0xbf6b3f8e#32
    (cond (BitVec.ule 0x5fb60000#32 (mag x)) 0xff800000#32 (fneg (outcome (mag x)))))) := by
  have e : fneg (outcome (mag x)) = cond (BitVec.ule 0x5e000000#32 (mag x)) (fneg (far (mag x)))
      (cond (BitVec.ule 0x43800000#32 (mag x)) (fneg (wide (mag x))) (fneg (near (mag x)))) := by
    unfold outcome
    cases BitVec.ule 0x5e000000#32 (mag x) <;> cases BitVec.ule 0x43800000#32 (mag x) <;> simp only [cond_t, cond_f]
  rw [e]
  rfl

variable {x a : W} {b m : Nat}

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_log_norm_pdf_f_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) : as_if_log_norm_pdf_f_cr x = 0xff800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h,
    show BitVec.ult 0x7f800000#32 0x7f800000#32 = false by decide, cond_f,
    show ((0x7f800000#32 : W) == 0x7f800000#32) = true by decide, cond_t]

theorem not_inf (h : x.toNat % 2^31 < 0x7f800000) : BitVec.ult 0x7f800000#32 (mag x) = false ∧
    (mag x == 0x7f800000#32) = false := by
  rw [← mag_toNat] at h
  refine ⟨ult_f (by change _ ≤ 0x7f800000; omega), ?_⟩
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)

theorem eq_tiny (h : x.toNat % 2^31 < 0x39000000) : as_if_log_norm_pdf_f_cr x = 0xbf6b3f8e#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  rw [← mag_toNat] at h
  rw [shape, i, j, ult_t (by change _ < 0x39000000; omega)]
  rfl

theorem eq_huge (lo : 0x5fb60000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_log_norm_pdf_f_cr x = 0xff800000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  rw [← mag_toNat] at lo
  rw [shape, i, j, ult_f (by change 0x39000000 ≤ _; omega), ule_t (by change 0x5fb60000 ≤ _; omega)]
  rfl

theorem eq_outcome (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x5fb60000) :
    as_if_log_norm_pdf_f_cr x = fneg (outcome (mag x)) := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, i, j, ult_f (by change 0x39000000 ≤ _; omega), ule_f (by change _ < 0x5fb60000; omega)]
  simp only [cond_f]

theorem outcome_near (h : a.toNat < 0x43800000) : outcome a = near a := by
  unfold outcome
  rw [ule_f (by change _ < 0x5e000000; omega), ule_f (by change _ < 0x43800000; omega), cond_f, cond_f]
theorem outcome_wide (h : 0x43800000 ≤ a.toNat) (h' : a.toNat < 0x5e000000) : outcome a = wide a := by
  unfold outcome
  rw [ule_f (by change _ < 0x5e000000; omega), ule_t (by change 0x43800000 ≤ _; omega), cond_f, cond_t]
theorem outcome_far (h : 0x5e000000 ≤ a.toNat) : outcome a = far a := by
  unfold outcome
  rw [ule_t (by change 0x5e000000 ≤ _; omega), cond_t]

/-! ### The exact square -/

theorem value_shift {c : Nat} (h : 2^23 ≤ c) (k : Nat) : value F.n (c + k*2^23) = 2^k*value F.n c := by
  rw [value_fields h, value_fields (by omega), show (c + k*2^23) % 2^23 = c % 2^23 by omega,
    show (c + k*2^23)/2^23 - 1 = k + (c/2^23 - 1) by omega, Nat.pow_add]
  generalize 2^k = K
  grind

/-- The exponent field `b` and the significand `m` of a positive word. -/
structure Parts (a : W) (b m : Nat) : Prop where
  fin : finite a
  m1 : 2^23 ≤ m
  m2 : m < 2^24
  val : val a = ((m*2^(b-1) : Nat) : Int)

theorem parts_of (lo : 2^23 ≤ a.toNat) (hi : a.toNat < 0x7f800000) :
    Parts a (a.toNat/2^23) (2^23 + a.toNat%2^23) := by
  refine ⟨by unfold finite; rw [F_sign, F_inf]; omega, by omega, by omega, ?_⟩
  rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_fields lo]

/-- Half of the square, in units of `2^-149`. -/
def half (b m : Nat) : Nat := m^2*2^(2*b-152)

theorem round_scaled (n : Nat) : round F (2^149) (2^149*n) = round F 1 n := by
  have p : 0 < 2^149 := by decide
  apply Nat.le_antisymm
  · exact round_mono F p (by decide) (by omega)
  · exact round_mono F (by decide) p (by omega)

theorem half_bounds (m1 : 2^23 ≤ m) (m2 : m < 2^24) (lo : 100 ≤ b) (hi : b < 190) :
    2^94 ≤ half b m ∧ half b m ≤ 2^274 := by
  have s1 : (2^23)^2 ≤ m^2 := Nat.pow_le_pow_left m1 2
  have s2 : m^2 ≤ (2^24)^2 := Nat.pow_le_pow_left (Nat.le_of_lt m2) 2
  have p1 : 2^48 ≤ 2^(2*b-152) := Nat.pow_le_pow_right (by decide) (by omega)
  have p2 : 2^(2*b-152) ≤ 2^226 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold half
  exact ⟨Nat.le_trans (by decide) (Nat.mul_le_mul s1 p1), Nat.le_trans (Nat.mul_le_mul s2 p2) (by decide)⟩

/-- **The square of the input is exact.** -/
theorem square (p : Parts a b m) (lo : 100 ≤ b) (hi : b < 190) :
    Pair ((2*half b m : Nat) : Int) (asif_df_2prod a a) := by
  have hb := (half_bounds p.m1 p.m2 lo hi).2
  have e : val a * val a = ((2^149*(2*half b m) : Nat) : Int) := by
    rw [p.val, ← Int.natCast_mul]
    refine congrArg (Nat.cast (R := Int)) ?_
    unfold half
    rw [show 2^149*(2*(m^2*2^(2*b-152))) = m*m*2^(149+1+(2*b-152)) by
      rw [Nat.pow_add 2 (149+1), Nat.pow_add 2 149, Nat.pow_two]; generalize 2^(2*b-152) = G; generalize 2^149 = T; grind,
      show 149+1+(2*b-152) = (b-1)+(b-1) by omega, Nat.pow_add]
    generalize 2^(b-1) = G; grind
  have sc : Product.scale F = 2^149 := by decide
  have rd : round F (Product.scale F) (val a * val a).natAbs = round F 1 (2*half b m) := by
    rw [e, Int.natAbs_natCast, sc, round_scaled]
  have safe : round F 1 (2*half b m) < F.inf := by
    have n := no_overflow_small (x := ((2*half b m : Nat) : Int)) (by rw [Int.natAbs_natCast]; omega)
    unfold Overflow at n
    rw [Int.natAbs_natCast] at n
    have := (round_correct F (show 0 < 1 by decide) (2*half b m)).1
    omega
  have fp : finite (fmul a a) := (mul_result p.fin p.fin).iff.mpr (by rw [rd]; exact safe)
  have r := product_result p.fin p.fin fp
  have ex := r.exact.mpr ⟨((2*half b m : Nat) : Int), by rw [e, sc, Int.natCast_mul]⟩
  refine ⟨fp, r.low, ?_, ?_⟩
  · rw [e, sc, Int.natCast_mul] at ex
    exact (Int.eq_of_mul_eq_mul_left (by decide) ex).symm
  · obtain ⟨-, mag, pos, -⟩ := r.product
    rw [rd] at mag
    refine ⟨by rw [Int.natAbs_natCast]; exact safe, by rw [Int.natAbs_natCast]; exact mag, fun _ => pos (by rw [e]; omega), ?_⟩
    intro h
    have := (half_bounds p.m1 p.m2 lo hi).1
    omega

/-- Halving a multiple of `2^24` is exact. -/
theorem halve {w : W} (fw : finite w) {z : Int} (d : val w = 2^24*z) :
    finite (fmul 0x3f000000#32 w) ∧ 2*val (fmul 0x3f000000#32 w) = val w := by
  have f : finite (0x3f000000#32 : W) ∧ val 0x3f000000#32 = 2^148 := by unfold finite; decide +kernel
  have lt : w.toNat % 2^31 < 0x7f800000 := by have := fw; unfold finite at this; rwa [F_sign, F_inf] at this
  have c := (val_code w).1
  have fit : Fits F (2^23*z) := by
    rcases Nat.lt_or_ge (w.toNat % 2^31) (2^24) with s | s
    · rw [value_low (by omega)] at c
      have : z = 0 := by omega
      rw [this]; exact Fits.zero F
    · refine ⟨w.toNat % 2^31 - 2^23, by rw [F_inf]; omega, ?_⟩
      have v := value_shift (show 2^23 ≤ w.toNat % 2^31 - 2^23 by omega) 1
      rw [show w.toNat % 2^31 - 2^23 + 1*2^23 = w.toNat % 2^31 by omega] at v
      omega
  obtain ⟨g, v⟩ := mul_exact f.1 fw (y := 2^23*z) (by rw [f.2, d]; omega) fit
  refine ⟨g, ?_⟩
  change 2*val (mul _ w) = _
  rw [v, d]; omega

/-- The halves of the two words. -/
structure Halves (a : W) (V : Nat) : Prop where
  f0 : finite (h0 a)
  f1 : finite (h1 a)
  sum : val (h0 a) + val (h1 a) = V
  small : 2^24*(val (h1 a)).natAbs ≤ (val (h0 a)).natAbs

theorem halves (p : Parts a b m) (lo : 100 ≤ b) (hi : b < 190) : Halves a (half b m) := by
  have q := square p lo hi
  have big := (half_bounds p.m1 p.m2 lo hi).1
  have small := q.small
  have sum := q.sum
  have fh := q.hi
  have fl := q.lo
  -- Both words are multiples of `2^24`.
  obtain ⟨n, s, e, n24, -, -⟩ := mantissa fh
  have s24 : 24 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 24 by omega)
    have := Nat.mul_le_mul (Nat.le_of_lt n24) p
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le s24
  have d1 : ∃ z, val (asif_df_2prod a a).hi = 2^24*z := by
    rw [Nat.pow_add] at e
    have e' : n*(2^24*2^k) = 2^24*(n*2^k) := by generalize 2^k = K; grind
    rw [e'] at e
    rcases Int.natAbs_eq (val (asif_df_2prod a a).hi) with c | c
    · exact ⟨(n*2^k : Nat), by omega⟩
    · exact ⟨-(n*2^k : Nat), by omega⟩
  obtain ⟨z, hz⟩ := d1
  have d2 : ∃ y : Nat, 2*half b m = 2^24*y := by
    unfold half
    refine ⟨2*(m^2*2^(2*b-176)), ?_⟩
    rw [show 2*b-152 = 24+(2*b-176) by omega, Nat.pow_add]
    generalize 2^(2*b-176) = K; generalize m^2 = M; grind
  obtain ⟨y, hy⟩ := d2
  obtain ⟨g0, v0⟩ := halve fh hz
  obtain ⟨g1, v1⟩ := halve fl (z := y - z) (by omega)
  refine ⟨g0, g1, ?_, ?_⟩
  · change val (fmul _ _) + val (fmul _ _) = _; omega
  · change 2^24*(val (fmul _ _)).natAbs ≤ (val (fmul _ _)).natAbs; omega

/-! ### One rounding of three words -/

/-- `LogTools.rto_sum` without a bound for the first word. -/
theorem rto_wide {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c)
    (small : 32*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs) (a0 : val a ≠ 0)
    (lim : (val b).natAbs + (val c).natAbs ≤ 2^270) :
    let S := val a + val b + val c
    S ≠ 0 ∧ (asif_mc_rto_add3 a b c).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      round F 1 S.natAbs ≤ 0x7f800000 := by
  have fs := fadd_finite fb fc (by omega)
  have er := rn_error (fadd_rn fb fc fs)
  have fv : finite (fsub (fadd b c) b) := by
    have := fadd_finite fs (finite_neg fb) (by rw [neg_val]; omega)
    exact this
  have ad := pair_2sum fb fc fs fv
  have rn := ad.near
  have ex := ad.sum
  rw [LogTools.rto_odded]
  generalize asif_df_2sum b c = t at *
  have f1 := ad.hi
  have f2 := ad.lo
  have best := rn.best (Fits.zero F)
  rw [show val a + val b + val c = val a + (val b + val c) by omega]
  have xs : 32*(val b + val c).natAbs ≤ (val a).natAbs :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _)) small
  clear small lim
  generalize val b + val c = X at *
  have fin (u : W) (fu : finite u) (ne : val a + val u ≠ 0)
      (same : round F 1 (val a + X).natAbs = round F 1 (val a + val u).natAbs)
      (sign : val a + X < 0 ↔ val a + val u < 0) :
      (fadd a u).toNat = round F 1 (val a + X).natAbs + (if val a + X < 0 then 2^31 else 0) ∧
        round F 1 (val a + X).natAbs ≤ 0x7f800000 := by
    have := LogTools.sum_code fa fu ne
    rw [same]
    by_cases s : val a + X < 0
    · rw [ite_eq_left s]; rwa [ite_eq_left (sign.mp s)] at this
    · rw [ite_eq_right s]; rwa [ite_eq_right (mt sign.mpr s)] at this
  refine ⟨by omega, ?_⟩
  by_cases e0 : val t.lo = 0
  · have : LogTools.odded t.hi t.lo = t.hi := by
      unfold LogTools.odded
      rw [LogTools.feq_zero f2, decide_eq_true e0]; rfl
    rw [this]
    have : val t.hi = X := by omega
    exact fin _ f1 (by omega) (by rw [this]) (by rw [this])
  obtain ⟨fu, j, k, x1, x2, u1, u2, small', low⟩ := LogTools.odded_sound f1 f2 rn ex e0
  generalize LogTools.odded t.hi t.lo = u at *
  have big : 2^27*2^j ≤ (val a).natAbs := by omega
  have S0 : 0 < 2^j := Nat.pow_pos (by decide)
  -- The large word is a multiple of `2^(j+1)`.
  obtain ⟨l, hl⟩ : ∃ l, (val a).natAbs = 2*2^j*l := by
    obtain ⟨m, s, e, m24, -, -⟩ := mantissa fa
    have : j+1 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ j by omega)
      have := Nat.mul_le_mul (Nat.le_of_lt m24) p
      omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le this
    refine ⟨m*2^r, ?_⟩
    rw [e, Nat.pow_add, Nat.pow_succ]
    generalize 2^j = S; generalize 2^r = R; grind
  have vu : (val u).natAbs ≤ 2^26*2^j := by omega
  refine fin u fu (by omega) ?_ (by omega)
  by_cases s : 0 < val a
  · have := LogTools.round_sticky (X := X) (Y := val u) big hl rfl x1 x2 u1 u2 (by omega)
    rwa [Int.natAbs_of_nonneg (Int.le_of_lt s)] at this
  · have n : 2*((2^j : Nat) : Int)*(-(k+1)) = -(2*((2^j : Nat) : Int)*k) - 2*(2^j : Nat) := by grind
    have := LogTools.round_sticky (X := -X) (Y := -val u) (k := -(k+1)) big hl rfl (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show ((val a).natAbs : Int) = -val a by omega] at this
    rwa [show -val a + -X = -(val a + X) by omega, show -val a + -val u = -(val a + val u) by omega,
      Int.natAbs_neg, Int.natAbs_neg] at this

/-! ### The rounded sums -/

/-- The low word of a pair, or an error of a rounding, for a bounded sum. -/
theorem low_bound {h l x : Int} {B : Nat} (sum : h + l = x) (small : 2^24*l.natAbs ≤ h.natAbs) (hx : x.natAbs ≤ B) :
    (2^24-1)*l.natAbs ≤ B ∧ h.natAbs ≤ B + l.natAbs := by omega

/-- `log(√(2π))` in units of `2^-149`. -/
def KI : Nat := 655776450627484135961167063993701444286543377

/-- The error of three words is at most `(7*V + X)/2^72`. -/
def X : Nat := 2^150 + 2^149 + 2^146

theorem near_chain {V v s1 s2 s2h t r e1 e2 : Nat} (h1 : (2^24-1)*v ≤ V)
    (h2 : (2^24-1)*s1 ≤ V + v + 655776439470562513382680362366909977838223360)
    (h3 : (2^24-1)*s2 ≤ v + 11156921254114106073987472556644368384)
    (h4 : s2h ≤ v + 11156921254114106073987472556644368384 + s2) (h5 : (2^24-1)*t ≤ s1 + s2h)
    (h6 : (2^24-1)*e1 ≤ t + s2) (h7 : r ≤ t + s2 + e1) (h8 : (2^24-1)*e2 ≤ r + 368464382656769763828069040128) :
    2^72*(e1 + e2) ≤ 7*V + X := by
  have a1 : (2^24-1)*((2^24-1)*s1) ≤ 2^24*V + (2^24-1)*655776439470562513382680362366909977838223360 := by omega
  have a2 : (2^24-1)*((2^24-1)*s2) ≤ V + (2^24-1)*11156921254114106073987472556644368384 := by omega
  have a3 : (2^24-1)*((2^24-1)*s2h) ≤ 2^24*V + 2^24*(2^24-1)*11156921254114106073987472556644368384 := by omega
  have a4 : (2^24-1)*((2^24-1)*((2^24-1)*t)) ≤ 2^25*V + ((2^24-1)*655776439470562513382680362366909977838223360 +
    2^24*(2^24-1)*11156921254114106073987472556644368384) := by omega
  clear h1 h2 h3 h4 h5
  unfold X
  omega

theorem codes : (val c0).natAbs = 655776439470562513382680362366909977838223360 ∧
    (val c1).natAbs = 11156921254114106073987472556644368384 ∧ (val c2).natAbs = 368464382656769763828069040128 ∧
    0 < val c0 ∧ 0 < val c1 ∧ 0 < val c2 := by decide +kernel

theorem finite_codes : finite c0 ∧ finite c1 ∧ finite c2 := by unfold finite; decide +kernel

/-- `TwoSum` for operands far from an overflow. -/
theorem two {u v : W} (fu : finite u) (fv : finite v) (h : (val u).natAbs + (val v).natAbs ≤ 2^273) :
    Pair (val u + val v) (asif_df_2sum u v) := by
  have fs := fadd_finite fu fv (by omega)
  have er := rn_error (fadd_rn fu fv fs)
  have fv' : finite (fadd (fadd u v) (fneg u)) := fadd_finite fs (finite_neg fu) (by
    rw [show val (fneg u) = -val u from neg_val u]; omega)
  exact pair_2sum fu fv fs fv'

theorem code_vals : val c0 = 655776439470562513382680362366909977838223360 ∧
    val c1 = 11156921254114106073987472556644368384 ∧ val c2 = 368464382656769763828069040128 := by decide +kernel

/-- `low_bound` for the exact sum of two words. -/
theorem pair_bound {u v : Int} {s : DF} (q : Pair (u + v) s) {A B : Nat} (hu : u.natAbs ≤ A) (hv : v.natAbs ≤ B) :
    (2^24-1)*(val s.lo).natAbs ≤ A + B ∧ (val s.hi).natAbs ≤ A + B + (val s.lo).natAbs :=
  low_bound q.sum q.small (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hu hv))

/-- `low_bound` for one rounded addition. -/
theorem add_bound {u v w : W} (fu : finite u) (fv : finite v) (h : (val u).natAbs + (val v).natAbs ≤ 2^276)
    (hw : fadd u v = w) : finite w ∧ (2^24-1)*(val u + val v - val w).natAbs ≤ (val u).natAbs + (val v).natAbs ∧
      (val w).natAbs ≤ (val u).natAbs + (val v).natAbs + (val u + val v - val w).natAbs := by
  have t := Int.natAbs_add_le (val u) (val v)
  have g := fadd_finite fu fv (Nat.le_trans t h)
  have r := rn_error (fadd_rn fu fv g)
  subst hw
  exact ⟨g, low_bound (x := val u + val v) (by omega) r t⟩

/-- A number between the bounds of its absolute value. -/
theorem abs_ends (z : Int) : z ≤ z.natAbs ∧ -z ≤ z.natAbs := by omega

/-- **Below `2^8`** three words are close to the exact sum, and it is rounded once. -/
theorem near_sum {V : Nat} (h : Halves a V) (top : V ≤ 2^165) : ∃ S : Nat, (near a).toNat = round F 1 S ∧
    2^72*((S:Int) - (V + (val c0 + val c1 + val c2))).natAbs ≤ 7*V + X := by
  obtain ⟨f0, f1, sum, small⟩ := h
  obtain ⟨g0, g1, g2⟩ := finite_codes
  obtain ⟨n0, n1, n2, -, -, -⟩ := codes
  obtain ⟨z0, z1, z2⟩ := code_vals
  unfold near
  dsimp only
  generalize h0 a = u at *
  generalize h1 a = v at *
  obtain ⟨b1, b2⟩ := low_bound sum small (B := V) (Nat.le_of_eq (Int.natAbs_natCast V))
  have q1 := two f0 g0 (by omega)
  have q2 := two f1 g1 (by omega)
  generalize asif_df_2sum u c0 = s1 at *
  generalize asif_df_2sum v c1 = s2 at *
  obtain ⟨b3, b4⟩ := pair_bound q1 b2 (Nat.le_of_eq n0)
  obtain ⟨b5, b6⟩ := pair_bound q2 (Nat.le_refl _) (Nat.le_of_eq n1)
  have q3 := two q1.lo q2.hi (by omega)
  generalize asif_df_2sum s1.lo s2.hi = t1 at *
  obtain ⟨b7, b8⟩ := pair_bound q3 (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨g3, b9, b10⟩ := add_bound q3.lo q2.lo (by omega) rfl
  generalize fadd t1.lo s2.lo = r at *
  obtain ⟨g4, b11, b12⟩ := add_bound g3 g2 (by omega) rfl
  generalize fadd r c2 = w at *
  have e1 := q1.sum
  have e2 := q2.sum
  have e3 := q3.sum
  have k1 := (abs_ends (val v)).1
  have k2 := (abs_ends (val s1.lo)).1
  have k3 := (abs_ends (val s1.hi)).1
  have k4 := (abs_ends (val t1.hi)).2
  have k5 := (abs_ends (val w)).2
  rw [n2] at b11 b12
  have chain := near_chain b1 b3 b5 b6 b7 b9 b10 b11
  have lower1 : (V:Int) + 2^148 ≤ 2*val s1.hi := by clear chain b4 b5 b6 b7 b8 b9 b10 b11 b12; omega
  have lower2 : 2^10*((val t1.hi).natAbs + (val w).natAbs) ≤ V + 2^148 := by clear chain lower1; omega
  clear b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 n0 n1 n2 small
  have pos : 0 < val s1.hi + val t1.hi + val w := by omega
  have t := rto_wide (a := s1.hi) (b := t1.hi) (c := w) q1.hi q3.hi g4 (by omega) (by omega) (by omega)
  dsimp only at t
  refine ⟨(val s1.hi + val t1.hi + val w).natAbs, ?_, ?_⟩
  · rw [t.2.1, ite_eq_right (by omega), Nat.add_zero]
  · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) chain
    clear chain t lower1 lower2 k1 k2 k3 k4 k5
    have d : ((val s1.hi + val t1.hi + val w).natAbs : Int) - (V + (val c0 + val c1 + val c2)) =
        -((val t1.lo + val s2.lo - val r) + (val r + val c2 - val w)) := by
      rw [Int.natAbs_of_nonneg (Int.le_of_lt pos)]; clear pos; omega
    rw [d, Int.natAbs_neg]
    exact Int.natAbs_add_le _ _

/-- **From `2^8`** two words of the constant are close enough. -/
theorem wide_sum {V : Nat} (h : Halves a V) (low : 2^163 ≤ V) (top : V ≤ 2^272) : ∃ S : Nat,
    (wide a).toNat = round F 1 S ∧ 2^70*((S:Int) - (V + (val c0 + val c1))).natAbs ≤ V + 2^172 ∧
    ((S:Int) - (V + (val c0 + val c1))).natAbs ≤ 2^126 := by
  obtain ⟨f0, f1, sum, small⟩ := h
  obtain ⟨g0, g1, g2⟩ := finite_codes
  obtain ⟨n0, n1, -, -, -, -⟩ := codes
  unfold wide
  dsimp only
  generalize h0 a = u at *
  generalize h1 a = v at *
  obtain ⟨b1, b2⟩ := low_bound sum small (B := V) (Nat.le_of_eq (Int.natAbs_natCast V))
  have q1 := two f1 g0 (by omega)
  have best := q1.near.best (fits f1)
  generalize asif_df_2sum v c0 = l at *
  obtain ⟨b3, b4⟩ := pair_bound q1 (Nat.le_refl _) (Nat.le_of_eq n0)
  have e1 := q1.sum
  have cap : (val l.lo).natAbs ≤ 655776439470562513382680362366909977838223360 := by
    rw [show val v + val c0 - val l.hi = val l.lo by clear best; omega, show val v + val c0 - val v = val c0 by
      clear best; omega, n0] at best
    exact best
  clear best
  obtain ⟨g3, b5, b6⟩ := add_bound q1.lo g1 (by omega) rfl
  generalize fadd l.lo c1 = w at *
  rw [n1] at b5 b6
  have k1 := (abs_ends (val v)).1
  have k3 := (abs_ends (val u)).1
  have k4 := (abs_ends (val l.hi)).2
  have k5 := (abs_ends (val w)).2
  have lower1 : (V:Int) ≤ 2*val u := by clear b3 b4 b5 b6 cap; omega
  have lower2 : 2^10*((val l.hi).natAbs + (val w).natAbs) ≤ V := by clear lower1; omega
  have err : 2^70*(val l.lo + val c1 - val w).natAbs ≤ V + 2^172 ∧ (val l.lo + val c1 - val w).natAbs ≤ 2^126 := by
    clear lower1 lower2; constructor <;> omega
  clear b1 b2 b3 b4 b5 b6 n0 n1 cap small
  have pos : 0 < val u + val l.hi + val w := by omega
  have t := rto_wide (a := u) (b := l.hi) (c := w) f0 q1.hi g3 (by omega) (by omega) (by omega)
  dsimp only at t
  refine ⟨(val u + val l.hi + val w).natAbs, ?_, ?_⟩
  · rw [t.2.1, ite_eq_right (by omega), Nat.add_zero]
  · have d : ((val u + val l.hi + val w).natAbs : Int) - (V + (val c0 + val c1)) = -(val l.lo + val c1 - val w) := by
      rw [Int.natAbs_of_nonneg (Int.le_of_lt pos)]; clear pos t lower1 lower2 k1 k3 k4 k5 err; omega
    rw [d, Int.natAbs_neg]
    exact err

/-! ### Scaling -/

/-- Rounding commutes with a scaling up, also when the result overflows. -/
theorem round_up {V k : Nat} (big : 2^23 < round F 1 V) :
    round F 1 (value F.n (round F 1 V)*2^k) = round F 1 (V*2^k) := by
  have one : 0 < 1 := by decide
  have cV := round_correct F one V
  generalize hc : round F 1 V = c at *
  have K : 0 < 2^k := Nat.pow_pos (by decide)
  have exact : round F 1 (value F.n c) = c := by
    have := round_exact F one cV.1; rwa [Nat.one_mul] at this
  have cE := round_correct F one (value F.n c)
  rw [exact] at cE
  -- Every comparison with a midpoint has the same result.
  have same (i : Nat) (hi : i < F.inf) :
      Above (1*value F.n i) (1*value F.n (i+1)) i (value F.n c*2^k) ↔ Above (1*value F.n i) (1*value F.n (i+1)) i (V*2^k) := by
    unfold Above
    rw [Nat.one_mul, Nat.one_mul]
    rcases Nat.lt_or_ge i (2^23 + k*2^23) with low | high
    · have a1 := (cV.2 (2^23) (by rw [F_inf] at *; omega)).mp big
      have a2 := (cE.2 (2^23) (by rw [F_inf] at *; omega)).mp big
      unfold Above at a1 a2
      rw [Nat.one_mul, Nat.one_mul] at a1 a2
      have s := value_strict (show 2^23 < 2^23+1 by decide)
      have v1 := value_strict (show i < i+1 by omega)
      have v2 := value_le.mpr (show i+1 ≤ 2^23 + k*2^23 by omega)
      rw [value_shift (by decide)] at v2
      have w1 := Nat.mul_lt_mul_of_pos_left (show value F.n (2^23) < V by omega) K
      have w2 := Nat.mul_lt_mul_of_pos_left (show value F.n (2^23) < value F.n c by omega) K
      rw [Nat.mul_comm (value F.n c), Nat.mul_comm V]
      generalize 2^k*value F.n (2^23) = A at *
      generalize 2^k*value F.n c = B at *
      generalize 2^k*V = C at *
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + k*2^23 := ⟨i - k*2^23, by omega⟩
      have hj : j < F.inf := by omega
      have b1 := cV.2 j hj
      have b2 := cE.2 j hj
      unfold Above at b1 b2
      rw [Nat.one_mul, Nat.one_mul] at b1 b2
      rw [show j + k*2^23 + 1 = j+1 + k*2^23 by omega, value_shift (by omega), value_shift (by omega),
        show (j + k*2^23) % 2 = j % 2 by omega]
      have scale (z : Nat) : (2^k*value F.n j + 2^k*value F.n (j+1) < 2*(z*2^k) ↔ value F.n j + value F.n (j+1) < 2*z) ∧
          (2^k*value F.n j + 2^k*value F.n (j+1) = 2*(z*2^k) ↔ value F.n j + value F.n (j+1) = 2*z) := by
        rw [← Nat.mul_add, show 2*(z*2^k) = 2^k*(2*z) by generalize 2^k = K; grind]
        exact ⟨Nat.mul_lt_mul_left K, Nat.mul_right_inj (by omega)⟩
      rw [(scale _).1, (scale _).2, (scale _).1, (scale _).2, ← b1, ← b2]
  have c1 := round_correct F one (value F.n c*2^k)
  have c2 := round_correct F one (V*2^k)
  generalize round F 1 (value F.n c*2^k) = x at *
  generalize round F 1 (V*2^k) = y at *
  rcases Nat.lt_trichotomy x y with lt | eq | gt
  · have := (c1.2 x (by omega)).mpr ((same x (by omega)).mpr ((c2.2 x (by omega)).mp lt)); omega
  · exact eq
  · have := (c2.2 y (by omega)).mpr ((same y (by omega)).mp ((c1.2 y (by omega)).mp gt)); omega

/-- **From `2^61`** the sum has a small positive term instead of the constant. -/
theorem far_sum (p : Parts a b m) (code : a.toNat = b*2^23 + (m - 2^23)) (lo : 188 ≤ b) (hi : b ≤ 191) :
    (far a).toNat = round F 1 (half b m + 2^216) := by
  have fw : finite (0x1f800000#32 : W) ∧ val 0x1f800000#32 = 2^85 := by unfold finite; decide +kernel
  have ft : finite (0x21800000#32 : W) ∧ val 0x21800000#32 = 2^89 := by unfold finite; decide +kernel
  have m1 := p.m1
  have m2 := p.m2
  -- The scaled input.
  obtain ⟨fs, vs⟩ := mul_exact p.fin fw.1 (y := ((m*2^(b-64-1) : Nat) : Int)) (by
      rw [fw.2, p.val, show b-1 = 64+(b-64-1) by omega, Nat.pow_add]
      generalize 2^(b-64-1) = G
      rw [show m*(2^64*G) = 2^64*(m*G) by grind]
      generalize m*G = H; omega)
    ⟨a.toNat - 64*2^23, by rw [F_inf]; omega, by
      rw [Int.natAbs_natCast, value_fields (by omega), show (a.toNat - 64*2^23) % 2^23 = m - 2^23 by omega,
        show (a.toNat - 64*2^23)/2^23 = b-64 by omega, show 2^23 + (m - 2^23) = m by omega]⟩
  have ps : Parts (fmul a 0x1f800000#32) (b-64) m := ⟨fs, m1, m2, vs⟩
  have sq := square ps (by omega) (by omega)
  have size : 2^143 ≤ 2*half (b-64) m ∧ 2*half (b-64) m ≤ 2^151 := by
    have s1 : (2^23)^2 ≤ m^2 := Nat.pow_le_pow_left m1 2
    have s2 : m^2 ≤ (2^24)^2 := Nat.pow_le_pow_left (Nat.le_of_lt m2) 2
    have p1 : 2^96 ≤ 2^(2*(b-64)-152) := Nat.pow_le_pow_right (by decide) (by omega)
    have p2 : 2^(2*(b-64)-152) ≤ 2^102 := Nat.pow_le_pow_right (by decide) (by omega)
    have t1 := Nat.mul_le_mul s1 p1
    have t2 := Nat.mul_le_mul s2 p2
    unfold half
    generalize m^2*2^(2*(b-64)-152) = H at *
    omega
  have shift : 2*half (b-64) m*2^127 = half b m := by
    unfold half
    rw [show 2*b-152 = 1+127+(2*(b-64)-152) by omega, Nat.pow_add 2 (1+127)]
    generalize 2^(2*(b-64)-152) = G; generalize m^2 = M
    rw [show 2^(1+127) = 2*2^127 by decide]; generalize 2^127 = T; grind
  unfold far
  dsimp only
  generalize asif_df_2prod (fmul a 0x1f800000#32) (fmul a 0x1f800000#32) = m2 at *
  generalize 2*half (b-64) m = V at *
  have small := sq.small
  have sum := sq.sum
  have t := rto_wide (a := m2.hi) (b := m2.lo) (c := 0x21800000#32) sq.hi sq.lo ft.1 (by rw [ft.2]; omega) (by omega)
    (by rw [ft.2]; omega)
  dsimp only at t
  have total : val m2.hi + val m2.lo + val 0x21800000#32 = ((V + 2^89 : Nat) : Int) := by rw [ft.2]; omega
  rw [total] at t
  obtain ⟨-, r, -⟩ := t
  rw [Int.natAbs_natCast, ite_eq_right (by omega)] at r
  have r := r.trans (Nat.add_zero _)
  generalize asif_mc_rto_add3 m2.hi m2.lo 0x21800000#32 = y at *
  -- The rounded sum is an ordinary number.
  have lo' : 121*2^23 ≤ y.toNat := by
    have := round_mono F (d := 1) (e := 1) (a := 1*value F.n (121*2^23)) (b := V + 2^89) (by decide) (by decide)
      (by rw [show value F.n (121*2^23) = 2^143 by decide +kernel]; omega)
    rw [round_exact F (by decide) (by decide)] at this
    omega
  have hi' : y.toNat ≤ 130*2^23 := by
    have := round_mono F (d := 1) (e := 1) (a := V + 2^89) (b := 1*value F.n (130*2^23)) (by decide) (by decide)
      (by
          rw [show value F.n (130*2^23) = 2^152 by decide +kernel]
          simp only [Nat.one_mul]
          exact Nat.le_trans (Nat.add_le_add_right size.2 _) (by decide))
    rw [round_exact F (by decide) (by decide)] at this
    omega
  have fy : finite y := by unfold finite; rw [F_sign, F_inf]; omega
  have fz : finite (0#32 : W) ∧ val 0#32 = 0 := by unfold finite; decide +kernel
  have id : fadd y 0#32 = y := by
    have e := fadd_exact fy fz.1 (by rw [fz.2, Int.add_zero]; exact fits fy)
    have c := LogTools.sum_code fy fz.1 (by
      have := (val_code y).2.1 (by omega)
      have := (val_code y).1
      rw [Nat.mod_eq_of_lt (by omega)] at this
      have := value_strict (show 0 < y.toNat by omega)
      rw [fz.2]; omega)
    rw [fz.2, Int.add_zero] at c
    have v := val_code y
    rw [Nat.mod_eq_of_lt (by omega)] at v
    have nn := v.2.1 (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [c.1, v.1, ite_eq_right (by omega), Nat.add_zero]
    have := round_exact F (show 0 < 1 by decide) (show y.toNat ≤ F.inf by rw [F_inf]; omega)
    rwa [Nat.one_mul] at this
  rw [scale_spec (p := 127) (q := 0) fy fz.1 id (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by decide) (by decide) (by decide), fz.2, Int.add_zero,
    show y.toNat/2^31 = 0 by omega, Nat.zero_mul, Nat.zero_add, Nat.pow_zero, (val_code y).1,
    Nat.mod_eq_of_lt (by omega), r, round_up (by rw [← r]; omega), Nat.add_mul, shift, ← Nat.pow_add]

/-! ### No midpoint is near -/

/-- No midpoint is between `A` and `A+H`. -/
def Clear (A H : Nat) : Prop := ∀ i, mid i ≤ 2*A ∨ 2*(A+H) ≤ mid i

/-- Between two multiples of `2^g` there is no midpoint of large numbers. -/
theorem clear_grid {n g : Nat} (h : 2^24 ≤ n) : Clear (n*2^g) (2^g) := by
  intro i
  obtain ⟨M, E, e, m24, -, -⟩ := mid_spec i
  rcases Nat.lt_or_ge g E with lt | ge
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
    have : mid i = 2*((2*M+1)*2^k*2^g) := by
      rw [e, show g+k+1 = 1+k+g by omega, Nat.pow_add, Nat.pow_add]
      generalize 2^k = K; generalize 2^g = G; grind
    rw [this]
    generalize (2*M+1)*2^k = t
    rcases Nat.lt_or_ge n t with l | l
    · right
      have := Nat.mul_le_mul_right (2^g) l
      rw [Nat.succ_mul] at this
      omega
    · left; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ l)
  · left
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) ge
    have q := Nat.mul_le_mul (show 2*M+1 ≤ 2^25 by omega) p
    have r := Nat.mul_le_mul_right (2^g) h
    rw [e]
    generalize (2*M+1)*2^E = L at *
    generalize 2^g = G at *
    omega

/-- Between odd multiples of `2^124` there is no midpoint of the numbers from 1/2 to 1. -/
theorem clear_half {n : Nat} (lo : 2^24 ≤ 2*n+1) (hi : 2*n+3 ≤ 2^25) : Clear ((2*n+1)*2^124) (2^125) := by
  intro i
  obtain ⟨M, E, e, m24, -, big⟩ := mid_spec i
  rw [e]
  rcases Nat.lt_trichotomy E 125 with lt | rfl | gt
  · left
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show E ≤ 124 by omega)
    have q := Nat.mul_le_mul (show 2*M+1 ≤ 2^25 by omega) p
    omega
  · omega
  · right
    have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 126 ≤ E by omega)
    have q := Nat.mul_le_mul (show 2^24 ≤ 2*M+1 by omega) p
    refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq (show 2^25*2^125 = 2^24*2^126 by decide)) q)
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right (2^125) hi)
    rw [show 2^125 = 2*2^124 by decide]; generalize 2^124 = T; grind

/-- The error of the result before its rounding, with the errors of the constants. -/
def err (b : Nat) : Nat := bif Nat.blt b 135 then (7*2^(2*b-104) + X)/2^72 + 1 + 2^71 + 2^69
  else Nat.min (2^(2*b-174) + 2^102) (2^126) + 2^99 + 2^69

/-- **The constant is not close to a multiple of `2^(2b-152)`**, which divides the square and the midpoints. -/
def spaced (b : Nat) : Bool := Nat.blt (err b) (KI % 2^(2*b-152)) && Nat.blt (KI % 2^(2*b-152) + err b) (2^(2*b-152))

theorem all_spaced : (List.range 72).all (fun i => spaced (116+i)) = true := by decide +kernel

theorem words : ((val c0 + val c1 + val c2) - (KI:Int)).natAbs ≤ 2^71 ∧ ((val c0 + val c1) - (KI:Int)).natAbs ≤ 2^99 := by
  decide +kernel

/-- What the last step needs: the rounded number and the exact result lie between the same midpoints. -/
structure Placed (y : W) (T : Nat) (S A H : Nat) : Prop where
  code : y.toNat = round F 1 S
  clear : Clear A H
  s1 : A < S
  s2 : S < A + H
  t1 : A + 2^69 < T
  t2 : T + 2^69 < A + H

/-- The square is large and a multiple of `2^(2b-152)`. -/
theorem placed_grid {y : W} {S : Nat} (code : y.toNat = round F 1 S) (m1 : 2^23 ≤ m) {e : Nat} (hb : b < 188)
    (hb' : 116 ≤ b) (near : ((S:Int) - (half b m + KI : Nat)).natAbs + 2^69 ≤ e) (he : e ≤ err b) :
    ∃ S A H, Placed y (half b m + KI) S A H := by
  have sp := List.all_eq_true.mp all_spaced (b-116) (List.mem_range.mpr (by omega))
  rw [show 116 + (b-116) = b by omega] at sp
  unfold spaced at sp
  rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at sp
  have s1 : (2^23)^2 ≤ m^2 := Nat.pow_le_pow_left m1 2
  have d := Nat.div_add_mod KI (2^(2*b-152))
  have ex : (m^2 + KI/2^(2*b-152))*2^(2*b-152) + KI % 2^(2*b-152) = half b m + KI := by
    unfold half
    rw [Nat.add_mul, Nat.mul_comm (KI/2^(2*b-152)), Nat.add_assoc, d]
  refine ⟨S, _, _, code, clear_grid (n := m^2 + KI/2^(2*b-152)) (g := 2*b-152)
    (Nat.le_trans (Nat.le_trans (by decide) s1) (Nat.le_add_right _ _)), ?_, ?_, ?_, ?_⟩ <;>
  · generalize (m^2 + KI/2^(2*b-152))*2^(2*b-152) = Q at *
    generalize KI % 2^(2*b-152) = R at *
    generalize 2^(2*b-152) = G at *
    generalize half b m + KI = T at *
    generalize err b = E at *
    clear d s1
    omega

/-- **The result is placed between two midpoints** for every ordinary input. -/
theorem outcome_placed (lo : 0x39000000 ≤ a.toNat) (hi : a.toNat < 0x5fb60000) :
    ∃ S A H, Placed (outcome a) (half (a.toNat/2^23) (2^23 + a.toNat%2^23) + KI) S A H := by
  have p := parts_of (a := a) (by omega) (by omega)
  obtain ⟨b, hb⟩ : ∃ b, a.toNat/2^23 = b := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, 2^23 + a.toNat%2^23 = m := ⟨_, rfl⟩
  rw [hb, hm] at p ⊢
  have m1 := p.m1
  have m2 := p.m2
  have s2 : m^2 ≤ (2^24)^2 := Nat.pow_le_pow_left (Nat.le_of_lt m2) 2
  have s1 : (2^23)^2 ≤ m^2 := Nat.pow_le_pow_left m1 2
  obtain ⟨w1, w2⟩ := words
  rcases Nat.lt_or_ge a.toNat 0x5e000000 with c | c
  · have h := halves p (by omega) (by omega)
    rcases Nat.lt_or_ge a.toNat 0x43800000 with d | d
    · have top : half b m ≤ 2^(2*b-104) := by
        refine Nat.le_trans (Nat.mul_le_mul_right _ s2) (Nat.le_of_eq ?_)
        rw [← Nat.pow_mul, ← Nat.pow_add, show 24*2 + (2*b-152) = 2*b-104 by omega]
      have t165 : 2^(2*b-104) ≤ 2^165 := Nat.pow_le_pow_right (by decide) (by omega)
      obtain ⟨S, code, near⟩ := near_sum h (by omega)
      rw [← outcome_near d] at code
      rcases Nat.lt_or_ge b 116 with low | low
      · -- One midpoint for each exponent.
        have cases : b = 114 ∨ b = 115 := by omega
        have near' : ((S:Int) - (half b m + KI : Nat)).natAbs ≤ 2^80 := by
          have : 2^(2*b-104) ≤ 2^126 := Nat.pow_le_pow_right (by decide) (by omega)
          unfold X at near
          generalize half b m = V at *
          clear code h t165 s1 s2 p
          omega
        clear near top t165 h w1 w2 p
        rcases cases with rfl | rfl
        · have e : half 114 m = m^2*2^76 := rfl
          rw [e] at near' ⊢
          rcases Nat.lt_or_ge m 11567816 with g | g
          · have g := Nat.pow_le_pow_left (show m ≤ 11567815 by omega) 2
            refine ⟨S, _, _, code, clear_half (n := 15417229) (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
              (unfold KI at *; generalize m^2 = M at *; clear code; omega)
          · have g := Nat.pow_le_pow_left g 2
            refine ⟨S, _, _, code, clear_half (n := 15417230) (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
              (unfold KI at *; generalize m^2 = M at *; clear code; omega)
        · have e : half 115 m = m^2*2^78 := rfl
          rw [e] at near' ⊢
          rcases Nat.lt_or_ge m 13198147 with g | g
          · have g := Nat.pow_le_pow_left (show m ≤ 13198146 by omega) 2
            refine ⟨S, _, _, code, clear_half (n := 15417230) (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
              (unfold KI at *; generalize m^2 = M at *; clear code; omega)
          · have g := Nat.pow_le_pow_left g 2
            refine ⟨S, _, _, code, clear_half (n := 15417231) (by decide) (by decide), ?_, ?_, ?_, ?_⟩ <;>
              (unfold KI at *; generalize m^2 = M at *; clear code; omega)
      · refine placed_grid code m1 (by omega) low (Nat.le_refl _) ?_
        unfold err
        rw [show Nat.blt b 135 = true from Nat.blt_eq.mpr (by omega), cond_t]
        generalize half b m = V at *
        generalize 2^(2*b-104) = P at *
        clear code h t165 s1 s2 p w2 hb hm c d
        generalize X = x at *
        omega
    · have g1 : 2^118 ≤ 2^(2*b-152) := Nat.pow_le_pow_right (by decide) (by omega)
      have low : 2^163 ≤ half b m := Nat.le_trans (by decide) (Nat.mul_le_mul s1 g1)
      have top : half b m ≤ 2^(2*b-104) := by
        refine Nat.le_trans (Nat.mul_le_mul_right _ s2) (Nat.le_of_eq ?_)
        rw [← Nat.pow_mul, ← Nat.pow_add, show 24*2 + (2*b-152) = 2*b-104 by omega]
      have t272 : 2^(2*b-104) ≤ 2^272 := Nat.pow_le_pow_right (by decide) (by omega)
      have split : 2^(2*b-104) = 2^70*2^(2*b-174) := by
        rw [← Nat.pow_add, show 70 + (2*b-174) = 2*b-104 by omega]
      obtain ⟨S, code, near, near'⟩ := wide_sum h low (Nat.le_trans top t272)
      rw [← outcome_wide d c] at code
      refine placed_grid code m1 (by omega) (by omega) (Nat.le_refl _) ?_
      unfold err
      rw [show Nat.blt b 135 = false by rw [← Bool.not_eq_true, Nat.blt_eq]; omega, cond_f]
      change _ ≤ min _ _ + _ + _
      rw [split] at top
      generalize half b m = V at *
      generalize 2^(2*b-174) = P at *
      clear code h t272 split s1 s2 p w1 hb hm c d low g1
      omega
  · have code := far_sum p (by omega) (by omega) (by omega)
    rw [← outcome_far c] at code
    have g : 2^224 ≤ 2^(2*b-152) := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨_, _, _, code, clear_grid (n := m^2) (g := 2*b-152) (Nat.le_trans (by decide) s1), ?_, ?_, ?_, ?_⟩ <;>
    · (try unfold KI); unfold half
      generalize m^2*2^(2*b-152) = Q at *
      generalize 2^(2*b-152) = G at *
      clear code p s1 s2 w1 w2
      omega

end AsIf.LogNormPdf
