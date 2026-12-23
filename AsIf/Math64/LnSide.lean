import AsIf.Math64.Limbs
import AsIf.Math64.Source.LnSide

/-!
What the arrays in `kernels/math64/ln_side.h` hold, as formulas of integers. The real numbers that
these integers approximate are in `real/AsIfReal/Math64/LnSide.lean`. Every number of limbs from 7
on is covered.
-/

namespace AsIf.Math64

set_option exponentiation.threshold 600

variable {n : Nat} {p q r t v : List W64}

/-! Arrays -/

/-- One limb of an empty array. -/
theorem big_setNth_limbs {i : Nat} (h : i < n) (x : W64) :
    big (setNth (limbs n) i x) = 2^(64*i) * x.toNat := by
  have e : limbs n = limbs i ++ 0#64 :: limbs (n-(i+1)) := by
    rw [show 0#64 :: limbs (n-(i+1)) = limbs (n-(i+1)+1) from rfl, limbs, limbs, limbs,
      List.replicate_append_replicate]
    congr 1
    omega
  have s := setNth_mid (limbs i) (limbs (n-(i+1))) 0#64 x
  rw [limbs_length] at s
  rw [e, s, big_append, big_append, big_one, big_limbs, big_limbs, limbs_length]
  simp

@[simp] theorem setNth_length (l : List W64) (i : Nat) (x : W64) :
    (setNth l i x).length = l.length := by simp [setNth]

/-- The loop that copies the high half of a product. -/
theorem high_loop {f : Nat} (hp : p.length = 2*f) (ht : f ≤ t.length) :
    loop (fun i t => setNth t i (nth p (i+f))) f t = p.drop f ++ t.drop f := by
  have := copy_on (n := f) (r := t) (a := p.drop f) ht (by simp; omega)
  rw [List.take_of_length_le (by simp; omega)] at this
  rw [← this, asif_m64_copy]
  congr 1
  funext i s
  rw [show nth p (i+f) = nth (p.drop f) i by simp [nth, Nat.add_comm]]

theorem big_drop_div {k : Nat} (l : List W64) (h : k ≤ l.length) :
    big (l.drop k) = big l / 2^(64*k) := by
  have lt := big_lt (l.take k)
  rw [List.length_take, Nat.min_eq_left h] at lt
  rw [big_drop l h, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt,
    Nat.add_zero]

/-- The high limbs of a small number are zero. -/
theorem big_take_of_lt {k : Nat} (l : List W64) (h : k ≤ l.length) (lt : big l < 2^(64*k)) :
    big (l.take k) = big l ∧ big (l.drop k) = 0 := by
  have d := big_drop_div l h
  rw [Nat.div_eq_of_lt lt] at d
  have := big_drop l h
  rw [d, Nat.mul_zero, Nat.add_zero] at this
  exact ⟨this.symm, d⟩

/-- `m` limbs of ones. -/
theorem big_ones (m : Nat) : big (List.replicate m (0#64 - 1#64)) + 1 = 2^(64*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, big_cons, show 64*(m+1) = 64 + 64*m by omega, Nat.pow_add,
      show (0#64 - 1#64 : W64).toNat = 2^64-1 from rfl]
    omega

/-! The series -/

/-- `t * (w/2^F)^j`, rounded down in each step. -/
def lnPower (F w t : Nat) : Nat → Nat
  | 0 => t
  | j+1 => lnPower F w t j * w / 2^F

/-- The sum of the first terms of the series for `2 * atanh`. -/
def lnSum (F w t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => lnSum F w t j + lnPower F w t j / (2*j+1)

/-- `2^F * 2 * atanh (a/b)`, rounded down in each step. -/
def twoAtanh (F a b terms : Nat) : Nat :=
  lnSum F (2^F*a/b*a/b) (2^F*(2*a)/b) terms

theorem lnPower_half {F w x : Nat} (h : 2*w ≤ 2^F) (j : Nat) :
    2 * lnPower F w x (j+1) ≤ lnPower F w x j := by
  rw [lnPower]
  refine Nat.le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) (Nat.div_le_of_le_mul ?_)
  rw [Nat.mul_left_comm, Nat.mul_comm (2^F)]
  exact Nat.mul_le_mul_left _ h

theorem lnPower_le {F w x : Nat} (h : 2*w ≤ 2^F) (j : Nat) : lnPower F w x j ≤ x := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => have := lnPower_half (x := x) h j; omega

theorem lnSum_le {F w x : Nat} (h : 2*w ≤ 2^F) (j : Nat) :
    lnSum F w x j + 2 * lnPower F w x j ≤ 2*x := by
  induction j with
  | zero => simp [lnSum, lnPower]
  | succ j ih =>
    have := lnPower_half (x := x) h j
    have := Nat.div_le_self (lnPower F w x j) (2*j+1)
    rw [lnSum]
    omega

theorem square_half {F a b : Nat} (h : 3*a ≤ b) (hb : 0 < b) :
    2^F*a/b < 2^F ∧ 2^F*(2*a)/b < 2^F ∧ 2*(2^F*a/b*a/b) ≤ 2^F := by
  have p := Nat.two_pow_pos F
  have one : 2^F*(2*a)/b < 2^F := by
    rw [Nat.div_lt_iff_lt_mul hb]
    exact Nat.mul_lt_mul_of_pos_left (by omega) p
  have two : 2*(2^F*a/b) ≤ 2^F*(2*a)/b := by
    refine Nat.le_trans (Nat.mul_div_le_mul_div_assoc _ _ _) ?_
    rw [Nat.mul_left_comm]
    exact Nat.le_refl _
  have three : 2^F*a/b*a/b ≤ 2^F*a/b := by
    refine Nat.div_le_of_le_mul ?_
    rw [Nat.mul_comm b]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem twoAtanh_le {F a b : Nat} (h : 3*a ≤ b) (hb : 0 < b) (terms : Nat) :
    twoAtanh F a b terms ≤ 2^(F+1) := by
  obtain ⟨-, x, w⟩ := square_half (F := F) h hb
  have := lnSum_le (x := 2^F*(2*a)/b) w terms
  rw [twoAtanh, Nat.pow_succ]
  omega

/-- One step of the loop. -/
def lnStep (w : List W64) (n k : Nat) (s : List W64 × List W64 × List W64 × List W64) :
    List W64 × List W64 × List W64 × List W64 :=
  let u := divSize (asif_m64_copy s.1 s.2.2.2 n) n (2*k+1)
  let p := asif_m64_mul s.2.2.1 s.2.2.2 w (n-2)
  (u, (asif_m64_add s.2.1 u n).2, p,
    loop (fun i t => setNth t i (nth p (i+(n-2)))) (n-2) s.2.2.2)

theorem two_atanh_eq (a b : W64) (terms : Nat) : asif_m64_two_atanh r a b terms n =
    (loop (lnStep (asif_m64_div_limb (asif_m64_mul_limb (asif_m64_div_limb
      (setNth (limbs n) (n-2) a) n b).2 n a).2 n b).2 n) terms (limbs n, r, limbs (2*(n-2)),
        (asif_m64_div_limb (setNth (limbs n) (n-2) (2#64*a)) n b).2)).2.1 := rfl

theorem two_atanh_spec {a b : W64} (terms : Nat) (hn : 2 ≤ n) (hr : r.length = n)
    (ha : 3*a.toNat ≤ b.toNat) (hb : 0 < b.toNat) (room : big r + 2^(64*(n-2)+1) < 2^(64*n)) :
    (asif_m64_two_atanh r a b terms n).length = n ∧
      big (asif_m64_two_atanh r a b terms n) =
        big r + twoAtanh (64*(n-2)) a.toNat b.toNat terms := by
  obtain ⟨x1, x2, wh⟩ := square_half (F := 64*(n-2)) ha hb
  have bl := b.isLt
  have wide : 2^(64*n) = 2^(64*(n-2)) * 2^128 := by rw [← Nat.pow_add]; congr 1; omega
  -- The first power.
  obtain ⟨tl, tv, -⟩ := div_limb_spec (r := setNth (limbs n) (n-2) (2#64*a)) (n := n) b hb (by simp)
  rw [big_setNth_limbs (by omega), show (2#64*a).toNat = 2*a.toNat by
    rw [BitVec.toNat_mul]
    simp only [BitVec.toNat_ofNat]
    omega] at tv
  -- The square.
  obtain ⟨l1, v1, -⟩ := div_limb_spec (r := setNth (limbs n) (n-2) a) (n := n) b hb (by simp)
  rw [big_setNth_limbs (by omega)] at v1
  obtain ⟨l2, v2⟩ := mul_limb_spec a l1
  have small : 2^(64*(n-2))*a.toNat/b.toNat * a.toNat < 2^(64*n) := by
    rw [wide]
    exact Nat.mul_lt_mul_of_lt_of_le x1 (by omega) (by omega)
  have lt2 := big_lt (asif_m64_mul_limb (asif_m64_div_limb (setNth (limbs n) (n-2) a) n b).2 n a).2
  rw [v1] at v2
  have v2 : big (asif_m64_mul_limb (asif_m64_div_limb (setNth (limbs n) (n-2) a) n b).2 n a).2 =
      2^(64*(n-2))*a.toNat/b.toNat * a.toNat := by
    generalize (asif_m64_mul_limb (asif_m64_div_limb (setNth (limbs n) (n-2) a) n b).2 n a).1 = c
      at v2
    rcases Nat.eq_zero_or_pos c.toNat with z | z
    · rw [z] at v2; omega
    · have := Nat.mul_le_mul_left (2^(64*n)) (show 1 ≤ c.toNat from z)
      omega
  obtain ⟨wl, wv, -⟩ := div_limb_spec b hb l2
  rw [v2] at wv
  rw [two_atanh_eq, twoAtanh]
  generalize (asif_m64_div_limb (asif_m64_mul_limb (asif_m64_div_limb (setNth (limbs n) (n-2) a)
    n b).2 n a).2 n b).2 = w at wl wv ⊢
  generalize (asif_m64_div_limb (setNth (limbs n) (n-2) (2#64*a)) n b).2 = t0 at tl tv ⊢
  rw [← wv] at wh ⊢
  rw [← tv] at x2 ⊢
  have wt := big_take_of_lt (k := n-2) w (by omega) (by omega)
  have key := loop_ind (n := terms) (f := lnStep w n) (s := (limbs n, r, limbs (2*(n-2)), t0))
    (fun k s => s.1.length = n ∧ s.2.1.length = n ∧ s.2.2.1.length = 2*(n-2) ∧
      s.2.2.2.length = n ∧ big s.2.1 = big r + lnSum (64*(n-2)) (big w) (big t0) k ∧
      big s.2.2.2 = lnPower (64*(n-2)) (big w) (big t0) k)
    ⟨by simp, hr, by simp, tl, by simp [lnSum], rfl⟩ ?_
  · exact ⟨key.2.1, key.2.2.2.2.1⟩
  · rintro k - ⟨u, r', p, t⟩ ⟨ul, rl, pl, tl', rv, tv'⟩
    dsimp only at ul rl pl tl' rv tv'
    have tle := lnPower_le (x := big t0) wh k
    have sle := lnSum_le (x := big t0) wh (k+1)
    rw [lnSum] at sle
    obtain ⟨dl, dv⟩ := divSize_spec (r := t) (2*k+1) tl'
    obtain ⟨al, -, av⟩ := add_spec rl dl
    obtain ⟨ml, mv⟩ := mul_on (n := n-2) (r := p) (a := t) (b := w) pl (by omega) (by omega)
    have tt := big_take_of_lt (k := n-2) t (by omega) (by omega)
    have hl := high_loop (f := n-2) (t := t) ml (by omega)
    rw [tt.1, wt.1] at mv
    unfold lnStep
    dsimp only
    rw [copy_eq ul tl', hl]
    refine ⟨dl, al, ml, by simp [ml, tl']; omega, ?_, ?_⟩
    · have lt := big_lt (asif_m64_add r' (divSize t n (2*k+1)) n).2
      rw [al] at lt
      rw [dv, rv, tv'] at av
      rw [lnSum]
      rw [Nat.pow_succ] at room
      generalize (asif_m64_add r' (divSize t n (2*k+1)) n).1 = c at av
      rcases Nat.eq_zero_or_pos c.toNat with z | z
      · rw [z] at av; omega
      · have := Nat.mul_le_mul_left (2^(64*n)) (show 1 ≤ c.toNat from z)
        omega
    · rw [big_append, tt.2, Nat.mul_zero, Nat.add_zero, big_drop_div _ (by omega), mv, tv', lnPower]

/-! The logarithms -/

/-- `2^(64*(n-2)) * ln (c/32)`. -/
def lnRatio (n c : Nat) : Nat :=
  if n = 7 then big (ASIF_M64_LN.getD (c-32) default)
  else twoAtanh (64*(n-2)) (c-32) (c+32) (21*(n-2))

theorem table_length : ∀ i < 33, (ASIF_M64_LN.getD i default).length = 5 := by decide

/-- Row `i` of the table is the logarithm of `(i+32)/32` within one unit: the series with one more
limb, with its error of at most 505 units, stays between the row and its successor. -/
theorem table_check : ∀ i < 33,
    big (ASIF_M64_LN.getD i default) * 2^64 ≤ twoAtanh 384 i (i+64) 126 ∧
    twoAtanh 384 i (i+64) 126 + 505 ≤ (big (ASIF_M64_LN.getD i default) + 1) * 2^64 := by
  decide +kernel

theorem lnRatio_le {c : Nat} (lo : 32 ≤ c) (hi : c ≤ 64) : lnRatio n c ≤ 2^(64*(n-2)+1) := by
  unfold lnRatio
  split
  · next h =>
    have := big_lt (ASIF_M64_LN.getD (c-32) default)
    rw [table_length _ (by omega)] at this
    subst h
    omega
  · exact twoAtanh_le (by omega) (by omega) _

theorem ln_ratio_spec {c : W64} (hn : 7 ≤ n) (lo : 32 ≤ c.toNat) (hi : c.toNat ≤ 64) :
    (asif_m64_ln_ratio (limbs n) c n).length = n ∧
      big (asif_m64_ln_ratio (limbs n) c n) = lnRatio n c.toNat := by
  have sub : (c - 32#64).toNat = c.toNat - 32 := by
    rw [BitVec.toNat_sub, show (32#64).toNat = 32 from rfl]; omega
  have add : (c + 32#64).toNat = c.toNat + 32 := by
    rw [BitVec.toNat_add, show (32#64).toNat = 32 from rfl]; omega
  unfold asif_m64_ln_ratio lnRatio
  by_cases h : n = 7
  · subst h
    have tl := table_length (c.toNat-32) (by omega)
    have := copy_on (r := limbs 7) (a := ASIF_M64_LN.getD (c.toNat-32) default) (n := 5) (by simp)
      (by omega)
    rw [List.take_of_length_le (by omega)] at this
    rw [ite_eq_left rfl, show (7 == 7) = true from rfl, Bool.cond_true, get, sub]
    refine (show _ ∧ _ from ?_ : (asif_m64_copy (limbs 7) (ASIF_M64_LN.getD (c.toNat-32) default)
      5).length = 7 ∧ big (asif_m64_copy (limbs 7) (ASIF_M64_LN.getD (c.toNat-32) default) 5) = _)
    rw [this, show (limbs 7).drop 5 = limbs 2 from rfl, big_append, big_limbs]
    simp only [List.length_append, tl, limbs_length]
    simp
  · rw [ite_eq_right h, show (n == 7) = false by simp [h], Bool.cond_false]
    have room : big (limbs n) + 2^(64*(n-2)+1) < 2^(64*n) := by
      rw [big_limbs, Nat.zero_add]
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have := two_atanh_spec (r := limbs n) (a := c - 32#64) (b := c + 32#64) (21*(n-2)) (by omega)
      (by simp) (by omega) (by omega) room
    rwa [big_limbs, Nat.zero_add, sub, add] at this

/-- `2^(64*(n-2)) * ln (m/2^57)`. -/
def lnMantissa (n m : Nat) : Nat :=
  lnRatio n (m/2^52) + twoAtanh (64*(n-2)) (2^5*m - 2^57*(m/2^52)) (2^5*m + 2^57*(m/2^52))
    (16*(n-2)/3+1)

theorem lnMantissa_le {m : Nat} (lo : 2^57 ≤ m) (hi : m < 2^58) :
    lnMantissa n m ≤ 2^(64*(n-2)+2) := by
  have a := lnRatio_le (n := n) (show 32 ≤ m/2^52 by omega) (by omega)
  have b := twoAtanh_le (F := 64*(n-2)) (show 3*(2^5*m - 2^57*(m/2^52)) ≤ 2^5*m + 2^57*(m/2^52) by
    omega) (by omega) (16*(n-2)/3+1)
  rw [lnMantissa, show 2^(64*(n-2)+2) = 2^(64*(n-2)+1) * 2 from Nat.pow_succ ..]
  omega

theorem ln_mantissa_spec {m : W64} (hn : 7 ≤ n) (lo : 2^57 ≤ m.toNat) (hi : m.toNat < 2^58) :
    (asif_m64_ln_mantissa (limbs n) m n).length = n ∧
      big (asif_m64_ln_mantissa (limbs n) m n) = lnMantissa n m.toNat := by
  have cv : (m >>> 52).toNat = m.toNat/2^52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have m5 : (m <<< 5).toNat = 2^5*m.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have c57 : ((m >>> 52) <<< 57).toNat = 2^57*(m.toNat/2^52) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, cv]; omega
  have av : ((m <<< 5) - ((m >>> 52) <<< 57)).toNat = 2^5*m.toNat - 2^57*(m.toNat/2^52) := by
    rw [BitVec.toNat_sub, m5, c57]; omega
  have bv : ((m <<< 5) + ((m >>> 52) <<< 57)).toNat = 2^5*m.toNat + 2^57*(m.toNat/2^52) := by
    rw [BitVec.toNat_add, m5, c57]; omega
  obtain ⟨l, e⟩ := ln_ratio_spec (c := m >>> 52) hn (by omega) (by omega)
  have le := lnRatio_le (n := n) (show 32 ≤ m.toNat/2^52 by omega) (by omega)
  have room : 2^(64*(n-2)+1) + 2^(64*(n-2)+1) < 2^(64*n) := by
    rw [← Nat.two_mul, ← Nat.pow_succ']
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have := two_atanh_spec (a := (m <<< 5) - ((m >>> 52) <<< 57))
    (b := (m <<< 5) + ((m >>> 52) <<< 57)) (16*(n-2)/3+1) (by omega) l (by omega) (by omega)
    (by rw [e, cv]; omega)
  rw [e, av, bv, cv] at this
  exact this

/-! The two totals -/

/-- The totals `p` and `q` differ by `d`, and neither exceeds `most`. -/
structure Tally (n : Nat) (p q : List W64) (d : Int) (most : Nat) : Prop where
  lp : p.length = n
  lq : q.length = n
  value : (big p : Int) - big q = d
  le_p : big p ≤ most
  le_q : big q ≤ most

/-- The sign that an argument `minus` stands for. -/
def sgn (minus : W) : Int := if minus = 0#32 then 1 else -1

theorem ln_term_eq (c d : W64) (s minus : W) : asif_m64_ln_term p q v c d s minus n =
    cond (minus != 0#32)
      (p, (asif_m64_add q (asif_m64_shr (asif_m64_mul_limb (asif_m64_mul_limb
        (asif_m64_copy (limbs n) v n) n c).2 n d).2 n s) n).2)
      ((asif_m64_add p (asif_m64_shr (asif_m64_mul_limb (asif_m64_mul_limb
        (asif_m64_copy (limbs n) v n) n c).2 n d).2 n s) n).2, q) := by
  unfold asif_m64_ln_term
  cases minus != 0#32 <;> rfl

/-- A product or a sum without a carry. -/
theorem no_carry {x c y k : Nat} (h : x + 2^k * c = y) (lt : y < 2^k) : x = y := by
  rcases Nat.eq_zero_or_pos c with z | z
  · rw [z] at h; omega
  · have := Nat.mul_le_mul_left (2^k) (show 1 ≤ c from z)
    omega

theorem Tally.term {d : Int} {most size : Nat} {c e : W64} (s minus : W) (h : Tally n p q d most)
    (hv : v.length = n) (le : big v * c.toNat * e.toNat ≤ size)
    (hc : big v * c.toNat < 2^(64*n)) (room : most + size < 2^(64*n)) :
    Tally n (asif_m64_ln_term p q v c e s minus n).1 (asif_m64_ln_term p q v c e s minus n).2
      (d + sgn minus * (big v * c.toNat * e.toNat / 2^s.toNat : Nat)) (most + size) := by
  obtain ⟨l1, v1⟩ := mul_limb_spec c hv
  have v1 := no_carry v1 hc
  obtain ⟨l2, v2⟩ := mul_limb_spec e l1
  rw [v1] at v2
  have v2 := no_carry v2 (by omega)
  obtain ⟨l3, v3⟩ := shr_spec s l2
  rw [v2] at v3
  have small := Nat.div_le_self (big v * c.toNat * e.toNat) (2^s.toNat)
  rw [ln_term_eq, copy_eq (by simp) hv]
  generalize asif_m64_shr _ n s = u at l3 v3 ⊢
  have hp := h.le_p
  have hq := h.le_q
  have hd := h.value
  unfold sgn
  by_cases m : minus = 0#32
  · obtain ⟨l4, -, v4⟩ := add_spec h.lp l3
    have v4 := no_carry v4 (by omega)
    rw [show (minus != 0#32) = false by simp [m], Bool.cond_false, ite_eq_left m]
    exact ⟨l4, h.lq, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨l4, -, v4⟩ := add_spec h.lq l3
    have v4 := no_carry v4 (by omega)
    rw [show (minus != 0#32) = true by simp [m], Bool.cond_true, ite_eq_right m]
    exact ⟨h.lp, l4, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-- The absolute value of an exponent. -/
theorem ln_abs_toNat (e : W) : (asif_m64_ln_abs e).toNat = e.toInt.natAbs := by
  have := e.isLt
  unfold asif_m64_ln_abs
  dsimp only
  rw [BitVec.toNat_setWidth]
  rcases h : BitVec.slt e 0#32 with _ | _
  · rw [Bool.cond_false]
    simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_false_iff_not] at h
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    split at h <;> omega
  · rw [Bool.cond_true]
    simp only [BitVec.slt, BitVec.toInt_zero, decide_eq_true_eq] at h
    rw [BitVec.toNat_sub, show (0#32).toNat = 0 from rfl]
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    split at h <;> omega

/-! The decision -/

/-- The loop that looks for a limb that differs from `x`. -/
theorem same_loop (x : W64) (i m : Nat) :
    loop (fun k high => high ||| (nth p (i+k) ^^^ x)) m 0#64 = 0#64 ↔ ∀ k < m, nth p (i+k) = x := by
  induction m with
  | zero => simp [loop, MathCore.loop]
  | succ m ih =>
    rw [show loop (fun k high => high ||| (nth p (i+k) ^^^ x)) (m+1) 0#64 =
      loop (fun k high => high ||| (nth p (i+k) ^^^ x)) m 0#64 ||| (nth p (i+m) ^^^ x) from rfl]
    have or_zero (a b : W64) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
      constructor
      · intro h
        constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
          have := congrArg (·.getLsbD j) h <;> simp at this ⊢ <;> simp [this]
      · rintro ⟨rfl, rfl⟩; rfl
    have xor_zero (a b : W64) : a ^^^ b = 0#64 ↔ a = b := by
      constructor
      · intro h
        have := congrArg (· ^^^ b) h
        simpa [BitVec.xor_assoc] using this
      · rintro rfl; simp
    rw [or_zero, xor_zero, ih]
    constructor
    · rintro ⟨a, b⟩ k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact a k h
      · exact b
    · exact fun h => ⟨fun k hk => h k (by omega), h m (by omega)⟩

/-- Equal limbs from `i` on, as a statement about the array. -/
theorem drop_eq_replicate {i : Nat} (x : W64) (hp : p.length = n) :
    (∀ k < n-i, nth p (i+k) = x) ↔ p.drop i = List.replicate (n-i) x := by
  constructor
  · intro h
    refine List.ext_getElem (by simp [hp]) fun k h1 h2 => ?_
    have h1' : i + k < p.length := by simp at h1; omega
    have := h k (by simp at h1; omega)
    rw [nth_eq p h1'] at this
    simpa using this
  · intro h k hk
    have : nth (p.drop i) k = nth p (i+k) := by simp [nth]
    rw [← this, h, nth_eq _ (by simpa using hk)]
    simp

/-- The difference of the totals decides if it reaches the margin `2^(64*i)`. -/
theorem decide_spec {d : Int} {most i : Nat} (h : Tally n p q d most) (hi : i ≤ n) :
    let below := (asif_m64_sub p q n).1
    let high := loop (fun k high => high ||| (nth (asif_m64_sub p q n).2 (i+k) ^^^ (0#64 - below)))
      (n-i) 0#64
    let side := cond (high == 0#64) 0#64 (1#64 + below)
    (side = 0#64 ∧ d ≤ 2^(64*i) ∧ -d ≤ 2^(64*i)) ∨ (side = 1#64 ∧ 2^(64*i) ≤ d) ∨
      (side = 2#64 ∧ 2^(64*i) ≤ -d) := by
  intro below high side
  obtain ⟨sl, -, sv⟩ := sub_spec h.lp h.lq
  have sb := sub_borrow h.lp h.lq
  have hd := h.value
  have lq := big_lt q
  rw [h.lq] at lq
  have split : 2^(64*n) = 2^(64*i) * 2^(64*(n-i)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have pow : (2:Int)^(64*i) = ((2^(64*i) : Nat) : Int) := by push_cast; rfl
  have hv := big_drop_div (k := i) (asif_m64_sub p q n).2 (by omega)
  have pos := Nat.two_pow_pos (64*i)
  have test : high = 0#64 ↔
      (asif_m64_sub p q n).2.drop i = List.replicate (n-i) (0#64 - below) :=
    (same_loop _ i (n-i)).trans (drop_eq_replicate _ sl)
  have all (x : List W64) (hx : x.length = n-i) :
      (asif_m64_sub p q n).2.drop i = x ↔ big (asif_m64_sub p q n).2 / 2^(64*i) = big x := by
    rw [← hv]
    exact ⟨congrArg big, big_inj (by simp [sl, hx])⟩
  rw [all _ (by simp)] at test
  change below = _ at sb
  generalize hs : big (asif_m64_sub p q n).2 = x at *
  rw [show (asif_m64_sub p q n).1 = below from rfl] at sv
  by_cases lt : big p < big q
  · rw [ite_eq_left lt] at sb
    rw [sb, show (1#64).toNat = 1 from rfl, Nat.mul_one] at sv
    rw [sb] at test
    have ones := big_ones (n-i)
    have test : high = 0#64 ↔ 2^(64*n) - 2^(64*i) ≤ x := by
      rw [test, split, Nat.eq_iff_le_and_ge]
      have up : x / 2^(64*i) ≤ big (List.replicate (n-i) (0#64 - 1#64)) := by
        have : x < 2^(64*i) * 2^(64*(n-i)) := by omega
        have := Nat.div_lt_of_lt_mul this
        omega
      rw [Nat.le_div_iff_mul_le pos]
      have e : big (List.replicate (n-i) (0#64 - 1#64)) * 2^(64*i) =
          2^(64*i) * 2^(64*(n-i)) - 2^(64*i) := by
        rw [← ones, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel, Nat.mul_comm]
      rw [e]
      exact ⟨fun h => h.2, fun h => ⟨up, h⟩⟩
    by_cases z : high = 0#64
    · have := test.mp z
      exact .inl ⟨by simp [side, z], by omega, by omega⟩
    · have := mt test.mpr z
      exact .inr (.inr ⟨by simp [side, z, sb], by omega⟩)
  · rw [ite_eq_right lt] at sb
    rw [sb, show (0#64).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at sv
    rw [sb, show 0#64 - 0#64 = 0#64 from rfl, show big (List.replicate (n-i) 0#64) = 0 from
      big_limbs (n-i), Nat.div_eq_zero_iff_lt pos] at test
    by_cases z : high = 0#64
    · have := test.mp z
      exact .inl ⟨by simp [side, z], by omega, by omega⟩
    · have := mt test.mpr z
      exact .inr (.inl ⟨by simp [side, z, sb], by omega⟩)

/-! The search for a size that decides -/

section Search
variable {ρ : Type} {body : Nat → Option (Option ρ)} {next : Nat → Nat} {first : Nat}

/-- What every returned value of the body satisfies, the result of the search satisfies. -/
theorem searchM_sound {P : ρ → Prop} {r : ρ} (grow : ∀ n, n ≤ next n)
    (h : ∀ n, first ≤ n → ∀ r, body n = some (some r) → P r) (fuel n : Nat) (hn : first ≤ n)
    (e : searchM body next fuel n = some r) : P r := by
  induction fuel generalizing n with
  | zero => cases e
  | succ fuel ih =>
    unfold searchM at e
    split at e
    · cases e
    · next h' => cases e; exact h n hn _ h'
    · exact ih _ (Nat.le_trans hn (grow n)) e

/-- The search ends if the body decides from some size on. -/
theorem searchM_total {last : Nat} (grow : ∀ n, first ≤ n → n < next n)
    (runs : ∀ n, first ≤ n → body n ≠ none)
    (ends : ∀ n, first ≤ n → last ≤ n → body n ≠ some none) :
    ∃ N r, ∀ fuel, N ≤ fuel → searchM body next fuel first = some r := by
  have key : ∀ k n, first ≤ n → last ≤ n + k → ∃ fuel r, searchM body next fuel n = some r := by
    intro k
    induction k with
    | zero =>
      intro n hn le
      refine ⟨1, ?_⟩
      unfold searchM
      split
      · next h => exact absurd h (runs n hn)
      · next r _ => exact ⟨r, rfl⟩
      · next h => exact absurd h (ends n hn le)
    | succ k ih =>
      intro n hn le
      have g := grow n hn
      cases h : body n with
      | none => exact absurd h (runs n hn)
      | some o =>
        cases o with
        | some r => exact ⟨1, r, by unfold searchM; rw [h]⟩
        | none =>
          obtain ⟨fuel, r, e⟩ := ih (next n) (by omega) (by omega)
          exact ⟨fuel+1, r, by unfold searchM; rw [h]; exact e⟩
  obtain ⟨N, r, e⟩ := key last first (Nat.le_refl _) (by omega)
  exact ⟨N, r, fun fuel le => searchM_mono e le⟩

end Search

/-! The whole step -/

/-- `2^(64*(n-2)) * |y| * ln b`, as the program computes it. -/
def lnProduct (n : Nat) (y : W64) (s : W) (mb : W64) (eb : W) : Int :=
  if mb = 0#64 then ((2^(64*(n-2)) * y.toNat / 2^s.toNat : Nat) : Int)
  else (lnMantissa n mb.toNat * y.toNat / 2^s.toNat : Nat) +
    eb.toInt.sign * (lnRatio n 64 * eb.toInt.natAbs * y.toNat / 2^s.toNat : Nat)

/-- `2^(64*(n-2)) * (y * ln b - ln z)`, as the program computes it. -/
def lnTotal (n : Nat) (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) : Int :=
  -(lnMantissa n mz.toNat : Int) - ez.toInt * lnRatio n 64 + sgn minus * lnProduct n y s mb eb

/-- A mantissa that the program accepts. -/
def Mantissa (m : W64) : Prop := 2^57 ≤ m.toNat ∧ m.toNat < 2^58

theorem ln_try_eq (minus : W) (y : W64) (s : W) (mb : W64) (eb : W) (mz : W64) (ez : W) :
    asif_m64_ln_try minus y s mb eb mz ez n =
    let two := asif_m64_ln_ratio (limbs n) 64#64 n
    let s1 := asif_m64_ln_term (limbs n) (limbs n) (asif_m64_ln_mantissa (limbs n) mz n) 1#64 1#64
      0#32 1#32 n
    let s2 := asif_m64_ln_term s1.1 s1.2 two (asif_m64_ln_abs ez) 1#64 0#32
      (cond (BitVec.sle 0#32 ez) 1#32 0#32) n
    let e := asif_m64_ln_term s2.1 s2.2 (setNth (limbs n) (n-2) 1#64) 1#64 y s minus n
    let b1 := asif_m64_ln_term s2.1 s2.2 (asif_m64_ln_mantissa (limbs n) mb n) 1#64 y s minus n
    let b2 := asif_m64_ln_term b1.1 b1.2 two (asif_m64_ln_abs eb) y s
      (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) n
    let u := cond (mb == 0#64) e b2
    let below := (asif_m64_sub u.1 u.2 n).1
    let high := loop (fun k high => high |||
      (nth (asif_m64_sub u.1 u.2 n).2 (n/3+k) ^^^ (0#64 - below))) (n-n/3) 0#64
    cond (high == 0#64) 0#64 (1#64 + below) := by
  unfold asif_m64_ln_try
  cases mb == 0#64 <;> rfl

/-- What one try returns, from the integer `lnTotal` and the margin. -/
theorem ln_try_spec {minus : W} {y : W64} {s : W} {mb : W64} {eb : W} {mz : W64} {ez : W}
    (hn : 7 ≤ n) (hz : Mantissa mz) (hb : mb = 0#64 ∨ Mantissa mb) :
    let d := lnTotal n minus y s mb eb mz ez
    let side := asif_m64_ln_try minus y s mb eb mz ez n
    (side = 0#64 ∧ d ≤ 2^(64*(n/3)) ∧ -d ≤ 2^(64*(n/3))) ∨ (side = 1#64 ∧ 2^(64*(n/3)) ≤ d) ∨
      (side = 2#64 ∧ 2^(64*(n/3)) ≤ -d) := by
  intro d side
  have wide : 2^(64*n) = 2^(64*(n-2)) * 2^128 := by rw [← Nat.pow_add]; congr 1; omega
  have one : 0 < 2^(64*(n-2)) := Nat.two_pow_pos _
  have yl := y.isLt
  have abs (e : W) : e.toInt.natAbs ≤ 2^31 := by
    have := e.isLt
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  -- A bound for every product.
  have bound {x c e : Nat} (hx : x ≤ 2^(64*(n-2)+2)) (hc : c ≤ 2^31) (he : e ≤ 2^64) :
      x * c * e ≤ 2^(64*(n-2)) * 2^97 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hx hc) he
    rwa [Nat.pow_add, Nat.mul_assoc _ (2^31), Nat.mul_assoc _ (2^2),
      show 2^2*(2^31*2^64) = 2^97 from rfl] at this
  have less {x c : Nat} (hx : x ≤ 2^(64*(n-2)+2)) (hc : c ≤ 2^31) : x * c < 2^(64*n) := by
    have := bound (e := 1) hx hc (by omega)
    rw [wide]
    omega
  obtain ⟨tl, tv⟩ := ln_ratio_spec (c := 64#64) hn (by decide) (by decide)
  rw [show (64#64).toNat = 64 from rfl] at tv
  have tb : lnRatio n 64 ≤ 2^(64*(n-2)+2) :=
    Nat.le_trans (lnRatio_le (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨zl, zv⟩ := ln_mantissa_spec hn hz.1 hz.2
  have zb := lnMantissa_le (n := n) hz.1 hz.2
  have start : Tally n (limbs n) (limbs n) 0 0 := ⟨by simp, by simp, by simp, by simp, by simp⟩
  have t1 := start.term (c := 1#64) (e := 1#64) 0#32 1#32 zl
    (by rw [zv]; exact bound (c := 1) (e := 1) zb (by omega) (by omega))
    (by rw [zv]; exact less (c := 1) zb (by omega)) (by rw [wide]; omega)
  have t2 := t1.term (c := asif_m64_ln_abs ez) (e := 1#64) 0#32
    (cond (BitVec.sle 0#32 ez) 1#32 0#32) tl
    (by rw [tv, ln_abs_toNat]; exact bound (e := 1) tb (abs ez) (by omega))
    (by rw [tv, ln_abs_toNat]; exact less tb (abs ez)) (by rw [wide]; omega)
  have two_term : -ez.toInt * lnRatio n 64 = sgn (cond (BitVec.sle 0#32 ez) 1#32 0#32) *
      (lnRatio n 64 * ez.toInt.natAbs * (1#64).toNat / 2^(0#32).toNat : Nat) := by
    rw [show (1#64).toNat = 1 from rfl, show (0#32).toNat = 0 from rfl, Nat.pow_zero, Nat.div_one,
      Nat.mul_one]
    push_cast
    by_cases h : 0 ≤ ez.toInt
    · rw [show BitVec.sle 0#32 ez = true by simpa [BitVec.sle] using h, Bool.cond_true,
        show sgn 1#32 = -1 from rfl, Int.natAbs_of_nonneg h]
      grind
    · rw [show BitVec.sle 0#32 ez = false by simpa [BitVec.sle] using h, Bool.cond_false,
        show sgn 0#32 = 1 from rfl, Int.ofNat_natAbs_of_nonpos (by omega)]
      grind
  rw [tv, ln_abs_toNat, zv] at t2
  rw [← two_term, show sgn 1#32 = -1 from rfl, show (1#64).toNat = 1 from rfl,
    show (0#32).toNat = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.mul_one] at t2
  rw [show side = _ from ln_try_eq ..]
  refine decide_spec (i := n/3) (d := d) (most := 2^(64*(n-2)) * 2^97 * 4) ?_ (by omega)
  by_cases h0 : mb = 0#64
  · have t3 := t2.term (v := setNth (limbs n) (n-2) 1#64) (c := 1#64) (e := y)
      (size := 2^(64*(n-2)) * 2^97) s minus (by simp)
      (by rw [big_setNth_limbs (by omega)]
          exact bound (c := 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _))
            (Nat.pow_le_pow_right (by omega) (by omega))) (by omega) (by omega))
      (by rw [big_setNth_limbs (by omega)]
          exact less (c := 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _))
            (Nat.pow_le_pow_right (by omega) (by omega))) (by omega))
      (by rw [wide]; omega)
    rw [big_setNth_limbs (by omega), show (1#64).toNat = 1 from rfl, Nat.mul_one,
      Nat.mul_one] at t3
    rw [show (mb == 0#64) = true by simp [h0], Bool.cond_true]
    refine ⟨t3.lp, t3.lq, ?_, Nat.le_trans t3.le_p (by omega), Nat.le_trans t3.le_q (by omega)⟩
    rw [t3.value]
    simp only [d, lnTotal, lnProduct]
    rw [ite_eq_left h0]
    grind
  · have hb := hb.resolve_left h0
    obtain ⟨bl, bv⟩ := ln_mantissa_spec hn hb.1 hb.2
    have bb := lnMantissa_le (n := n) hb.1 hb.2
    have t3 := t2.term (c := 1#64) (e := y) (size := 2^(64*(n-2)) * 2^97) s minus bl
      (by rw [bv]; exact bound (c := 1) bb (by omega) (by omega))
      (by rw [bv]; exact less (c := 1) bb (by omega)) (by rw [wide]; omega)
    have t4 := t3.term (c := asif_m64_ln_abs eb) (e := y) (size := 2^(64*(n-2)) * 2^97) s
      (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) tl
      (by rw [tv, ln_abs_toNat]; exact bound tb (abs eb) (by omega))
      (by rw [tv, ln_abs_toNat]; exact less tb (abs eb)) (by rw [wide]; omega)
    rw [tv, ln_abs_toNat, bv, show (1#64).toNat = 1 from rfl, Nat.mul_one] at t4
    rw [show (mb == 0#64) = false by simp [h0], Bool.cond_false]
    refine ⟨t4.lp, t4.lq, ?_, Nat.le_trans t4.le_p (by omega), Nat.le_trans t4.le_q (by omega)⟩
    rw [t4.value]
    simp only [d, lnTotal, lnProduct]
    rw [ite_eq_right h0]
    have sign : sgn (cond (BitVec.slt eb 0#32) (cond (minus == 0#32) 1#32 0#32) minus) *
        (lnRatio n 64 * eb.toInt.natAbs * y.toNat / 2^s.toNat : Nat) = sgn minus *
        (eb.toInt.sign * (lnRatio n 64 * eb.toInt.natAbs * y.toNat / 2^s.toNat : Nat)) := by
      rcases Int.lt_trichotomy eb.toInt 0 with h | h | h
      · rw [show BitVec.slt eb 0#32 = true by simpa [BitVec.slt] using h, Bool.cond_true,
          Int.sign_eq_neg_one_of_neg h]
        by_cases m : minus = 0#32
        · rw [show (minus == 0#32) = true by simp [m], Bool.cond_true, m]
          simp [sgn]
        · rw [show (minus == 0#32) = false by simp [m], Bool.cond_false]
          simp [sgn, m]
      · rw [h]; simp
      · rw [show BitVec.slt eb 0#32 = false by simp [BitVec.slt]; omega, Bool.cond_false,
          Int.sign_eq_one_of_pos h, Int.one_mul]
    rw [sign]
    grind

end AsIf.Math64
