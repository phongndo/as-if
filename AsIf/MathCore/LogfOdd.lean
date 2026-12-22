import AsIf.MathCore.LogfEval
import AsIf.MathCore.LogTools
import AsIf.MathCore.Compare

/-!
`asif_mc_rto_add3` adds three words and rounds once. It makes the last bit of the smaller sum odd when that sum
is inexact, so that no comparison with a midpoint changes.
-/

namespace AsIf.LogTools
open MathCore EFT EFT.Lane Grid Fused Ordered

/-- Two numbers on the same side of every midpoint round to the same word. -/
theorem round_same {v w : Nat} (h : ∀ i < 0x7f800000,
    (mid i < 2*v ∧ mid i < 2*w) ∨ (2*v < mid i ∧ 2*w < mid i)) : round F 1 v = round F 1 w := by
  have cv := round_correct F (show 0 < 1 by decide) v
  have cw := round_correct F (show 0 < 1 by decide) w
  rw [F_inf] at cv cw
  have main {a b : Nat} (ca : round F 1 a ≤ 0x7f800000 ∧ ∀ i < 0x7f800000,
      (i < round F 1 a ↔ Above (1*value F.n i) (1*value F.n (i+1)) i a))
      (cb : round F 1 b ≤ 0x7f800000 ∧ ∀ i < 0x7f800000,
      (i < round F 1 b ↔ Above (1*value F.n i) (1*value F.n (i+1)) i b))
      (h : ∀ i < 0x7f800000, (mid i < 2*a ∧ mid i < 2*b) ∨ (2*a < mid i ∧ 2*b < mid i)) :
      round F 1 a ≤ round F 1 b := by
    apply Nat.le_of_not_lt
    intro lt
    have hi : round F 1 b < 0x7f800000 := by omega
    have x := (ca.2 _ hi).mp lt
    have y := mt (cb.2 _ hi).mpr (Nat.lt_irrefl _)
    have z := h _ hi
    unfold Above at x y
    unfold mid at z
    omega
  exact Nat.le_antisymm (main cv cw h) (main cw cv fun i hi => (h i hi).imp And.symm And.symm)

/-- `X` and `Y` lie strictly between the same neighboring multiples of `2S`. No midpoint of a much larger
number does. -/
theorem round_sticky {a l j : Nat} {X Y L : Int} (big : 2^27*2^j ≤ a) (da : a = 2*2^j*l) {k : Int}
    (hL : L = 2*(2^j : Nat)*k) (x1 : L < X) (x2 : X < L + 2*(2^j : Nat)) (y1 : L < Y) (y2 : Y < L + 2*(2^j : Nat))
    (small : L.natAbs ≤ 2^25*2^j) : round F 1 (a+X).natAbs = round F 1 (a+Y).natAbs := by
  refine round_same fun i _ => ?_
  obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
  have S0 : 0 < 2^j := Nat.pow_pos (by decide)
  by_cases h : j+2 ≤ E
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : mid i = 4*2^j*((2*M+1)*2^r) := by
      rw [em, Nat.pow_add, Nat.pow_add]
      generalize 2^j = S; generalize 2^r = R; grind
    rw [e]
    clear e em
    generalize (2*M+1)*2^r = q at *
    generalize 2^j = S at *
    subst hL da
    -- Compare `q` with `l + k`.
    have e : ((4*S*q : Nat) : Int) - 2*((2*S*l : Nat) : Int) - 2*(2*(S:Int)*k) = 4*S*((q:Int) - l - k) := by
      push_cast; grind
    rcases Int.lt_or_le (l + k) q with c | c
    · have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ q - l - k by omega) (show (0:Int) ≤ 4*S by omega)
      generalize 4*(S:Int)*((q:Int) - l - k) = Z at *
      generalize 2*(S:Int)*k = K at *
      generalize 2*S*l = A at *
      generalize 4*S*q = Q at *
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show (q:Int) - l - k ≤ 0 by omega) (show (0:Int) ≤ 4*S by omega)
      generalize 4*(S:Int)*((q:Int) - l - k) = Z at *
      generalize 2*(S:Int)*k = K at *
      generalize 2*S*l = A at *
      generalize 4*S*q = Q at *
      omega
  · have p : 2^E ≤ 2*2^j := by
      rw [show 2*2^j = 2^(j+1) by rw [Nat.pow_succ, Nat.mul_comm]]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have : mid i ≤ (2^25-1)*(2*2^j) := by
      rw [em]; exact Nat.mul_le_mul (by omega) p
    clear em p da hL
    generalize 2^j = S at *
    generalize mid i = m at *
    omega

/-! The two comparisons in the C function. -/

theorem flt_zero {a : W} (ha : finite a) : flt 0#32 a = decide (0 < val a) := by
  have la := a.isLt
  have fa : a.toNat % 2^31 < 0x7f800000 := by
    have := ha; unfold finite at this; rwa [F_sign, F_inf] at this
  have wa := word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  have wz := word_of_nonnan F (d := (0#32 : W).toNat) (by decide) (by decide)
  unfold flt ordLt
  rw [wa, wz, val_signed]
  unfold signed zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  have mn := value_le (i := m) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at mn
  rw [Bool.eq_iff_iff]
  by_cases ga : 2^31 ≤ a.toNat <;> simp [ga] <;> omega

theorem feq_zero {a : W} (ha : finite a) : feq a 0#32 = decide (val a = 0) := by
  have la := a.isLt
  have fa : a.toNat % 2^31 < 0x7f800000 := by
    have := ha; unfold finite at this; rwa [F_sign, F_inf] at this
  have wa := word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega) (by rw [F_sign, F_inf]; omega)
  have wz := word_of_nonnan F (d := (0#32 : W).toNat) (by decide) (by decide)
  unfold feq ordEq
  rw [wa, wz, val_signed]
  unfold signed zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  have mn := value_le (i := m) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at mn
  rw [Bool.eq_iff_iff]
  by_cases ga : 2^31 ≤ a.toNat <;> simp [ga] <;> omega

/-- The number `x` rounds to the word `k`, but is not equal to it. The neighbors of the odd word `n` next to
`x` surround both. -/
theorem odd_neighbors {x k : Nat} (h : round F 1 x = k) (hk : k < 0x7f800000) (ne : x ≠ value F.n k) :
    ∃ n j q : Nat, n = (if k % 2 = 1 then k else if value F.n k < x then k+1 else k-1) ∧
      n < 0x7f800000 ∧ 2 ≤ k ∧ value F.n n = 2^j*(2*q+1) ∧ 2^j*(2*q) < x ∧ x < 2^j*(2*q+2) ∧ 2^22 ≤ q ∧ q < 2^23 := by
  have c := round_correct F (show 0 < 1 by decide) x
  rw [F_inf, h] at c
  have up := mt (c.2 k hk).mpr (Nat.lt_irrefl _)
  have k24 : 2^24 ≤ k := by
    apply Nat.le_of_not_lt
    intro lt
    have v := value_low lt
    have v1 : value F.n (k+1) = k+1 := by
      by_cases e : k+1 = 2^24
      · rw [e]; decide +kernel
      · exact value_low (by omega)
    unfold Above at up
    rw [v, v1] at up
    rw [v] at ne
    rcases Nat.eq_zero_or_pos k with z | z
    · omega
    · have down := (c.2 (k-1) (by omega)).mp (by omega)
      unfold Above at down
      rw [show k-1+1 = k by omega, v, value_low (by omega : k-1 < 2^24)] at down
      omega
  have down := (c.2 (k-1) (by omega)).mp (by omega)
  unfold Above at up down
  rw [show k-1+1 = k by omega] at down
  have s1 := value_strict (show k-1 < k by omega)
  have s2 := value_strict (show k < k+1 by omega)
  -- The odd word and its neighbors.
  have key {n : Nat} (odd : n % 2 = 1) (big : 2^23 ≤ n) (lt : n < 0x7f800000) (l : value F.n (n-1) < x)
      (r : x < value F.n (n+1)) : ∃ j q : Nat, value F.n n = 2^j*(2*q+1) ∧ 2^j*(2*q) < x ∧ x < 2^j*(2*q+2) ∧
        2^22 ≤ q ∧ q < 2^23 := by
    have vn := value_fields big
    have vl := value_fields (show 2^23 ≤ n-1 by omega)
    have vr : value F.n (n+1) = value F.n n + 2^(n/2^23-1) := by
      rw [step (by decide)]; rfl
    rw [show (n-1)/2^23 = n/2^23 by omega, show (n-1) % 2^23 = n % 2^23 - 1 by omega] at vl
    refine ⟨n/2^23-1, (2^23 + n % 2^23)/2, ?_, ?_, ?_, by omega, by omega⟩
    · rw [vn, Nat.mul_comm]; congr 1; omega
    · refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) l
      rw [vl, Nat.mul_comm]; congr 1; omega
    · refine Nat.lt_of_lt_of_le r (Nat.le_of_eq ?_)
      rw [vr, vn, Nat.mul_comm, ← Nat.mul_succ]
      congr 1; omega
  by_cases odd : k % 2 = 1
  · obtain ⟨j, q, r⟩ := key odd (by omega) hk (by omega) (by omega)
    exact ⟨k, j, q, by rw [ite_eq_left odd], hk, by omega, r⟩
  · by_cases above : value F.n k < x
    · have s3 := value_strict (show k+1 < k+1+1 by omega)
      obtain ⟨j, q, r⟩ := key (n := k+1) (by omega) (by omega) (by omega) (by simpa using above) (by omega)
      exact ⟨k+1, j, q, by rw [ite_eq_right odd, ite_eq_left above], by omega, by omega, r⟩
    · have s3 := value_strict (show k-1-1 < k-1 by omega)
      obtain ⟨j, q, r⟩ := key (n := k-1) (by omega) (by omega) (by omega) (by omega)
        (by rw [show k-1+1 = k by omega]; omega)
      exact ⟨k-1, j, q, by rw [ite_eq_right odd, ite_eq_right above], by omega, by omega, r⟩

/-- The word `t`, or the next one towards `t+e` if `t` is even and `e` is not zero. -/
def odded (t e : W) : W := cond (!(feq e 0#32))
  (cond (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32))
    (cond ((flt 0#32 t) == (flt 0#32 e)) (t + 1#32) (t - 1#32)) t) t

theorem rto_odded (a b c : W) : asif_mc_rto_add3 a b c =
    fadd a (odded (asif_df_2sum b c).hi (asif_df_2sum b c).lo) := by
  unfold asif_mc_rto_add3 odded
  dsimp only
  generalize asif_df_2sum b c = t
  cases (!(feq t.lo 0#32)) <;>
    cases (((t.hi &&& 1#32) == 0#32) && ((t.hi &&& 0x7fffffff#32) != 0#32)) <;>
    cases ((flt 0#32 t.hi) == (flt 0#32 t.lo)) <;> rfl

/-- What `odded` does to an inexact sum. -/
theorem odded_sound {t e : W} {X : Int} (ft : finite t) (fe : finite e) (r : RN F X (val t))
    (he : val t + val e = X) (ne : val e ≠ 0) : finite (odded t e) ∧ ∃ (j : Nat) (k : Int),
      2*(2^j : Nat)*k < X ∧ X < 2*(2^j : Nat)*k + 2*(2^j : Nat) ∧ 2*(2^j : Nat)*k < val (odded t e) ∧
      val (odded t e) < 2*(2^j : Nat)*k + 2*(2^j : Nat) ∧ (2*(2^j : Nat)*k).natAbs ≤ 2^24*2^j ∧
      2^23*2^j ≤ X.natAbs := by
  have lt := t.isLt
  have hk : t.toNat % 2^31 < 0x7f800000 := by
    have := ft; unfold finite at this; rwa [F_sign, F_inf] at this
  have c := val_code t
  have mag := r.mag
  have code : round F 1 X.natAbs = t.toNat % 2^31 := value_inj (mag.trans c.1)
  have pos := r.pos
  have neg := r.neg
  have ne' : X.natAbs ≠ value F.n (t.toNat % 2^31) := by rw [← c.1]; omega
  obtain ⟨n, j, q, hn, ni, k2, vn, l, u, q1, q2⟩ := odd_neighbors code hk ne'
  have big : 0 < value F.n (t.toNat % 2^31) := by
    have := value_strict (show 0 < t.toNat % 2^31 by omega); omega
  -- The word.
  have w : (odded t e).toNat = n + t.toNat/2^31*2^31 := by
    unfold odded
    rw [feq_zero fe, decide_eq_false ne, Bool.not_false, cond_t, flt_zero ft, flt_zero fe]
    have m1 : ((t &&& 1#32) == 0#32) = decide (t.toNat % 2 = 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, and_low t (k := 1) rfl]; rfl
    have m2 : ((t &&& 0x7fffffff#32) != 0#32) = true := by
      rw [bne_iff_ne, Ne, ← BitVec.toNat_inj, mag_eq]
      change ¬ _ = 0; omega
    rw [m1, m2, Bool.and_true]
    by_cases odd : t.toNat % 2 = 0
    · rw [decide_eq_true odd, cond_t]
      rw [ite_eq_right (by omega)] at hn
      by_cases above : value F.n (t.toNat % 2^31) < X.natAbs
      · rw [ite_eq_left above] at hn
        have s : (decide (0 < val t) == decide (0 < val e)) = true := by
          rw [beq_iff_eq, decide_eq_decide]; omega
        rw [s, cond_t, BitVec.toNat_add, show (1#32 : W).toNat = 1 from rfl]
        omega
      · rw [ite_eq_right above] at hn
        have s : (decide (0 < val t) == decide (0 < val e)) = false := by
          rw [beq_eq_false_iff_ne, Ne, decide_eq_decide]; omega
        rw [s, cond_f, BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl]
        omega
    · rw [decide_eq_false odd, cond_f]
      rw [ite_eq_left (by omega)] at hn
      omega
  have mod : (odded t e).toNat % 2^31 = n := by rw [w]; omega
  have cu := val_code (odded t e)
  rw [mod, vn] at cu
  refine ⟨by unfold finite; rw [F_sign, F_inf, mod]; exact ni, ?_⟩
  have S0 : 0 < 2^j := Nat.pow_pos (by decide)
  have e1 : 2^j*(2*q) = 2*(2^j*q) := by grind
  have e2 : 2^j*(2*q+1) = 2*(2^j*q) + 2^j := by grind
  have e3 : 2^j*(2*q+2) = 2*(2^j*q) + 2*2^j := by grind
  have b1 := Nat.mul_le_mul_left (2^j) q1
  have b2 := Nat.mul_le_mul_left (2^j) (show q+1 ≤ 2^23 from q2)
  rw [Nat.mul_succ] at b2
  rw [e2] at cu
  rw [e1] at l
  rw [e3] at u
  clear e1 e2 e3 vn hn
  by_cases s : 2^31 ≤ t.toNat
  · have t0 := c.2.2 s
    have u0 := cu.2.2 (by omega)
    refine ⟨j, -(q+1 : Nat), ?_⟩
    have : 2*((2^j : Nat) : Int)*(-((q+1 : Nat) : Int)) = -(2*(2^j*q : Nat)) - 2*(2^j : Nat) := by push_cast; grind
    rw [this]
    generalize 2^j*q = Q at *
    generalize 2^j = S at *
    omega
  · have t0 := c.2.1 (by omega)
    have u0 := cu.2.1 (by omega)
    refine ⟨j, q, ?_⟩
    have : 2*((2^j : Nat) : Int)*(q : Int) = 2*(2^j*q : Nat) := by push_cast; grind
    rw [this]
    generalize 2^j*q = Q at *
    generalize 2^j = S at *
    omega

/-- **The sum of three words is rounded once** if the first word is much larger than the others. -/
theorem rto_sum {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c)
    (small : 32*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs) (a0 : val a ≠ 0)
    (lim : (val a).natAbs ≤ 2^240) :
    let S := val a + val b + val c
    S ≠ 0 ∧ (asif_mc_rto_add3 a b c).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      round F 1 S.natAbs ≤ 0x7f800000 := by
  have ad := add_near fb fc rfl (by
    have : (2:Nat)^240 ≤ 2^(0+250) := Nat.pow_le_pow_right (by decide) (by decide)
    omega)
  have re := residual_near fb fc (by omega) (by omega)
  rw [rto_odded, show asif_df_2sum b c = ⟨add b c, residual b c⟩ from rfl]
  dsimp only
  have best := ad.2.1.best (Fits.zero F)
  have rn := ad.2.1
  have ex : val (add b c) + val (residual b c) = val b + val c := by omega
  have xs : 32*(val b + val c).natAbs ≤ (val a).natAbs := by omega
  rw [show val a + val b + val c = val a + (val b + val c) by omega]
  generalize val b + val c = X at *
  have fin (u : W) (fu : finite u) (ne : val a + val u ≠ 0)
      (same : round F 1 (val a + X).natAbs = round F 1 (val a + val u).natAbs)
      (sign : val a + X < 0 ↔ val a + val u < 0) :
      (fadd a u).toNat = round F 1 (val a + X).natAbs + (if val a + X < 0 then 2^31 else 0) ∧
        round F 1 (val a + X).natAbs ≤ 0x7f800000 := by
    have := sum_code fa fu ne
    rw [same]
    by_cases s : val a + X < 0
    · rw [ite_eq_left s]; rwa [ite_eq_left (sign.mp s)] at this
    · rw [ite_eq_right s]; rwa [ite_eq_right (mt sign.mpr s)] at this
  refine ⟨by omega, ?_⟩
  by_cases e0 : val (residual b c) = 0
  · have : odded (add b c) (residual b c) = add b c := by
      unfold odded
      rw [feq_zero re.1, decide_eq_true e0]; rfl
    rw [this]
    have : val (add b c) = X := by omega
    exact fin _ ad.1 (by omega) (by rw [this]) (by rw [this])
  obtain ⟨fu, j, k, x1, x2, u1, u2, small', low⟩ := odded_sound ad.1 re.1 rn ex e0
  generalize odded (add b c) (residual b c) = u at *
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
  · have := round_sticky (X := X) (Y := val u) big hl rfl x1 x2 u1 u2 (by omega)
    rwa [Int.natAbs_of_nonneg (Int.le_of_lt s)] at this
  · have n : 2*((2^j : Nat) : Int)*(-(k+1)) = -(2*((2^j : Nat) : Int)*k) - 2*(2^j : Nat) := by grind
    have := round_sticky (X := -X) (Y := -val u) (k := -(k+1)) big hl rfl (by omega) (by omega) (by omega) (by omega)
      (by omega)
    rw [show ((val a).natAbs : Int) = -val a by omega] at this
    rwa [show -val a + -X = -(val a + X) by omega, show -val a + -val u = -(val a + val u) by omega,
      Int.natAbs_neg, Int.natAbs_neg] at this

end AsIf.LogTools
