import AsIfReal.Math64.DdRound
import AsIfReal.Math64.Exp
import AsIf.Math64.Source.PowCore

/-!
**The exponential of pow.** `asif_m64_pow_exp` takes `t` in two words with a small error, and gives
the rounding of `e^t` or both neighbors.
-/

namespace AsIfReal.Math64.PowExp
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real
open ExpCore (near_trans size_add)
open DdRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- `t = n*log 2/128 + r` with `r` in two words. -/
theorem reduce {t : Sdd} (f1 : finite t.hi) (f2 : finite t.lo) (h : |real64 t.hi| ≤ 746)
    (l : |real64 t.lo| ≤ 1/10^12) :
    let k := drint (dmul t.hi 0x40671547652b82fe#64)
    let r := asif_m64_fast_two_sum (dsub t.hi (dmul k 0x3f762e42fefa0000#64))
      (dfma k (dneg 0x3d0cf79abc9e3b3a#64) t.lo)
    ∃ n : ℤ, (d2i32 k).toInt = n ∧ |n| ≤ 137800 ∧ finite r.hi ∧ finite r.lo ∧
      |real64 r.hi| ≤ 0.00271 ∧ |real64 r.lo| ≤ 1/2^61 ∧
      |real64 r.hi + real64 r.lo - (realDD t - n*(log 2/128))| ≤ 1/2^78 := by
  intro k r
  obtain ⟨n, fk, hk, n1, fa, ha, near, m3, m2⟩ := Exp.head f1 h
  have p2 := Exp.parts.2.1
  have n2 := abs_le.mp n1
  have m4 := (abs_add_le _ _).trans (add_le_add m3 l)
  obtain ⟨ft, ht⟩ := ExpCore.fma_op fk (b := dneg 0x3d0cf79abc9e3b3a#64) (c := t.lo)
    (M := 1.7731/10^9 + 1/10^12) (by unfold finite; decide) f2 (by rw [hk, p2]; exact m4)
    (by norm_num)
  rw [hk, p2] at ht
  obtain ⟨g1, g2, h1, h2, h3⟩ := Exp.pair fa ft near (ht.trans (by norm_num))
    (m4.trans (by norm_num))
  refine ⟨n, d2i32_int hk (by omega) (by omega), n1, g1, g2, h1, h2, ?_⟩
  rw [ha] at h3
  have h4 : |real64 t.hi - n*(47632711549/2^43) + (n * -(0x1cf79abc9e3b3a/2^99) + real64 t.lo) -
      (realDD t - n*(log 2/128))| ≤ 137800 * (1/2^99) := by
    rw [show real64 t.hi - n*(47632711549/2^43) + (n * -(0x1cf79abc9e3b3a/2^99) + real64 t.lo) -
      (realDD t - n*(log 2/128)) = real64 t.hi - n*(47632711549/2^43) +
        n * -(0x1cf79abc9e3b3a/2^99) - (real64 t.hi - n*(log 2/128)) by unfold realDD; ring]
    exact m2
  exact (near_trans h3 h4).trans (by norm_num)

/-- The core relative to its value, for a remainder `u` with an error of `0.8203 * 2^-66`. -/
theorem core {rh rl : W64} {j : W} {u : ℝ} (fh : finite rh) (fl : finite rl)
    (hx : |real64 rh| ≤ 0.00271) (hy : |real64 rl| ≤ 1/2^61) (hj : j.toNat < 128)
    (near : |real64 rh + real64 rl - u| ≤ 0.8203/2^66) :
    Approx (1/2^17) (9/10/2^66) (asif_m64_exp_core rh rl j) ((2:ℝ)^((j.toNat:ℝ)/128) * exp u) ∧
      0.99 ≤ (2:ℝ)^((j.toNat:ℝ)/128) * exp u ∧ (2:ℝ)^((j.toNat:ℝ)/128) * exp u ≤ 2 := by
  obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ExpCore.core_spec fh fl hx hy hj
  obtain ⟨T2, T1⟩ := ExpStep.entry_lt hj
  generalize asif_m64_exp_core rh rl j = p at *
  generalize (2:ℝ)^((j.toNat:ℝ)/128) = T at *
  have s := size_add hx hy
  generalize real64 rh + real64 rl = s' at *
  have u1 : |u| ≤ 0.00272 := by
    have := (abs_sub _ _).trans (add_le_add s near)
    rw [sub_sub_cancel] at this
    exact this.trans (by norm_num)
  obtain ⟨u2, u3⟩ := abs_le.mp u1
  have e1 := add_one_le_exp u
  have e2 := add_one_le_exp (-u)
  have e3 : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have e4 : exp u ≤ 1.0028 := by
    have : exp u * 0.99728 ≤ 1 := by
      rw [← e3]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    linarith
  have d : |exp (s' - u) - 1| ≤ 0.82031/2^66 := by
    have q := abs_exp_sub_one_sub_id_le (near.trans (by norm_num))
    have sq : (s' - u)^2 ≤ (0.8203/2^66)^2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) near 2
    have := (abs_add_le _ _).trans (add_le_add (q.trans sq) near)
    rw [sub_add_cancel] at this
    exact this.trans (by norm_num)
  have V0 : 0.99728*T ≤ T * exp u := by nlinarith
  have V1 : T * exp u ≤ 2 := by nlinarith
  have m : |T * exp s' - T * exp u| ≤ T * exp u * (0.82031/2^66) := by
    rw [show T * exp s' - T * exp u = T * exp u * (exp (s' - u) - 1) by
      rw [mul_sub, mul_assoc, ← exp_add, add_sub_cancel, mul_one], abs_mul,
      abs_of_nonneg (show 0 ≤ T * exp u by linarith)]
    exact mul_le_mul_of_nonneg_left d (by linarith)
  have h5 := near_trans h4 m
  refine ⟨⟨⟨⟨f1, f2⟩, ?_⟩, ?_⟩, by linarith, V1⟩
  · rw [abs_of_nonneg (show 0 ≤ real64 p.hi by linarith)]
    linarith
  · rw [abs_of_nonneg (show 0 ≤ T * exp u by linarith)]
    unfold realDD
    linarith

theorem point_four : point .binary64 (1025*2^52) = 4 := by
  rw [PowerRound.point_normal (by norm_num) (by norm_num)]
  norm_num

/-- Results from the midpoint above the largest number on. -/
theorem nearest_top {v : ℝ} (h : cut .binary64 0x7fefffffffffffff ≤ v) :
    Nearest64 v 0x7ff0000000000000#64 := by
  refine ⟨le_of_eq rfl, fun i hi => ⟨fun _ => ?_, fun _ => hi⟩⟩
  have hi : i < 0x7ff0000000000000 := hi.trans_eq (by decide +kernel)
  rcases Nat.lt_or_ge i 0x7fefffffffffffff with l | g
  · exact .inl ((cut_lt_point l).trans ((point_lt_cut _).trans_le h))
  · obtain rfl : i = 0x7fefffffffffffff := by omega
    rcases h.lt_or_eq with a | a
    · exact .inl a
    · exact .inr ⟨a, by norm_num⟩

/-- **Moving a rounding by a power of two**, up to infinity. -/
theorem shift {V : ℝ} {g : Sguess} {e : W} (h : Right V g) (V1 : 0.99 ≤ V) (V2 : V ≤ 2)
    (e1 : -1021 ≤ e.toInt) (e2 : e.toInt ≤ 1100) :
    Right (2^e.toInt * V) (cond (BitVec.ule 0x7ff0000000000000#64
        (g.c + BitVec.signExtend 64 e <<< 52)) (Sguess.mk 0x7ff0000000000000#64 1#32)
      (Sguess.mk (g.c + BitVec.signExtend 64 e <<< 52) g.sure)) := by
  have low {j : ℕ} (hj : j ≤ 1022*2^52) : cut .binary64 j < V :=
    (cut_lt_point (show j < 1022*2^52 + 2^51 by omega)).trans_le (by
      rw [PowerRound.point_normal (by norm_num) (by norm_num)]; norm_num; linarith)
  have high {j : ℕ} (hj : 1025*2^52 ≤ j) : V < point .binary64 j :=
    lt_of_lt_of_le (by rw [point_four]; linarith) (point_le hj)
  -- the code is between those of 1/2 and 4
  have c1 : 1022*2^52 < g.c.toNat := by
    by_cases s : g.sure = 0#32
    · by_contra n
      have := (h.2 s).2.2
      have := this.trans_le (point_le (show g.c.toNat + 1 ≤ 1022*2^52 + 1 by omega))
      have := this.trans (point_lt_cut _)
      have := this.trans (cut_lt_point (show 1022*2^52 + 1 < 1022*2^52 + 2^51 by norm_num))
      rw [PowerRound.point_normal (by norm_num) (by norm_num)] at this
      norm_num at this
      linarith
    · exact (((h.1 s).2 (1022*2^52) (by decide +kernel)).mpr (.inl (low le_rfl)))
  have c2 : g.c.toNat ≤ 1025*2^52 := by
    by_cases s : g.sure = 0#32
    · by_contra n
      exact absurd ((h.2 s).2.1.trans (high (j := g.c.toNat) (by omega))) (lt_irrefl _)
    · by_contra n
      have := ((h.1 s).2 (1025*2^52) (by decide +kernel)).mp (by omega)
      have hh := (high (j := 1025*2^52) le_rfl).trans (point_lt_cut _)
      rcases this with a | ⟨a, -⟩ <;> linarith
  -- the word is the sum
  have sum : ((g.c + BitVec.signExtend 64 e <<< 52).toNat : ℤ) = g.c.toNat + e.toInt*2^52 := by
    have a : (BitVec.signExtend 64 e).toInt = e.toInt := BitVec.toInt_signExtend_of_le (by norm_num)
    have n := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 e)
    have lt := (BitVec.signExtend 64 e).isLt
    rw [a] at n
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    generalize (BitVec.signExtend 64 e).toNat = j at *
    split at n <;> omega
  generalize g.c + BitVec.signExtend 64 e <<< 52 = c at *
  generalize e.toInt = k at *
  have p : (0:ℝ) < 2^k := by positivity
  have inf : Format.binary64.inf = 0x7ff0000000000000 := by decide +kernel
  cases o : BitVec.ule 0x7ff0000000000000#64 c with
  | true =>
    have o : 0x7ff0000000000000 ≤ c.toNat := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq] at o; exact o
    refine ⟨fun _ => ?_, fun h => absurd (show 1#32 = 0#32 from h) (by decide)⟩
    by_cases k0 : k ≤ 1024
    · apply nearest_top
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (i:ℤ) = 0x7fefffffffffffff - k*2^52 :=
        ⟨(0x7fefffffffffffff - k*2^52).toNat, by omega⟩
      rw [PowerRound.cut_shift (i := i) (k := k) (by push_cast; omega) (by omega) (by norm_num)
        (by omega) (by norm_num), mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ p.le
      by_cases s : g.sure = 0#32
      · exact ((cut_lt_point (show i < g.c.toNat by omega)).trans (h.2 s).2.1).le
      · rcases ((h.1 s).2 i (by rw [inf]; omega)).mp (by omega) with a | ⟨a, -⟩
        · exact a.le
        · exact a.le
    · apply ExpStep.nearest_inf
      calc (2:ℝ)^1024 = 2^(1024:ℤ) := (zpow_natCast _ _).symm
        _ ≤ 2^(k - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2^k*(1/2) := by rw [zpow_sub_one₀ (by norm_num)]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) p.le
  | false =>
    have o : c.toNat < 0x7ff0000000000000 := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not] at o; exact not_le.mp o
    rw [mul_comm]
    refine ⟨fun s => ?_, fun s => ?_⟩
    · change Nearest .binary64 (V * 2^k) c.toNat
      exact PowerRound.nearest_shift sum (by omega) (by omega) (by omega) (by omega) (h.1 s)
    · obtain ⟨-, a, b⟩ := h.2 s
      refine ⟨o, ?_, ?_⟩
      · change point .binary64 c.toNat < _
        rw [PowerRound.point_shift sum (by omega) (by omega) (by omega) (by omega)]
        exact mul_lt_mul_of_pos_right a p
      · change _ < point .binary64 (c.toNat + 1)
        rw [PowerRound.point_shift (i := g.c.toNat + 1) (k := k) (by push_cast; omega) (by omega)
          (by omega) (by omega) (by omega)]
        exact mul_lt_mul_of_pos_right b p

/-- **The exponential.** -/
theorem pow_exp {t : Sdd} {T : ℝ} (f1 : finite t.hi) (f2 : finite t.lo)
    (h : |real64 t.hi| ≤ 745.3) (l : |real64 t.lo| ≤ 1/2^50*|real64 t.hi|)
    (near : |realDD t - T| ≤ 0.82/2^66) : Right (exp T) (asif_m64_pow_exp t) := by
  unfold asif_m64_pow_exp
  extract_lets k w r p e g c
  obtain ⟨n, hw, n1, g1, g2, h1, h2, h3⟩ := reduce f1 f2 (h.trans (by norm_num))
    (l.trans (by norm_num; linarith))
  have hw : w.toInt = n := hw
  have g1 : finite r.hi := g1
  have g2 : finite r.lo := g2
  have h1 : |real64 r.hi| ≤ _ := h1
  have h2 : |real64 r.lo| ≤ _ := h2
  have h3 : |real64 r.hi + real64 r.lo - _| ≤ _ := h3
  obtain ⟨j1, j2, j3⟩ := ExpStep.split_word hw
  have n1 := abs_le.mp n1
  have near' : |realDD t - n*(log 2/128) - (T - n*(log 2/128))| ≤ 0.82/2^66 := by
    rw [sub_sub_sub_cancel_right]; exact near
  obtain ⟨a, V1, V2⟩ := core (u := T - n*(log 2/128)) g1 g2 h1 h2 j3
    ((near_trans h3 near').trans (by norm_num))
  have value : exp T = 2^e.toInt * ((2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) *
      exp (T - n*(log 2/128))) := by
    have two (t : ℝ) : (2:ℝ)^t = exp (log 2 * t) := rpow_def_of_pos (by norm_num) t
    rw [show e.toInt = n/128 from j2, ← rpow_intCast, two, two, ← exp_add, ← exp_add]
    congr 1
    have a : (((w &&& 127#32).toNat : ℤ) : ℝ) = ((n % 128 : ℤ) : ℝ) := by rw [j1]
    have b : (n:ℝ) = 128 * ((n/128 : ℤ) : ℝ) + ((n%128 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 128).symm
    rw [Int.cast_natCast] at a
    rw [a, b]
    ring
  have a : Approx (1/2^17) (9/10/2^66) p _ := a
  have e1 : e.toInt = n/128 := j2
  rw [value]
  generalize (2:ℝ)^(((w &&& 127#32).toNat:ℝ)/128) * exp (T - n*(log 2/128)) = V at *
  have b66 : (66#32).toNat = 66 := rfl
  have lo : (1:ℝ)/2^899 ≤ V := by
    refine le_trans ?_ V1
    rw [div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ 2^899/2 := by
      rw [show 899 = 898 + 1 from rfl, pow_succ, mul_div_cancel_right₀ _ (by norm_num)]
      exact one_le_pow₀ (by norm_num)
    linarith
  have top : V ≤ 2^1000 := V2.trans (by
    calc (2:ℝ) = 2^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num))
  cases s : BitVec.slt e (-1021#32) with
  | true =>
    have s : e.toInt < -1021 := by
      rw [BitVec.slt_eq_decide, decide_eq_true_eq] at s; exact s
    refine code_right (bits := 66#32) (by rw [b66]; exact a) (by norm_num) (by decide) (by decide)
      lo top (by omega) (by omega) ?_
    have : (2:ℝ)^e.toInt ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have p : (0:ℝ) < 2^e.toInt := by positivity
    calc _ ≤ 1*2*(1 + 1/2^54 : ℝ) := by gcongr
      _ ≤ 2^2 := by norm_num
      _ ≤ 2^1024 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  | false =>
    have s : -1021 ≤ e.toInt := by
      rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at s; exact not_lt.mp s
    have near : Right V g := near_right (p := p) (κ := 1/2^17) (bits := 66#32)
      (by rw [b66]; exact a) (by norm_num) (by rw [b66]; norm_num) (by decide) (by decide) lo top
    have done := shift near V1 V2 s (by omega)
    rw [Bool.cond_false]
    exact done

end AsIfReal.Math64.PowExp
