import AsIfReal.TrigSmall
import AsIf.MathCore.TrigSep

/-!
**Separation.** No binary32 number lies within `2^-30` of a nonzero multiple of `π/2`. Per binade, the
convergents of `AsIf.MathCore.TrigSep` give the bound `sep_binade`. The closest number is
`16367173*2^72`, about `2^-29.2` from a multiple of `π/2`.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.MathCore AsIf.EFT.Lane AsIfReal Real

set_option exponentiation.threshold 1000
set_option maxRecDepth 10000

/-- **Best approximation.** For two consecutive convergents `p0/q0`, `p1/q1` of `c/β` on both sides,
no denominator `0 < M < q1` comes closer than `q0`. -/
theorem best_approx {c β : ℝ} {p0 p1 q0 q1 M K : ℤ} (det : p1*q0 - p0*q1 = 1 ∨ p1*q0 - p0*q1 = -1)
    (h0 : 0 < q0) (h1 : q0 < q1) (opp : ((q0:ℝ)*c - p0*β) * ((q1:ℝ)*c - p1*β) ≤ 0) (hM : 0 < M)
    (hM1 : M < q1) : |(q0:ℝ)*c - p0*β| ≤ |(M:ℝ)*c - K*β| := by
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℤ, p1*q0 - p0*q1 = s ∧ s*s = 1 := by
    rcases det with d | d
    · exact ⟨1, d, rfl⟩
    · exact ⟨-1, d, rfl⟩
  have hMab : M = s*(M*p1 - K*q1)*q0 + s*(K*q0 - M*p0)*q1 := by
    have : s*(M*p1 - K*q1)*q0 + s*(K*q0 - M*p0)*q1 = M*(s*(p1*q0 - p0*q1)) := by ring
    rw [this, hs, hs2, mul_one]
  have hKab : K = s*(M*p1 - K*q1)*p0 + s*(K*q0 - M*p0)*p1 := by
    have : s*(M*p1 - K*q1)*p0 + s*(K*q0 - M*p0)*p1 = K*(s*(p1*q0 - p0*q1)) := by ring
    rw [this, hs, hs2, mul_one]
  generalize s*(M*p1 - K*q1) = a at hMab hKab
  generalize s*(K*q0 - M*p0) = b at hMab hKab
  have e : (M:ℝ)*c - K*β = a*((q0:ℝ)*c - p0*β) + b*((q1:ℝ)*c - p1*β) := by
    rw [hMab, hKab]; push_cast; ring
  rw [e]
  generalize (q0:ℝ)*c - p0*β = f0 at opp ⊢
  generalize (q1:ℝ)*c - p1*β = f1 at opp ⊢
  have key {u v : ℝ} (h : 0 ≤ u * v) : |u| ≤ |u + v| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]; nlinarith [sq_nonneg v]
  have one {a : ℤ} (ha : a ≠ 0) : |f0| ≤ |(a:ℝ)*f0| := by
    rw [abs_mul]
    have : (1:ℝ) ≤ |(a:ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
    nlinarith [abs_nonneg f0]
  have same {a b : ℤ} (hab : a*b ≤ 0) : 0 ≤ (a:ℝ)*f0*((b:ℝ)*f1) := by
    have : (a:ℝ)*(b:ℝ) ≤ 0 := by exact_mod_cast hab
    rw [show (a:ℝ)*f0*((b:ℝ)*f1) = ((a:ℝ)*b)*(f0*f1) by ring]
    exact mul_nonneg_of_nonpos_of_nonpos this opp
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have ha : 0 < a := by
      by_contra ha; have ha := not_lt.mp ha; nlinarith
    exact (one ha.ne').trans (key (same (by nlinarith)))
  · subst hb
    have ha : a ≠ 0 := by rintro rfl; omega
    simpa using one ha
  · have b1 : 1 ≤ b := hb
    have ha : a < 0 := by
      by_contra ha; have ha := not_lt.mp ha; nlinarith
    exact (one ha.ne).trans (key (same (by nlinarith)))

/-- `sepF` is `(q 2^(E+1) - p π) 2^353` up to `|p| 2^33`. -/
theorem sepF_near (e q : ℕ) (p : ℤ) :
    |((q:ℝ) * (2^e/2^23) - p * π) * 2^353 - (sepF e q p : ℝ)| ≤ |(p:ℝ)| * 2^33 := by
  have pn := pi_near
  unfold piT at pn
  push_cast at pn
  have e1 : ((q:ℝ) * (2^e/2^23) - p * π) * 2^353 - (sepF e q p : ℝ) =
      -(p:ℝ) * (π - (pi330:ℝ)/2^330) * 2^353 := by
    unfold sepF; push_cast; rw [pow_add]; ring
  rw [e1, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2^353)]
  calc |(p:ℝ)| * |π - (pi330:ℝ)/2^330| * 2^353 ≤ |(p:ℝ)| * (1/2^320) * 2^353 := by gcongr
    _ = |(p:ℝ)| * 2^33 := by ring

theorem sep_sign {u : ℝ} {F p : ℤ} (near : |u - F| ≤ |(p:ℝ)| * 2^33) (big : p.natAbs * 2^33 < F.natAbs) :
    (0 < F → 0 < u) ∧ (F < 0 → u < 0) ∧ (((F.natAbs - p.natAbs * 2^33 : ℕ) : ℝ) ≤ |u|) := by
  have pa : |(p:ℝ)| = (p.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have fa : |(F:ℝ)| = (F.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have big' : (p.natAbs : ℝ) * 2^33 < F.natAbs := by exact_mod_cast big
  rw [pa, abs_le] at near
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have : (F:ℝ) = F.natAbs := by rw [← fa, abs_of_pos (by exact_mod_cast h)]
    linarith [near.1]
  · have : (F:ℝ) = -F.natAbs := by rw [← fa, abs_of_neg (by exact_mod_cast h)]; ring
    linarith [near.2]
  · rw [Nat.cast_sub big.le]; push_cast
    rcases le_or_gt 0 (F:ℝ) with h | h
    · rw [← fa, abs_of_nonneg h]; linarith [le_abs_self u, near.1]
    · rw [← fa, abs_of_neg h]; linarith [neg_abs_le u, near.2]

/-- **One binade.** A good row bounds `|M 2^(E+1) - K π|`, `E = e - 24`, for all `0 < M < 2^24`. -/
theorem sep_row {e : ℕ} {r : SepRow} (h : sepOk e r = true) {M : ℕ} (hM : 0 < M) (hM1 : M < 2^24) (K : ℤ) :
    (sepLo e r : ℝ)/2^353 ≤ |(M:ℝ) * (2^e/2^23) - K * π| := by
  unfold sepOk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨q0p, q01⟩, q1b⟩, det⟩, b0⟩, b1⟩, sg⟩ := h
  obtain ⟨s0p, s0n, s0l⟩ := sep_sign (sepF_near e r.q0 r.p0) b0
  obtain ⟨s1p, s1n, -⟩ := sep_sign (sepF_near e r.q1 r.p1) b1
  have F0 : sepF e r.q0 r.p0 ≠ 0 := by intro z; rw [z] at b0; simp at b0
  have F1 : sepF e r.q1 r.p1 ≠ 0 := by intro z; rw [z] at b1; simp at b1
  have P : (0:ℝ) < 2^353 := by positivity
  have pos {u : ℝ} (h : 0 < u * 2^353) : 0 < u :=
    lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h) P.le
  have neg {u : ℝ} (h : u * 2^353 < 0) : u < 0 :=
    lt_of_mul_lt_mul_right (by rw [zero_mul]; exact h) P.le
  have opp : (((r.q0:ℤ):ℝ) * (2^e/2^23) - r.p0*π) * (((r.q1:ℤ):ℝ) * (2^e/2^23) - r.p1*π) ≤ 0 := by
    push_cast
    rcases lt_or_gt_of_ne F0 with n0 | p0
    · have p1 : 0 < sepF e r.q1 r.p1 := by
        rcases lt_or_gt_of_ne F1 with n1 | p1
        · exfalso; rw [decide_eq_true n0, decide_eq_true n1] at sg; exact absurd sg (by decide)
        · exact p1
      exact mul_nonpos_of_nonpos_of_nonneg (neg (s0n n0)).le (pos (s1p p1)).le
    · have n1 : sepF e r.q1 r.p1 < 0 := by
        rcases lt_or_gt_of_ne F1 with n1 | p1
        · exact n1
        · exfalso
          rw [decide_eq_false (not_lt.mpr p0.le), decide_eq_false (not_lt.mpr p1.le)] at sg
          exact absurd sg (by decide)
      exact mul_nonpos_of_nonneg_of_nonpos (pos (s0p p0)).le (neg (s1n n1)).le
  have ba := best_approx (c := 2^e/2^23) (β := π) (q0 := r.q0) (q1 := r.q1) (M := M) (K := K) det
    (by exact_mod_cast q0p) (by exact_mod_cast q01) opp (by exact_mod_cast hM)
    (by have : M < r.q1 := by omega
        exact_mod_cast this)
  push_cast at ba
  rw [abs_mul, abs_of_pos P] at s0l
  unfold sepLo
  rw [div_le_iff₀ P]
  exact s0l.trans (mul_le_mul_of_nonneg_right ba P.le)

/-- **Every binade from `2^-1` to `2^127`**: `|M 2^(E+1) - K π| > 2^-29`, `E = e - 24`. -/
theorem sep_binade {e : ℕ} (he : e < 129) {M : ℕ} (hM : 0 < M) (hM1 : M < 2^24) (K : ℤ) :
    1/2^29 < |(M:ℝ) * (2^e/2^23) - K * π| := by
  have c := List.all_eq_true.mp sep_check e (List.mem_range.mpr he)
  rw [Bool.and_eq_true, Nat.blt_eq] at c
  have r := sep_row c.1 hM hM1 K
  have b : ((2^324 : ℕ) : ℝ) < sepLo e (sepTab.getD e default) := by exact_mod_cast c.2
  have : (1:ℝ)/2^29 < (sepLo e (sepTab.getD e default) : ℝ)/2^353 := by
    rw [lt_div_iff₀ (by positivity)]; push_cast at b; linarith
  linarith

theorem mag_self {x : W} (h : x.toNat < 2^31) : x &&& 0x7fffffff#32 = x :=
  BitVec.eq_of_toNat_eq (by rw [mag_eq]; omega)

theorem real_flip {x : W} (h : 2^31 ≤ x.toNat) : real x = -real (x &&& 0x7fffffff#32) := by
  unfold real
  rw [val_signed x, val_signed (x &&& 0x7fffffff#32), mag_eq, ite_eq_left h, ite_eq_right (by omega),
    Nat.mod_mod]
  push_cast; ring

/-- **No binary32 number is within `2^-30` of a nonzero multiple of `π/2`.** For every finite `x` and
every integer `K ≠ 0`, `|x - K π/2| > 2^-30`. -/
theorem trig_sep {x : W} (fx : finite x) {K : ℤ} (hK : K ≠ 0) : 1/2^30 < |real x - K * (π/2)| := by
  have key (a : W) (ha : a.toNat < 0x7f800000) (K : ℤ) (hK : K ≠ 0) : 1/2^30 < |real a - K * (π/2)| := by
    by_cases sm : a.toNat ≤ 0x3f000000
    · have half : real 0x3f000000#32 = 1/2 := by
        unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; norm_num
      have h12 : real a ≤ 1/2 := half ▸ (pos_order (b := 0x3f000000#32) (by omega) (by decide)).mpr sm
      have h0 : 0 ≤ real a := by rw [pos_real (by omega)]; positivity
      have kk : (1:ℝ) ≤ |(K:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hK
      have t := abs_sub_abs_le_abs_sub ((K:ℝ) * (π/2)) (real a)
      rw [abs_sub_comm, abs_mul, abs_of_pos (by positivity : (0:ℝ) < π/2), abs_of_nonneg h0] at t
      have : π/2 ≤ |(K:ℝ)| * (π/2) := by nlinarith [pi_pos]
      have : (1:ℝ)/2^30 < π/2 - 1/2 := by linarith [pi_gt_three]
      linarith
    · have ra := real_angle (a := a) (by omega) (by omega)
      unfold Sinf.angleOf at ra
      obtain ⟨ex, hx⟩ : ∃ ex, a.toNat / 2^23 = ex := ⟨_, rfl⟩
      rw [hx] at ra
      have sb := sep_binade (e := ex - 126) (by omega) (M := 2^23 + a.toNat % 2^23) (by omega) (by omega) K
      have eq : real a - K * (π/2) = (((2^23 + a.toNat % 2^23 : ℕ) : ℝ) * (2^(ex-126)/2^23) - K * π)/2 := by
        rw [ra]
        have : (2:ℝ)^(ex + 180) = 2^(ex - 126) * 2^306 := by rw [← pow_add]; congr 1; omega
        push_cast; rw [this]; field_simp
      rw [eq, abs_div, abs_two]
      linarith
  have fx' : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rw [F_sign, F_inf] at fx; exact fx
  by_cases s : x.toNat < 2^31
  · exact key x (by omega) K hK
  · have := key (x &&& 0x7fffffff#32) (by rw [mag_eq]; exact fx') (-K) (neg_ne_zero.mpr hK)
    rw [real_flip (by omega)]
    rw [show -real (x &&& 0x7fffffff#32) - K * (π/2) = -(real (x &&& 0x7fffffff#32) - ((-K : ℤ) : ℝ) * (π/2)) by
      push_cast; ring, abs_neg]
    exact this

end AsIfReal.Trig
