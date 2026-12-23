import AsIfReal.Nearest
import AsIf.MathCore.TrigRun

/-!
A lane that passes the test of a good class: the value is farther than the error bound of the C code
from every midpoint between binary32 numbers.
-/

namespace AsIfReal.Trig
open AsIf AsIf.Trig AsIf.MathCore

set_option maxRecDepth 10000

/-- The values that fail `2t ≤ (u + c) % M` lie within `t` of `jM - c + t`. -/
theorem far_int {u c M t : ℤ} (hM : 0 < M) (pass : 2*t ≤ (u + c) % M) (j : ℤ) :
    t ≤ |u - (j*M - c + t)| := by
  by_contra lt
  rw [not_le, abs_lt] at lt
  have e : (u + c) % M = (u + c - j*M) % M := by
    rw [Int.sub_eq_add_neg, ← Int.neg_mul, Int.add_mul_emod_self_right]
  have lt2 := Int.emod_lt_of_pos (u + c - j*M) hM
  have nn := Int.emod_nonneg (u + c - j*M) hM.ne'
  rw [e] at pass
  have w0 : 0 ≤ u + c - j*M := by omega
  by_cases s : 2*t ≤ M
  · have w1 : u + c - j*M < M := by omega
    rw [Int.emod_eq_of_lt w0 w1] at pass
    omega
  · omega

theorem O_split {q : ℕ} (hq : q ≤ 81) : O = 2^(81 - q) * 2^q := by
  unfold O; rw [← pow_add, Nat.sub_add_cancel hq]

/-- The test in integers: `2t ≤ (v + O + a) % 2^q`. -/
theorem pass_int {v : ℤ} {q a t : ℕ} (hv : 0 < v + O) (pass : (Param.mk q a t).pass (v + O).toNat) :
    2*(t:ℤ) ≤ (v + (O + (a:ℤ))) % 2^q := by
  unfold Param.pass at pass
  dsimp only at pass
  have := Int.ofNat_le.mpr pass
  rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hv.le] at this
  push_cast at this
  rwa [← Int.add_assoc]

/-- An odd class: `t` from every odd multiple of `2^(q-1)`. -/
theorem odd_far {v : ℤ} {q a t : ℕ} (hv : 0 < v + O) (q1 : 1 ≤ q) (q81 : q ≤ 81) (ha : a = 2^(q-1) + t)
    (pass : (Param.mk q a t).pass (v + O).toNat) (m : ℤ) : (t:ℤ) ≤ |v - (2*m+1)*2^(q-1)| := by
  have M : (2:ℤ)^q = 2*2^(q-1) := by rw [← pow_succ', Nat.sub_add_cancel q1]
  have f := far_int (by positivity) (pass_int hv pass) (m + 1 + 2^(81-q))
  rw [O_split q81, ha, M] at f
  convert f using 2
  push_cast
  ring

/-- A boundary class: `t` from every multiple of `2^q`. -/
theorem all_far {v : ℤ} {q a t : ℕ} (hv : 0 < v + O) (q81 : q ≤ 81) (ha : a = t)
    (pass : (Param.mk q a t).pass (v + O).toNat) (m : ℤ) : (t:ℤ) ≤ |v - m*2^q| := by
  have f := far_int (by positivity) (pass_int hv pass) (m + 2^(81-q))
  rw [O_split q81, ha] at f
  convert f using 2
  ring

theorem abs_odd_far {v : ℤ} {q a t : ℕ} (hv : 0 < v + O) (q1 : 1 ≤ q) (q81 : q ≤ 81) (ha : a = 2^(q-1) + t)
    (pass : (Param.mk q a t).pass (v + O).toNat) (m : ℤ) : (t:ℤ) ≤ |abs v - (2*m+1)*2^(q-1)| := by
  rcases abs_cases v with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact odd_far hv q1 q81 ha pass m
  · rw [e, show -v - (2*m+1)*2^(q-1) = -(v - (2*(-m-1)+1)*2^(q-1)) by ring, abs_neg]
    exact odd_far hv q1 q81 ha pass (-m-1)

theorem abs_all_far {v : ℤ} {q a t : ℕ} (hv : 0 < v + O) (q81 : q ≤ 81) (ha : a = t)
    (pass : (Param.mk q a t).pass (v + O).toNat) (m : ℤ) : (t:ℤ) ≤ |abs v - m*2^q| := by
  rcases abs_cases v with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]; exact all_far hv q81 ha pass m
  · rw [e, show -v - m*2^q = -(v - (-m)*2^q) by ring, abs_neg]
    exact all_far hv q81 ha pass (-m)

/-- A midpoint, in units of `2^-80`. -/
noncomputable def mu (i : ℕ) : ℝ := (mid i : ℝ) / 2^70

theorem close_far {v : ℤ} {t e D : ℕ} {Y μ : ℝ} (ht : D + e < t)
    (hint : (t:ℝ) ≤ |((abs v : ℤ) : ℝ) - μ|) (hY : |((abs v : ℤ) : ℝ) - Y| ≤ (e : ℝ)) :
    (D:ℝ) < |μ - Y| := by
  have h : ((D + e : ℕ) : ℝ) < t := by exact_mod_cast ht
  push_cast at h
  have tri := abs_sub_le (((abs v : ℤ) : ℝ)) Y μ
  rw [abs_sub_comm Y μ] at tri
  linarith

theorem mu_eq {i M E : ℕ} (h : mid i = (2*M+1)*2^E) : mu i = (2*M+1 : ℝ) * 2^E / 2^70 := by
  unfold mu; rw [h]; push_cast; ring

/-- A lane that passes the test of a good class is far from every midpoint. -/
theorem far_of_pass {Δ e : ℕ} {D : ℕ → ℕ} {lo hi : ℕ} {p : Param} (g : goodClass Δ e D lo hi p = true)
    {y : ℝ} (y1 : |y| ≤ 1) {v0 v : ℤ} (l0 : lo ≤ v0.natAbs) (h0 : v0.natAbs < hi)
    (near0 : |(v0.natAbs : ℝ) - 2^80 * abs y| ≤ (Δ : ℝ)) (near : |(v : ℝ) - 2^80 * y| ≤ (e : ℝ))
    (hv : 0 < v + O) (pass : p.pass (v + O).toNat) :
    ∃ j, 2^80 * |y| ≤ (2:ℝ)^(80 - j) ∧ ∀ i, (D j : ℝ) < |mu i - 2^80 * abs y| := by
  obtain ⟨q, a, t⟩ := p
  have hY : |((abs v : ℤ) : ℝ) - 2^80 * abs y| ≤ (e : ℝ) := by
    have := abs_abs_sub_abs_le_abs_sub (v:ℝ) (2^80 * y)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2^80)] at this
    push_cast; linarith
  have lo' : (lo : ℝ) - Δ ≤ 2^80 * |y| := by
    have : (lo : ℝ) ≤ v0.natAbs := by exact_mod_cast l0
    rw [abs_le] at near0; linarith
  have hi' : 2^80 * |y| < (hi : ℝ) + Δ := by
    have : (v0.natAbs : ℝ) < hi := by exact_mod_cast h0
    rw [abs_le] at near0; linarith
  have top : 2^80 * |y| ≤ (2:ℝ)^80 := by nlinarith [abs_nonneg y]
  simp only [goodClass, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at g
  rcases g with ⟨⟨⟨⟨⟨⟨q2, q56⟩, ha⟩, hD⟩, hDs⟩, hlo⟩, hhi⟩ | ⟨⟨⟨⟨⟨⟨q2, q54⟩, ha⟩, hD⟩, hDs⟩, hlo⟩, hhi⟩
  · -- an odd class at level `56 - q`
    have ha := Nat.eq_of_beq_eq_true ha
    set Q : ℝ := 2^(q-2) with hQ
    have Qpos : 0 < Q := by positivity
    have pw (n m : ℕ) (h : m = n + (q - 2)) : (2:ℝ)^m = 2^n * Q := by
      rw [hQ, ← pow_add, h]
    have p23 : (2:ℝ)^(q+23) = 2^25 * Q := pw 25 _ (by omega)
    have p24 : (2:ℝ)^(q+24) = 2^26 * Q := pw 26 _ (by omega)
    have p1 : (2:ℝ)^(q-1) = 2 * Q := by rw [pw 1 _ (by omega), pow_one]
    have Yup : 2^80 * |y| ≤ (2:ℝ)^(q+24) := by
      rcases hhi with h | h
      · have := Nat.eq_of_beq_eq_true h; subst this; exact top
      · have : ((hi + Δ : ℕ) : ℝ) ≤ 2^(q+24) := by exact_mod_cast h
        push_cast at this; linarith
    have Ylo : (2:ℝ)^(q+23) ≤ 2^80 * |y| := by
      have : ((2^(q+23) + Δ : ℕ) : ℝ) ≤ lo := by exact_mod_cast hlo
      push_cast at this; linarith
    have Dq : (D (56 - q) : ℝ) < Q := by
      have : ((D (56 - q) : ℕ) : ℝ) < ((2^(q-2) : ℕ) : ℝ) := by exact_mod_cast hDs
      push_cast at this; exact this
    refine ⟨56 - q, by rw [show 80 - (56 - q) = q + 24 by omega]; exact Yup, fun i => ?_⟩
    obtain ⟨M, E, hm, hM, -, hE⟩ := mid_spec i
    rw [mu_eq hm]
    rcases lt_trichotomy E (q+69) with lt | rfl | gt
    · have pE : (2:ℝ)^E ≤ 2^70 * Q := by
        rw [← pw 70 (q+68) (by omega)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hM' : (2*M+1 : ℝ) ≤ 2^25 - 1 := by
        have : ((2*M+1 : ℕ) : ℝ) ≤ ((2^25 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2*M+1 ≤ 2^25-1 by omega)
        push_cast at this; linarith
      have : (2*M+1 : ℝ) * 2^E / 2^70 ≤ (2^25 - 1) * Q := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul hM' pE (by positivity) (by norm_num)
        linarith
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    · have e1 : (2*M+1 : ℝ) * 2^(q+69) / 2^70 = (((2*(M:ℤ)+1) * 2^(q-1) : ℤ) : ℝ) := by
        push_cast
        rw [div_eq_iff (by positivity), p1, pw 71 (q+69) (by omega)]
        ring
      rw [e1]
      refine close_far hD ?_ hY
      have := abs_odd_far hv (by omega) (by omega) ha pass M
      exact_mod_cast this
    · have M23 : 2^23 ≤ M := hE.resolve_left (by omega)
      have pE : 2^70 * (4 * Q) ≤ (2:ℝ)^E := by
        have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show q + 70 ≤ E by omega)
        rw [pw 72 (q+70) (by omega)] at this
        linarith
      have hM' : (2^24 + 1 : ℝ) ≤ 2*M+1 := by
        have : ((2^24 + 1 : ℕ) : ℝ) ≤ ((2*M+1 : ℕ) : ℝ) := by exact_mod_cast (show 2^24+1 ≤ 2*M+1 by omega)
        push_cast at this; linarith
      have : (2^24 + 1) * (4 * Q) ≤ (2*M+1 : ℝ) * 2^E / 2^70 := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul hM' pE (by positivity) (by positivity)
        linarith
      rw [abs_of_pos (by rw [p24] at Yup; linarith)]
      rw [p24] at Yup
      linarith
  · -- a boundary class at `2^(80 - k)`, `k = 55 - q`
    have ha := Nat.eq_of_beq_eq_true ha
    set Q : ℝ := 2^(q-1) with hQ
    have Qpos : 0 < Q := by positivity
    have pw (n m : ℕ) (h : m = n + (q - 1)) : (2:ℝ)^m = 2^n * Q := by
      rw [hQ, ← pow_add, h]
    have p24 : (2:ℝ)^(q+24) = 2^25 * Q := pw 25 _ (by omega)
    have p26 : (2:ℝ)^(q+26) = 2^27 * Q := pw 27 _ (by omega)
    have Yup : 2^80 * |y| ≤ (2:ℝ)^(q+26) := by
      have : ((hi + Δ : ℕ) : ℝ) ≤ 2^(q+26) := by exact_mod_cast hhi
      push_cast at this; linarith
    have Ylo : (2:ℝ)^(q+24) ≤ 2^80 * |y| := by
      have : ((2^(q+24) + Δ : ℕ) : ℝ) ≤ lo := by exact_mod_cast hlo
      push_cast at this; linarith
    have Dq : (D (54 - q) : ℝ) < Q := by
      have : ((D (54 - q) : ℕ) : ℝ) < ((2^(q-1) : ℕ) : ℝ) := by exact_mod_cast hDs
      push_cast at this; exact this
    refine ⟨54 - q, by rw [show 80 - (54 - q) = q + 26 by omega]; exact Yup, fun i => ?_⟩
    obtain ⟨M, E, hm, hM, -, hE⟩ := mid_spec i
    rw [mu_eq hm]
    by_cases lt : E ≤ q + 69
    · have pE : (2:ℝ)^E ≤ 2^70 * Q := by
        rw [← pw 70 (q+69) (by omega)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hM' : (2*M+1 : ℝ) ≤ 2^25 - 1 := by
        have : ((2*M+1 : ℕ) : ℝ) ≤ ((2^25 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2*M+1 ≤ 2^25-1 by omega)
        push_cast at this; linarith
      have : (2*M+1 : ℝ) * 2^E / 2^70 ≤ (2^25 - 1) * Q := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul hM' pE (by positivity) (by norm_num)
        linarith
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      linarith
    by_cases lt2 : E ≤ q + 71
    · obtain ⟨s, rfl⟩ : ∃ s, E = q + 70 + s := ⟨E - (q + 70), by omega⟩
      have e1 : (2*M+1 : ℝ) * 2^(q+70+s) / 2^70 = ((((2*(M:ℤ)+1) * 2^s) * 2^q : ℤ) : ℝ) := by
        push_cast
        rw [div_eq_iff (by positivity), show q + 70 + s = 70 + (s + q) by omega, pow_add, pow_add]
        ring
      rw [e1]
      refine close_far hD ?_ hY
      have := abs_all_far hv (by omega) ha pass ((2*(M:ℤ)+1) * 2^s)
      exact_mod_cast this
    · have M23 : 2^23 ≤ M := hE.resolve_left (by omega)
      have pE : 2^70 * (8 * Q) ≤ (2:ℝ)^E := by
        have := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show q + 72 ≤ E by omega)
        rw [pw 73 (q+72) (by omega)] at this
        linarith
      have hM' : (2^24 + 1 : ℝ) ≤ 2*M+1 := by
        have : ((2^24 + 1 : ℕ) : ℝ) ≤ ((2*M+1 : ℕ) : ℝ) := by exact_mod_cast (show 2^24+1 ≤ 2*M+1 by omega)
        push_cast at this; linarith
      have : (2^24 + 1) * (8 * Q) ≤ (2*M+1 : ℝ) * 2^E / 2^70 := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul hM' pE (by positivity) (by positivity)
        linarith
      rw [p26] at Yup
      rw [abs_of_pos (by linarith)]
      linarith

end AsIfReal.Trig
