import AsIfReal.TrigSincMain
import AsIfReal.TrigSincSmallMain
import AsIfReal.Cospi
import AsIfReal.Hypot1
import AsIf.MathCore.TrigSincSweep
import AsIf.MathCore.TrigSincHard

/-!
**The C function `as_if_sincf_cr` rounds the normalized sinc `sin(πx)/(πx)` correctly for every binary32 input.**

The C code computes `sin(πx)/(πx)`, not `sin(x)/x`: at `x = 1` it returns `+0`. At `x = 0` the value is 1.
At a nonzero integer the value is exactly 0 and the C code returns `+0`; `Rounds` is only about nonzero values,
so this case is the first disjunct of `sincf_correct`.

The inputs, as `x = ±M/2^t` with `2^23 ≤ M < 2^24`:
* `|x| < 2^-13` (and `0`): the C code returns `1`, which rounds the value (`tiny_rounds`).
* `2^-13 ≤ |x| < 2^-5`, `t = 29..36`: the polynomial (`small_rounds`).
* `2^-5 ≤ |x| < 2^23`, `t = 1..28`: `sin(πr)/(πx)`, `r = x - rint(x)` (`binade_ok`), `+0` at the integers.
* the twelve table entries of the C code (`hard_sound`, `hard_small_rounds`).
* `2^23 ≤ |x|`: integers, `+0`.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.TrigSinc
open Real

set_option maxRecDepth 10000

/-! ### The table of the C code -/

theorem search_some {ρ : Type} {f : ℕ → Option ρ} {r : ρ} :
    ∀ {n : ℕ}, search f n = some r → ∃ i < n, f i = some r
  | 0, h => by simp [search] at h
  | n+1, h => by
    cases hs : search f n with
    | none =>
      rw [search, hs] at h
      exact ⟨n, by omega, h⟩
    | some s =>
      rw [search, hs] at h
      obtain ⟨i, hi, e⟩ := search_some hs
      exact ⟨i, by omega, e.trans h⟩

/-- Entry `k` of `ASIF_HARD_SINC` is the word of an entry of `hardMain ++ hardSmall`, and its result. -/
theorem table_word : ∀ k < 12, ∃ e ∈ hardMain ++ hardSmall,
    at1 (at2 ASIF_HARD_SINC (BitVec.ofNat 32 k)) 0#32 = word e.1 e.2.1 ∧
    at1 (at2 ASIF_HARD_SINC (BitVec.ofNat 32 k)) 1#32 = BitVec.ofNat 32 e.2.2 := by decide +kernel

/-- Every entry of `hardMain ++ hardSmall` is found by the C code. -/
theorem hits : (hardMain ++ hardSmall).all (fun e => (sincHit (word e.1 e.2.1)).isSome) = true := by decide +kernel

theorem entry_range : (hardMain ++ hardSmall).all
    (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 36 ∧ 2^23 ≤ e.2.1 ∧ e.2.1 < 2^24)) = true := by decide

theorem main_range : hardMain.all (fun e => decide (1 ≤ e.1 ∧ e.1 ≤ 28 ∧ 2^23 ≤ e.2.1 ∧ e.2.1 < 2^24 ∧
    (e.2.1:ℤ) - nOf e.1 e.2.1*2^e.1 ≠ 0)) = true := by decide +kernel

/-- A hit of the table is an entry of `hardMain ++ hardSmall`. -/
theorem hit_entry {ax r : W} (h : sincHit ax = some r) :
    ∃ e ∈ hardMain ++ hardSmall, ax = word e.1 e.2.1 ∧ r = BitVec.ofNat 32 e.2.2 := by
  unfold sincHit at h
  cases hb : bloom ax
  · rw [hb] at h; simp at h
  · rw [hb, Bool.cond_true] at h
    obtain ⟨k, hk, e⟩ := search_some h
    obtain ⟨E, hE, e0, e1⟩ := table_word k hk
    dsimp only at e
    cases hq : (ax == at1 (at2 ASIF_HARD_SINC (BitVec.ofNat 32 k)) 0#32)
    · rw [hq] at e; simp at e
    · rw [hq, Bool.cond_true] at e
      exact ⟨E, hE, (beq_iff_eq.mp hq).trans e0, (Option.some.inj e).symm.trans e1⟩

/-- An input that the table misses is not in a list of table entries. -/
theorem unlisted {t M : ℕ} {l : List (ℕ × ℕ × ℕ)} (sub : ∀ e ∈ l, e ∈ hardMain ++ hardSmall)
    (h : sincHit (word t M) = none) : ((l.filter fun e => e.1 == t).map fun e => e.2.1).contains M = false := by
  rw [Bool.eq_false_iff]
  intro c
  rw [List.contains_iff_mem, List.mem_map] at c
  obtain ⟨e, he, rfl⟩ := c
  rw [List.mem_filter, beq_iff_eq] at he
  have k := List.all_eq_true.mp hits e (sub e he.1)
  rw [he.2, h] at k
  simp at k

/-! ### Values -/

theorem abs_val (x : W) : |real x| = (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by
  rw [← (val_code x).1]
  unfold real
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), Nat.cast_natAbs, Int.cast_abs]

theorem real_ne {x : W} (h : 0 < x.toNat % 2^31) : real x ≠ 0 := by
  intro z
  have a := abs_val x
  rw [z, abs_zero] at a
  have p : (0:ℝ) < value F.n (x.toNat % 2^31) := by
    have := value_strict h
    rw [show value F.n 0 = 0 by decide +kernel] at this
    exact_mod_cast this
  have : (0:ℝ) < (value F.n (x.toNat % 2^31) : ℝ)/2^149 := by positivity
  linarith

theorem sinc_abs (a : ℝ) : Real.sin (π*a)/(π*a) = Real.sin (π*|a|)/(π*|a|) := by
  rcases abs_cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  rw [mul_neg, Real.sin_neg, neg_div_neg_eq]

theorem cut_lo : cut 0x3f7fffff = 1 - 1/2^25 := by
  have h : mid 0x3f7fffff + 2^125 = 2^150 := by decide +kernel
  unfold cut
  generalize mid 0x3f7fffff = m at h
  have h' : (m : ℝ) + 2^125 = 2^150 := by exact_mod_cast h
  rw [show (m : ℝ) = 2^150 - 2^125 by linarith]
  norm_num

theorem cut_hi : cut 0x3f800000 = 1 + 1/2^24 := by
  have h : mid 0x3f800000 = 2^150 + 2^126 := by decide +kernel
  unfold cut
  generalize mid 0x3f800000 = m at h
  have h' : (m : ℝ) = 2^150 + 2^126 := by exact_mod_cast h
  rw [h']
  norm_num

/-- `0 < |x| < 2^-13`: the value rounds to `1`. -/
theorem tiny_rounds {a : ℝ} (a0 : 0 < a) (a1 : a < 1/2^13) : Rounds (Real.sin (π*a)/(π*a)) 0x3f800000#32 := by
  have u0 : 0 < π*a := by positivity
  have u2 : π*a ≤ 3.15/2^13 := by nlinarith [pi_lt_d2, pi_pos]
  have u1 : π*a ≤ 1 := by linarith
  have S := sinc_series u0 u1
  have v0 : 0 ≤ (π*a)^2 := sq_nonneg _
  have v1 : (π*a)^2 ≤ 10/2^26 := by
    have := pow_le_pow_left₀ u0.le u2 2
    have e : ((3.15:ℝ)/2^13)^2 ≤ 10/2^26 := by norm_num
    linarith
  have s1 : Real.sin (π*a)/(π*a) ≤ 1 := by rw [div_le_one u0]; exact Real.sin_le u0.le
  have s0 : 1 - Real.sin (π*a)/(π*a) < 1/2^25 := by
    have b := (abs_le.mp S).2
    unfold gS at b
    have p2 : 0 ≤ ((π*a)^2)^2 := sq_nonneg _
    have p3 : ((π*a)^2)^3 ≤ (π*a)^2 := pow_le_of_le_one v0 (by linarith) (by norm_num)
    have p4 : 0 ≤ ((π*a)^2)^4 := by positivity
    have p5 : ((π*a)^2)^5 ≤ (π*a)^2 := pow_le_of_le_one v0 (by linarith) (by norm_num)
    have e : (10:ℝ)/2^26*(1/6 + 1/5040 + 2/39916800) < 1/2^25 := by norm_num
    nlinarith
  refine .inl ⟨by linarith, nearest_of_cuts (by decide) (by decide) ?_ ?_⟩
  · change cut 0x3f7fffff < _
    rw [cut_lo]; linarith
  · change _ < cut 0x3f800000
    rw [cut_hi]
    have : (0:ℝ) < 1/2^24 := by norm_num
    linarith

/-! ### `2^-13 ≤ |x| < 2^23` -/

/-- The magnitude branch of the C code, from the table, the polynomial and the main branch. -/
theorem body_ok {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4b000000) :
    (Real.sin (π*|real x|) = 0 ∧ (sincHit (x &&& 0x7fffffff#32)).getD (sincBody (x &&& 0x7fffffff#32)) = 0#32) ∨
    Rounds (Real.sin (π*|real x|)/(π*|real x|))
      ((sincHit (x &&& 0x7fffffff#32)).getD (sincBody (x &&& 0x7fffffff#32))) := by
  have hc : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [← Hypot1.real_mag x]
  generalize x &&& 0x7fffffff#32 = ax at hc ⊢
  cases hh : sincHit ax with
  | some r =>
    right
    obtain ⟨e, he, ew, er⟩ := hit_entry hh
    have R := of_decide_eq_true (List.all_eq_true.mp entry_range e he)
    obtain ⟨-, re⟩ := word_real (t := e.1) (M := e.2.1) R.1 (by omega) R.2.2.1 R.2.2.2
    rw [Option.getD_some, er, ew, re]
    rcases List.mem_append.mp he with m | s
    · have Q := of_decide_eq_true (List.all_eq_true.mp main_range e m)
      exact hard_sound Q.1 Q.2.1 Q.2.2.1 Q.2.2.2.1 Q.2.2.2.2 (List.all_eq_true.mp hard_ok e m)
    · exact hard_small_rounds s
  | none =>
    rw [Option.getD_none]
    obtain ⟨t, M, t1, t2, m1, m2, hw⟩ : ∃ t M, 1 ≤ t ∧ t ≤ 36 ∧ 2^23 ≤ M ∧ M < 2^24 ∧ ax = word t M := by
      refine ⟨150 - x.toNat % 2^31 / 2^23, x.toNat % 2^31 % 2^23 + 2^23, by omega, by omega, by omega, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [hc, (word_spec (by omega) (by omega) (by omega) (by omega)).1]
      omega
    subst hw
    have wt := (word_spec (t := t) (M := M) t1 (by omega) m1 m2).1
    obtain ⟨-, re⟩ := word_real (t := t) (M := M) t1 (by omega) m1 m2
    rw [re]
    unfold sincBody
    by_cases small : 29 ≤ t
    · have u : BitVec.ult (word t M) 0x3d000000#32 = true := by
        rw [BitVec.ult, decide_eq_true_eq, wt]; change _ < 0x3d000000; omega
      rw [u, Bool.cond_true]
      right
      exact small_rounds small t2 m1 m2 (unlisted (fun e h => List.mem_append_right _ h) hh)
    · have u : BitVec.ult (word t M) 0x3d000000#32 = false := by
        rw [BitVec.ult, decide_eq_false_iff_not, wt]; change ¬ _ < 0x3d000000; omega
      rw [u, Bool.cond_false, main_word t1 (by omega) m1 m2]
      by_cases r0 : (M:ℤ) - nOf t M*2^t = 0
      · left
        rw [ite_eq_left r0]
        refine ⟨?_, rfl⟩
        have e : (M:ℝ)/2^t = (nOf t M : ℝ) := by
          have z : (M:ℤ) = nOf t M*2^t := by linarith
          rw [div_eq_iff (by positivity)]
          exact_mod_cast z
        rw [e, mul_comm]
        exact Real.sin_int_mul_pi _
      · right
        rw [ite_eq_right r0]
        exact binade_ok t1 (by omega) (runs_all t t1 (by omega)) (tables_all t t1 (by omega)) m1 m2 r0
          (unlisted (fun e h => List.mem_append_left _ h) hh)

end AsIfReal.TrigSinc

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.TrigSinc AsIfReal.TrigSinc
open Real

set_option maxRecDepth 10000

/-- **`sincf` is correctly rounded** for every finite input: the normalized sinc `sin(πx)/(πx)`, `1` at `0`.
At a nonzero integer the value is exactly `0` and the result is `+0`. -/
theorem sincf_correct {x : BitVec 32} (fx : finite x) :
    (real x ≠ 0 ∧ Real.sin (π*real x) = 0 ∧ as_if_sincf_cr x = 0#32) ∨
    Rounds (if real x = 0 then 1 else Real.sin (π*real x)/(π*real x)) (as_if_sincf_cr x) := by
  have f := AsIf.Sincos.fields fx
  rw [sincf_shape]
  have e1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, mag_eq, decide_eq_false_iff_not]; change ¬ 0x7f800000 < x.toNat % 2^31; omega
  rw [e1, Bool.cond_false]
  by_cases big : 0x4b000000 ≤ x.toNat % 2^31
  · have e2 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = true := by
      rw [BitVec.ule, mag_eq, decide_eq_true_eq]; exact big
    rw [e2, Bool.cond_true]
    left
    have v : 2^172 ≤ (val x).natAbs := by
      rw [(val_code x).1]
      exact le_trans (by decide +kernel : 2^172 ≤ value F.n 0x4b000000) (value_le.mpr big)
    obtain ⟨k, hk⟩ := integer_large fx v
    refine ⟨real_ne (by omega), ?_, rfl⟩
    rw [hk, mul_comm]
    exact Real.sin_int_mul_pi k
  have e2 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, mag_eq, decide_eq_false_iff_not]; exact big
  rw [e2, Bool.cond_false]
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · have e3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32 = true := by
      rw [BitVec.ult, mag_eq, decide_eq_true_eq]; exact tiny
    rw [e3, Bool.cond_true]
    right
    by_cases z : x.toNat % 2^31 = 0
    · have r0 : real x = 0 := by
        have a := abs_val x
        rw [z, show value F.n 0 = 0 by decide +kernel] at a
        simpa using a
      rw [ite_eq_left r0]
      exact .inl ⟨one_pos, nearest_exact_one⟩
    · rw [ite_eq_right (real_ne (by omega)), sinc_abs]
      have a := abs_val x
      have lo : 0 < |real x| := abs_pos.mpr (real_ne (by omega))
      have hi : |real x| < 1/2^13 := by
        have v : value F.n (x.toNat % 2^31) < value F.n 0x39000000 := value_strict tiny
        rw [show value F.n 0x39000000 = 2^136 by decide +kernel] at v
        have v' : (value F.n (x.toNat % 2^31) : ℝ) < 2^136 := by exact_mod_cast v
        rw [a, div_lt_div_iff₀ (by positivity) (by positivity)]
        calc (value F.n (x.toNat % 2^31) : ℝ)*2^13 < 2^136*2^13 := by gcongr
          _ = 1*2^149 := by norm_num
      exact tiny_rounds lo hi
  have e3 : BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32 = false := by
    rw [BitVec.ult, mag_eq, decide_eq_false_iff_not]; exact tiny
  rw [e3, Bool.cond_false]
  rcases body_ok (x := x) (by omega) (by omega) with ⟨s, w⟩ | R
  · left
    refine ⟨real_ne (by omega), ?_, w⟩
    rcases abs_cases (real x) with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h] at s
    · rwa [h, mul_neg, Real.sin_neg, neg_eq_zero] at s
  · right
    rw [ite_eq_right (real_ne (by omega)), sinc_abs]
    exact R

/-- Infinities give `+0`, as the C code does for every `|x| ≥ 2^23`; a NaN gives a NaN (`x + x`). -/
theorem sincf_special : as_if_sincf_cr 0x7f800000#32 = 0#32 ∧ as_if_sincf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sincf_cr x).toNat % 2^31 := by
  refine ⟨by rw [sincf_shape]; rfl, by rw [sincf_shape]; rfl, fun x h => ?_⟩
  have e : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, mag_eq, decide_eq_true_eq]; exact h
  rw [sincf_shape, e, Bool.cond_true]
  exact Hypot1.nan_add h

end AsIfReal
