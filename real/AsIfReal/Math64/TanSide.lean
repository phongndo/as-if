import AsIf.Math64.TanSide
import AsIfReal.Math64.TrigSide

/-!
**The exact slow path of `tan` and `tanpi`** in `kernels/math64/tan_side.h`. The results of
`asif_m64_tan_above` and `asif_m64_tanpi_above` are the true side of `y = 2^10 * ym/2^k`, for every
number of steps that suffices, and some number of steps suffices for each argument of the domain. No
bound on that number is proved.
-/

namespace AsIfReal.Math64.TanSide
open AsIf.Math64 AsIf.Math64.TrigSide AsIf.Math64.TanSide TrigSeries TrigSide Real

set_option maxRecDepth 10000

/-! `tan (π r)` for `r = m * 2^e` -/

/-- `tan (π r)` is irrational unless `4 r` is an integer. -/
theorem _root_.AsIfReal.Math64.irrational_tan_pi_mul {m e : ℤ}
    (h : ∀ k : ℤ, (4:ℝ) * (m * 2^e) ≠ k) : Irrational (tan (π * (m * 2^e))) := by
  rintro ⟨q, hq⟩
  have r := irrational_cos_pi_mul (m := m) (e := e+1) fun k c =>
    h k (by rw [← c, zpow_add₀ (by norm_num), zpow_one]; ring)
  rw [show π * (m * 2^(e+1)) = 2 * (π * (m*2^e)) by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring] at r
  generalize π * (m*2^e) = v at *
  rw [cos_two_mul] at r
  refine r ?_
  by_cases c : cos v = 0
  · exact ⟨-1, by rw [c]; norm_num⟩
  · exact ⟨2*(1+q^2)⁻¹ - 1, by rw [← inv_one_add_tan_sq c, ← hq]; push_cast; ring⟩

theorem _root_.AsIfReal.Math64.tan_pi_mul_ne_dyadic {m e : ℤ} (n k : ℤ)
    (h : ∀ j : ℤ, (4:ℝ) * (m * 2^e) ≠ j) : tan (π * (m * 2^e)) ≠ n * 2^k :=
  (irrational_tan_pi_mul h).ne_dyadic n k

/-! The comparison -/

/-- The two series, for an angle within 10 units. -/
theorem rests_near {n t : ℕ} {θ : ℝ} (hn : 0 < n) (small : t*t ≤ 10*(one n * one n))
    (ht : |(t:ℝ) - one n * θ| ≤ 10) :
    |(cosNat n t : ℝ) - one n * (1 - cos θ)| ≤ 84 ∧
      |(sinNat n t : ℝ) - one n * (θ - sin θ)| ≤ 84 := by
  have o := one_real n
  have near : one n * |(t:ℝ)/one n - θ| ≤ 10 := by
    rw [← abs_of_pos o, ← abs_mul, abs_of_pos o, mul_sub, mul_div_cancel₀ _ o.ne']
    exact ht
  have dc := (scale_near o (abs_cos_sub_cos_le ((t:ℝ)/one n) θ)).trans near
  have ds := (scale_near o (abs_sin_sub_sin_le ((t:ℝ)/one n) θ)).trans near
  have C := cosNat_near hn small
  have S := sinNat_near hn small
  have e : (one n : ℝ) * (t/one n) = t := mul_div_cancel₀ _ o.ne'
  rw [mul_sub, abs_le] at C
  rw [mul_sub, e, abs_le] at S
  rw [abs_le] at dc ds ht
  constructor <;> rw [mul_sub, abs_le] <;> constructor <;>
    linarith [C.1, C.2, S.1, S.2, dc.1, dc.2, ds.1, ds.2, ht.1, ht.2]

/-- A product with a number `c/2^s < 2^54` of a value within 84 units. -/
theorem times_near {c s u x : ℕ} {v : ℝ} (hc : c < 2^54) (h : |(x:ℝ) - u * v| ≤ 84) :
    |((x * c / 2^s : ℕ) : ℝ) - u * (v * ((c:ℝ)/2^s))| ≤ 84 * 2^54 + 1 := by
  obtain ⟨a, b⟩ := div_near (x * c) (show 0 < 2^s by positivity)
  have e : ((x * c : ℕ) : ℝ)/((2^s : ℕ) : ℝ) = x * ((c:ℝ)/2^s) := by push_cast; ring
  rw [e] at a b
  have c0 : (0:ℝ) ≤ (c:ℝ)/2^s := by positivity
  have c1 : (c:ℝ)/2^s ≤ 2^54 := by
    rw [div_le_iff₀ (by positivity)]
    have : (c:ℝ) ≤ 2^54 := by exact_mod_cast hc.le
    have : (1:ℝ) ≤ 2^s := one_le_pow₀ (by norm_num)
    nlinarith
  have : |((x:ℝ) - u * v) * ((c:ℝ)/2^s)| ≤ 84 * 2^54 := by
    rw [abs_mul, abs_of_nonneg c0]
    gcongr
  rw [abs_le] at this ⊢
  constructor <;> nlinarith [this.1, this.2]

theorem shift_near {u x : ℕ} {v : ℝ} (h : |(x:ℝ) - u * v| ≤ 84) :
    |((x / 2^10 : ℕ) : ℝ) - u * (v / 2^10)| ≤ 2 := by
  obtain ⟨a, b⟩ := div_near x (show 0 < 2^10 by positivity)
  push_cast at a b
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The comparison of sine and cosine, or with `flip` of cosine and sine. -/
theorem ratio_tells {n t ym k : ℕ} {flip : Bool} {θ v : ℝ} (hn : 0 < n)
    (small : t*t ≤ 10*(one n * one n)) (ht : |(t:ℝ) - one n * θ| ≤ 10) (hy : ym < 2^54)
    (hv : |v - one n * (wave flip θ / 2^10 - (ym:ℝ)/2^k * wave (!flip) θ)| ≤ 2^60) :
    Tells (ratioNat flip n t ym k) v := by
  obtain ⟨C, S⟩ := rests_near hn small ht
  have T := ht.trans (by norm_num : (10:ℝ) ≤ 84)
  have O : |(one n : ℝ) - one n * 1| ≤ 84 := by rw [mul_one, sub_self, abs_zero]; norm_num
  have C1 := times_near (s := k) hy C
  have S1 := times_near (s := k) hy S
  have T1 := times_near (s := k) hy T
  have O1 := times_near (s := k) hy O
  have C2 := shift_near C
  have S2 := shift_near S
  have T2 := shift_near T
  have O2 := shift_near O
  clear C S T O
  rw [abs_le] at C1 S1 T1 O1 C2 S2 T2 O2 hv
  generalize (ym:ℝ)/2^k = Y at *
  cases flip
  · rw [wave, wave, Bool.cond_false, Bool.not_false, Bool.cond_true] at hv
    rw [ratioNat, Bool.cond_false]
    refine sideNat_tells ?_
    rw [Nat.cast_add, Nat.cast_add, abs_le]
    constructor <;> linarith [C1.1, C1.2, S2.1, S2.2, T2.1, T2.2, O1.1, O1.2, hv.1, hv.2]
  · rw [wave, wave, Bool.cond_true, Bool.not_true, Bool.cond_false] at hv
    rw [ratioNat, Bool.cond_true]
    refine sideNat_tells ?_
    rw [Nat.cast_add, Nat.cast_add, abs_le]
    constructor <;> linarith [S1.1, S1.2, C2.1, C2.2, O2.1, O2.2, T1.1, T1.2, hv.1, hv.2]

/-! `tan (π r)` -/

theorem tanpi_tells {n : ℕ} (hn : 2 ≤ n) (m : W64) (s : W) (ym : W64) (k : W)
    (hm : m.toNat ≤ 2^s.toNat) (m62 : m.toNat < 2^62) (y54 : ym.toNat < 2^54) :
    Tells (asif_m64_tanpi_side m s ym k n) (one n * (sin (π * (m.toNat/2^s.toNat)) / 2^10 -
      (ym.toNat:ℝ)/2^k.toNat * cos (π * (m.toNat/2^s.toNat)))) := by
  obtain ⟨small, near⟩ := pi_part_near hn hm
  rw [tanpi_side_spec m s ym k (by omega) m62 y54 small]
  exact ratio_tells (by omega) small near y54 (by simp [wave])

/-- **`asif_m64_tanpi_above` ends** for `0 < r < 1/2` with the side of `y`, unless both are equal. -/
theorem _root_.AsIfReal.Math64.tanpi_above_ends (m : W64) (s : W) (ym : W64) (k : W)
    (m0 : 0 < m.toNat) (hm : 2 * m.toNat < 2^s.toNat) (m62 : m.toNat < 2^62)
    (y54 : ym.toNat < 2^54)
    (ne : tan (π * (m.toNat/2^s.toNat)) ≠ 2^10 * ((ym.toNat:ℝ)/2^k.toNat)) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_tanpi_above fuel m s ym k =
      some (if 2^10 * ((ym.toNat:ℝ)/2^k.toNat) < tan (π * (m.toNat/2^s.toNat))
        then 1#32 else 0#32) := by
  have c0 : 0 < cos (π * (m.toNat/2^s.toNat)) := by
    have p : (0:ℝ) < 2^s.toNat := by positivity
    have r0 : (0:ℝ) < m.toNat/2^s.toNat := div_pos (by exact_mod_cast m0) p
    have r1 : (m.toNat:ℝ)/2^s.toNat < 1/2 := by
      rw [div_lt_iff₀ p]
      have : (2:ℝ) * m.toNat < 2^s.toNat := by exact_mod_cast hm
      linarith
    have := pi_pos
    exact cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  simp only [tanpi_above_eq]
  have := (doubling_tells (start := k.toNat/64 + 5) (by omega) fun n hn =>
    tanpi_tells hn m s ym k (by omega) m62 y54).2
  rw [tan_eq_sin_div_cos] at ne ⊢
  generalize (ym.toNat:ℝ)/2^k.toNat = Y at *
  generalize sin (π * (m.toNat/2^s.toNat)) = S at *
  generalize cos (π * (m.toNat/2^s.toNat)) = C at *
  have pos : 0 < S/2^10 - Y*C ↔ 2^10 * Y < S/C := by
    rw [lt_div_iff₀ c0]; constructor <;> intro h <;> linarith
  simp only [pos] at this
  refine this fun z => ne ?_
  rw [div_eq_iff c0.ne']
  linarith

/-! `|tan x|` for every binary64 number -/

theorem tan_tells {n : ℕ} (hn : 2 ≤ n) (m : W64) (up down : W) (ym : W64) (k : W)
    (m53 : m.toNat < 2^53) (d31 : down.toNat < 2^31) (y54 : ym.toNat < 2^54) :
    Tells (asif_m64_tan_side m up down ym k n) (one n * (|sin (argument m up down)| / 2^10 -
      (ym.toNat:ℝ)/2^k.toNat * |cos (argument m up down)|)) := by
  obtain ⟨start, small, near⟩ := quarter_near hn m up down (small_word m53 _) d31
  obtain ⟨q, r, e, lt, h⟩ := tan_side_spec m up down ym k (by omega) y54 start small
  obtain ⟨θ, x, ht, small', lo, hi⟩ := near q r e lt
  have S : |sin (argument m up down)| = |wave (q % 2 == 1) θ| := by
    have := wave_quarter false θ q
    rw [← x, Bool.bne_false] at this
    exact this
  have C : |cos (argument m up down)| = |wave (!(q % 2 == 1)) θ| := by
    have := wave_quarter true θ q
    rw [← x, Bool.bne_true] at this
    exact this
  rw [h, S, C]
  refine ratio_tells (by omega) small' ht y54 ?_
  have a := wave_abs_near hn (q % 2 == 1) lo hi
  have b := wave_abs_near hn (!(q % 2 == 1)) lo hi
  have y0 : (0:ℝ) ≤ (ym.toNat:ℝ)/2^k.toNat := by positivity
  have y1 : (ym.toNat:ℝ)/2^k.toNat ≤ 2^54 := by
    rw [div_le_iff₀ (by positivity)]
    have : (ym.toNat:ℝ) ≤ 2^54 := by exact_mod_cast y54.le
    have : (1:ℝ) ≤ 2^k.toNat := one_le_pow₀ (by norm_num)
    nlinarith
  generalize (ym.toNat:ℝ)/2^k.toNat = Y at *
  generalize wave (q % 2 == 1) θ = A at *
  generalize wave (!(q % 2 == 1)) θ = B at *
  have p : |Y * (one n * |B| - one n * B)| ≤ 2^54 * 14 := by
    rw [abs_mul, abs_of_nonneg y0]; gcongr
  rw [abs_le] at a p ⊢
  constructor <;> linarith [a.1, a.2, p.1, p.2]

/-- **`asif_m64_tan_above` ends** for every argument but zero, with the side of `y`. -/
theorem _root_.AsIfReal.Math64.tan_above_ends (m : W64) (up down : W) (ym : W64) (k : W)
    (m0 : 0 < m.toNat) (m53 : m.toNat < 2^53) (d31 : down.toNat < 2^31) (y54 : ym.toNat < 2^54) :
    ∃ enough, ∀ fuel, enough ≤ fuel → asif_m64_tan_above fuel m up down ym k =
      some (if 2^10 * ((ym.toNat:ℝ)/2^k.toNat) < |tan (argument m up down)|
        then 1#32 else 0#32) := by
  have m0 : (m.toNat:ℤ) ≠ 0 := by omega
  have c0 : 0 < |cos (argument m up down)| := by
    rw [argument_dyadic]
    exact abs_pos.mpr fun c => cos_ne_dyadic 0 0 m0 (by rw [c]; norm_num)
  have ne : |tan (argument m up down)| ≠ 2^10 * ((ym.toNat:ℝ)/2^k.toNat) := by
    have ne : ∀ a b : ℤ, tan (argument m up down) ≠ a * 2^b := by
      intro a b
      rw [argument_dyadic]
      exact tan_ne_dyadic _ _ m0
    have e : 2^10 * ((ym.toNat:ℝ)/2^k.toNat) =
        ((2^10 * ym.toNat : ℤ) : ℝ) * 2^(-(k.toNat:ℤ)) := by
      rw [dyadic_nat]; push_cast; ring
    rw [e]
    intro c
    rcases abs_choice (tan (argument m up down)) with h | h <;> rw [h] at c
    · exact ne _ _ c
    · refine ne (-(2^10 * ym.toNat : ℤ)) (-(k.toNat:ℤ)) ?_
      rw [Int.cast_neg, neg_mul, ← c, neg_neg]
  simp only [tan_above_eq]
  have := (doubling_tells (start := k.toNat/64 + 5) (by omega) fun n hn =>
    tan_tells hn m up down ym k m53 d31 y54).2
  rw [tan_eq_sin_div_cos, abs_div] at ne ⊢
  generalize (ym.toNat:ℝ)/2^k.toNat = Y at *
  generalize |sin (argument m up down)| = S at *
  generalize |cos (argument m up down)| = C at *
  have pos : 0 < S/2^10 - Y*C ↔ 2^10 * Y < S/C := by
    rw [lt_div_iff₀ c0]; constructor <;> intro h <;> linarith
  simp only [pos] at this
  refine this fun z => ne ?_
  rw [div_eq_iff c0.ne']
  linarith

end AsIfReal.Math64.TanSide
