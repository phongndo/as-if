import AsIf.Math64.Atan2Integers
import AsIfReal.Math64.Atan2Core
import AsIfReal.Math64.Round

/-!
**Angles below `2^-61` in `atan2`**, where the angle is just below the quotient `q = m*2^k/d`:
`tiny_spec`. In units of `2^(k-66)` the angle lies strictly between the integer `v` of the C code
and `v+1`. No number and no midpoint of binary64 does (`halves_cell`), so all numbers there have the
rounding that `asif_m64_nearest` gives (`nearest_cell`). This holds for every exponent `k`: also for
a subnormal result, for a quotient that is a midpoint itself, and far below the least number.
-/

namespace AsIfReal.Math64.Atan2Quotient
open AsIf AsIf.Grid AsIf.Math64 AsIfReal.Math64.Atan2 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- A number `V` of at most 54 bits times a power of two is not strictly between `v` and `v+1`, for
an integer `v` of at least 65 bits. All are in units of a power of two. -/
theorem next_multiple {v V m t B S : ℕ} (hv : 2^64 ≤ v) (hV : V = m*2^t) (hm : m < 2^54)
    (h : v*2^B < V*2^S) : (v+1)*2^B ≤ V*2^S := by
  rcases Nat.le_total B S with le | le
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add, Nat.mul_comm (2^B), ← Nat.mul_assoc] at h ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.pow_add, Nat.mul_comm (2^S), ← Nat.mul_assoc] at h ⊢
    have h := Nat.lt_of_mul_lt_mul_right h
    refine Nat.mul_le_mul_right _ ?_
    have tj : j ≤ t := by
      by_contra n
      have p : 2^t ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      have a : V ≤ 2^54*2^j := hV ▸ Nat.mul_le_mul hm.le p
      have b : 2^64*2^j ≤ v*2^j := Nat.mul_le_mul_right _ hv
      have := Nat.two_pow_pos j
      omega
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le tj
    rw [hV, Nat.pow_add, Nat.mul_comm (2^j), ← Nat.mul_assoc] at h ⊢
    exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h)

variable {v : W128} {e : W} {x : ℝ} {f : Format}

/-- The cell of `v*2^e` in the sequence of numbers and midpoints also contains `(v+1)*2^e`, or ends
there. -/
theorem halves_cell (hf : f = .binary64) (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + v.toNat.log2 < 1024) :
    (asif_m64_halves v e).toNat < 2^53*2047 ∧
      half f (asif_m64_halves v e).toNat ≤ fixed v.toNat e.toInt ∧
      fixed (v.toNat + 1) e.toInt ≤ half f ((asif_m64_halves v e).toNat + 1) := by
  obtain ⟨lt, lo, -⟩ := halves_real hf hv he top
  refine ⟨lt, lo, ?_⟩
  subst hf
  obtain ⟨B, S, units, -, -, hi⟩ := halves_spec hv he top
  generalize (asif_m64_halves v e).toNat + 1 = i at hi ⊢
  have hi := next_multiple hv (Dyadic.fields (2^53) i) (by
    have := Nat.mod_lt i (show 0 < 2^53 by decide)
    unfold Dyadic.mant; split <;> omega) hi
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q + 1 := ⟨_, rfl⟩
  have q' : q = 1075 := hq
  have eq : fixed (v.toNat + 1) e.toInt = ((v.toNat + 1 : ℕ):ℝ) * 2^B / 2^S / 2^q := by
    unfold fixed
    rw [show e.toInt = (B:ℤ) - S - q by omega, zpow_sub₀ two_ne_zero,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  rw [eq]
  unfold half
  rw [← hq, show 2*Format.binary64.n = 2^53 from rfl]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast hi

/-- **All numbers strictly between `v*2^e` and `(v+1)*2^e` have one rounding**, which is the result
of `asif_m64_nearest(v, e)`. -/
theorem nearest_cell (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + v.toNat.log2 < 1024) (lo : fixed v.toNat e.toInt < x)
    (hi : x < fixed (v.toNat + 1) e.toInt) : Nearest64 x (asif_m64_nearest v e) := by
  obtain ⟨f, hf⟩ : ∃ f, f = Format.binary64 := ⟨_, rfl⟩
  obtain ⟨lt, h1, h2⟩ := halves_cell hf hv he top
  have n := nearest_eq lt
  have inf : f.inf = 0x7ff0000000000000 := by rw [hf]; rfl
  unfold Nearest64
  rw [← hf]
  generalize (asif_m64_halves v e).toNat = a at *
  generalize (asif_m64_nearest v e).toNat = c at *
  generalize fixed (v.toNat + 1) e.toInt = h at *
  exact (nearest_of_half (h := (x + h)/2) n n (by omega) h1 lo (by linarith) (by linarith)).1 rfl

/-- The angle in units: above the integer `V` and below the next one. `M*2^66/D` is the quotient in
these units `u`. -/
theorem between_units {M D V u q : ℝ} (u0 : 0 < u) (D0 : 0 < D) (D1 : D < 2^53)
    (V1 : V + 1 ≤ 2^67) (lo : V*D + 1 ≤ M*2^66) (hi : M*2^66 ≤ (V+1)*D) (hq : q = M*2^66/D*u)
    (q0 : 0 < q) (q1 : q ≤ 1/2^61) : V*u < arctan q ∧ arctan q < (V+1)*u := by
  have above : q ≤ (V+1)*u := by
    rw [hq]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ D0).mpr hi) u0.le
  have below : (V + 1/D)*u ≤ q := by
    rw [hq]
    refine mul_le_mul_of_nonneg_right ((le_div_iff₀ D0).mpr ?_) u0.le
    rw [add_mul, one_div_mul_cancel D0.ne']
    exact lo
  have gap : 1/2^53*u < 1/D*u := by gcongr
  have s := abs_le.mp (series_pos q0.le (by linarith [show (1:ℝ)/2^61 < 1 by norm_num]) 1)
  simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
  have loss : q^3 ≤ 1/2^55*u := by
    have two : q^2 ≤ (1/2^61)^2 := by gcongr
    calc q^3 = q^2*q := by ring
      _ ≤ (1/2^61)^2*((V+1)*u) := by gcongr
      _ ≤ (1/2^61)^2*(2^67*u) := by gcongr
      _ = _ := by ring
  constructor
  · rw [add_mul] at below
    norm_num at s gap loss below ⊢
    linarith [s.1]
  · have := lt_tan (arctan_pos.mpr q0) (arctan_lt_pi_div_two q)
    rw [tan_arctan] at this
    exact this.trans_le above

/-- **The rounding of a tiny angle**, for every exponent below `-61`. -/
theorem tiny_spec {m d : W64} {k : W} (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53)
    (d0 : 2^52 ≤ d.toNat) (d1 : d.toNat < 2^53) (k0 : -2^20 ≤ k.toInt) (k1 : k.toInt < -61) :
    Nearest64 (arctan ((m.toNat:ℝ)*2^k.toInt/d.toNat)) (asif_m64_atan2_tiny m d k) := by
  obtain ⟨v, hv, v0, v1, lo, hi⟩ := Atan2Integers.quotient_nat m0 m1 d0 d1
  have ek : (k - 66#32).toInt = k.toInt - 66 := by
    rw [BitVec.toInt_sub, show (66#32).toInt = 66 from rfl, Int.bmod_def]
    omega
  have two : (2:ℝ) ≠ 0 := by norm_num
  have M0 : (0:ℝ) < m.toNat := by exact_mod_cast (show 0 < m.toNat by omega)
  have M1 : (m.toNat:ℝ) ≤ 2^53 := by exact_mod_cast m1.le
  have D0 : (0:ℝ) < d.toNat := by exact_mod_cast (show 0 < d.toNat by omega)
  have D1 : (2:ℝ)^52 ≤ d.toNat := by exact_mod_cast d0
  have small : (2:ℝ)^k.toInt ≤ 2^(-62:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have q1 : (m.toNat:ℝ)*2^k.toInt/d.toNat ≤ 1/2^61 := by
    rw [div_le_iff₀ D0]
    calc (m.toNat:ℝ)*2^k.toInt ≤ 2^53*2^(-62:ℤ) := by gcongr
      _ = 1/2^61*2^52 := by norm_num
      _ ≤ _ := by gcongr
  have form : (m.toNat:ℝ)*2^k.toInt/d.toNat = (m.toNat:ℝ)*2^66/d.toNat*2^(k.toInt - 66) := by
    rw [show (2:ℝ)^k.toInt = 2^66*2^(k.toInt - 66) by
      rw [← zpow_natCast (2:ℝ) 66, ← zpow_add₀ two]; congr 1; omega]
    ring
  obtain ⟨low, high⟩ := between_units (u := 2^(k.toInt - 66)) (V := v) (M := m.toNat)
    (D := d.toNat) (by positivity) D0 (by exact_mod_cast d1) (by exact_mod_cast v1)
    (by exact_mod_cast lo) (by exact_mod_cast hi) form (by positivity) q1
  unfold asif_m64_atan2_tiny
  dsimp only
  generalize udiv ((BitVec.setWidth 128 m <<< 66) - 1#128) (BitVec.setWidth 128 d) = w at *
  subst hv
  refine nearest_cell v0 (by omega) ?_ ?_ ?_
  · have : w.toNat.log2 < 128 := (Nat.log2_lt (by omega)).mpr w.isLt
    omega
  · rw [ek]; exact low
  · rw [ek]
    unfold fixed
    push_cast
    exact high

end AsIfReal.Math64.Atan2Quotient
