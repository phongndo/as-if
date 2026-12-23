import AsIf.Math64.Round
import AsIfReal.Math64.Nearest

/-!
The last step of the binary64 functions, over the reals. An interval around the result gives two
codes. If they are equal, that code is the result. If they are neighbors, the result is one of the
two, and the side of the midpoint between them decides.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64

set_option exponentiation.threshold 2200

/-- The number `v*2^e` of the integer code. -/
noncomputable def scaled (v : ℕ) (e : ℤ) : ℝ := (v:ℝ) * (2:ℝ)^e

/-- Numbers and midpoints of a format in one sequence. -/
noncomputable def half (f : Format) (h : ℕ) : ℝ := (value (2*f.n) h : ℝ) / 2^(f.q+1)

variable {f : Format}

theorem half_even (i : ℕ) : half f (2*i) = point f i := by
  unfold half point
  rw [value_even, pow_succ]
  push_cast
  field_simp

theorem half_odd (i : ℕ) : half f (2*i+1) = cut f i := by
  unfold half cut
  rw [value_odd f.nt]

theorem twice_pos (f : Format) : 0 < 2*f.n := by have := f.nt; omega

theorem half_lt {i j : ℕ} (h : i < j) : half f i < half f j := by
  unfold half
  have : (value (2*f.n) i : ℝ) < value (2*f.n) j := by exact_mod_cast increasing (twice_pos f) h
  gcongr

theorem half_le {i j : ℕ} (h : i ≤ j) : half f i ≤ half f j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  exacts [le_rfl, (half_lt h).le]

theorem lt_of_half {i j : ℕ} (h : half f i < half f j) : i < j := by
  by_contra n
  exact absurd (half_le (not_lt.mp n)) (not_le.mpr h)

/-- The gap after a code is more than the number there divided by `4*n`. -/
theorem half_gap (i : ℕ) : half f i < (4*f.n : ℕ) * (half f (i+1) - half f i) := by
  unfold half
  have s : value (2*f.n) (i+1) = value (2*f.n) i + spacing (2*f.n) i := step (twice_pos f) i
  have l : value (2*f.n) i < 4*f.n * spacing (2*f.n) i := by
    unfold value
    have := Nat.mod_lt i (twice_pos f)
    apply Nat.mul_lt_mul_of_pos_right _ (spacing_pos _ i)
    split <;> omega
  have l : (value (2*f.n) i : ℝ) < (4*f.n : ℕ) * spacing (2*f.n) i := by exact_mod_cast l
  rw [s, ← sub_div, ← mul_div_assoc, Nat.cast_add, add_sub_cancel_left]
  gcongr

/-- An interval whose ends lie in the cells `a` and `b` of that sequence. With `c = (a+1)/2` the
rounding is `c` if `b` gives the same code, and else `c` or `c+1`. -/
theorem nearest_of_half {a b c d : ℕ} {l h x : ℝ} (hc : c = (a+1)/2) (hd : d = (b+1)/2)
    (hb : d ≤ f.inf) (al : half f a ≤ l) (lx : l < x) (xh : x < h) (hb' : h < half f (b+1)) :
    (c = d → Nearest f x c) ∧ (d = c + 1 → (cut f c < x → Nearest f x (c+1)) ∧
      (x < cut f c → Nearest f x c)) := by
  have below {i : ℕ} (hi : i < c) : cut f i < x := by
    rw [← half_odd]
    exact (half_le (by omega)).trans_lt (al.trans_lt lx)
  have above {i : ℕ} (hi : d ≤ i) : x < cut f i := by
    rw [← half_odd]
    exact (xh.trans hb').trans_le (half_le (by omega))
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨hb, fun i _ => ⟨fun h => .inl (below h), fun h => ?_⟩⟩
    by_contra n
    have := above (i := i) (by omega)
    rcases h with h | h <;> linarith [h]
  · rintro rfl
    refine ⟨fun side => ⟨hb, fun i _ => ⟨fun h => .inl ?_, fun h => ?_⟩⟩,
      fun side => ⟨by omega, fun i _ => ⟨fun h => .inl (below h), fun h => ?_⟩⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      exacts [below h, side]
    · by_contra n
      have := above (i := i) (by omega)
      rcases h with h | h <;> linarith [h]
    · by_contra n
      have := side.trans_le (cut_le (f := f) (not_lt.mp n))
      rcases h with h | h <;> linarith [h]

/-- The cells of the ends of a narrow interval are equal or adjacent. -/
theorem half_near {a b : ℕ} {l h : ℝ} (la : l < half f (a+1))
    (bh : half f b ≤ h) (narrow : (h - l) * (4*f.n : ℕ) ≤ l) : b ≤ a + 1 := by
  by_contra far
  have g := half_gap (f := f) (a+1)
  have bh := (half_le (f := f) (show a+1+1 ≤ b by omega)).trans bh
  have n : (0:ℝ) < (4*f.n : ℕ) := by have := f.nt; exact_mod_cast (by omega : 0 < 4*f.n)
  have : (h - l) * (4*f.n : ℕ) ≥ (4*f.n : ℕ) * (half f (a+1+1) - half f (a+1)) := by
    rw [mul_comm]
    gcongr
  linarith

variable {v w : W128} {e : W} {x : ℝ}

theorem halves_real (hf : f = .binary64) (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + v.toNat.log2 < 1024) :
    (asif_m64_halves v e).toNat < 2^53*2047 ∧
      half f (asif_m64_halves v e).toNat ≤ scaled v.toNat e.toInt ∧
      scaled v.toNat e.toInt < half f ((asif_m64_halves v e).toNat + 1) := by
  subst hf
  obtain ⟨B, S, units, lt, lo, hi⟩ := halves_spec hv he top
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q + 1 := ⟨_, rfl⟩
  have q' : q = 1075 := hq
  have n : 2^53 = 2*Format.binary64.n := rfl
  rw [n] at lo hi
  have eq : scaled v.toNat e.toInt = (v.toNat:ℝ) * 2^B / 2^S / 2^q := by
    unfold scaled
    rw [show e.toInt = (B:ℤ) - S - q by omega, zpow_sub₀ two_ne_zero,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, zpow_natCast]
    ring
  refine ⟨lt, ?_, ?_⟩ <;> rw [eq] <;> unfold half <;> rw [← hq]
  · gcongr
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast lo
  · gcongr
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hi

/-- **The rounding test on integers.** `v*2^e < x < w*2^e` encloses the result. If both ends give
the same code, it is the rounding of `x`. If not, and the interval is narrow, the codes are
neighbors `c` and `c+1`, and the side of `cut c` decides. -/
theorem nearest_cases (hv : 2^64 ≤ v.toNat) (he : -2^30 ≤ e.toInt)
    (top : e.toInt + w.toNat.log2 < 1024) (lo : scaled v.toNat e.toInt < x)
    (hi : x < scaled w.toNat e.toInt) :
    ((asif_m64_nearest v e).toNat = (asif_m64_nearest w e).toNat →
      Nearest64 x (asif_m64_nearest v e)) ∧
    ((asif_m64_nearest v e).toNat ≠ (asif_m64_nearest w e).toNat →
      (w.toNat - v.toNat) * 2^54 ≤ v.toNat → (asif_m64_nearest v e).toNat < 0x7ff0000000000000 ∧
      (cut .binary64 (asif_m64_nearest v e).toNat < x → Nearest64 x (asif_m64_nearest v e + 1#64)) ∧
      (x < cut .binary64 (asif_m64_nearest v e).toNat → Nearest64 x (asif_m64_nearest v e))) := by
  have two : (0:ℝ) < (2:ℝ)^e.toInt := by positivity
  have vw : v.toNat < w.toNat := by
    have := lo.trans hi
    unfold scaled at this
    exact_mod_cast lt_of_mul_lt_mul_right this two.le
  have logs : v.toNat.log2 ≤ w.toNat.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right vw.le
  -- Lean must not look into the numbers of the format.
  obtain ⟨f, hf⟩ : ∃ f, f = Format.binary64 := ⟨_, rfl⟩
  obtain ⟨bv, v1, v2⟩ := halves_real hf hv he (by omega)
  obtain ⟨bw, w1, w2⟩ := halves_real (v := w) hf (by omega) he top
  have nv := nearest_eq bv
  have nw := nearest_eq bw
  have inf : f.inf = 0x7ff0000000000000 := by rw [hf]; rfl
  have small (narrow : (w.toNat - v.toNat) * 2^54 ≤ v.toNat) :
      (scaled w.toNat e.toInt - scaled v.toNat e.toInt) * (4*f.n : ℕ) ≤
        scaled v.toNat e.toInt := by
    rw [show 4*f.n = 2^54 by rw [hf]; rfl]
    unfold scaled
    have : ((w.toNat:ℝ) - v.toNat) * (2^54 : ℕ) ≤ v.toNat := by
      rw [← Nat.cast_sub vw.le]
      exact_mod_cast narrow
    calc _ = ((w.toNat:ℝ) - v.toNat) * (2^54 : ℕ) * 2^e.toInt := by ring
      _ ≤ _ := by gcongr
  have succ (h : (asif_m64_nearest v e).toNat < 0x7ff0000000000000) :
      (asif_m64_nearest v e + 1#64).toNat = (asif_m64_nearest v e).toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
    omega
  unfold Nearest64
  rw [← hf]
  generalize (asif_m64_halves v e).toNat = a at *
  generalize (asif_m64_halves w e).toNat = b at *
  generalize (asif_m64_nearest v e + 1#64).toNat = c' at *
  generalize (asif_m64_nearest v e).toNat = c at *
  generalize (asif_m64_nearest w e).toNat = d at *
  generalize scaled v.toNat e.toInt = l at *
  generalize scaled w.toNat e.toInt = h at *
  have hd : d ≤ f.inf := by omega
  have order : a < b + 1 := lt_of_half (v1.trans_lt ((lo.trans hi).trans w2))
  obtain ⟨same, next⟩ := nearest_of_half nv nw hd v1 lo hi w2
  refine ⟨same, fun ne narrow => ?_⟩
  have near : b ≤ a + 1 := half_near v2 w1 (small narrow)
  have fin : c < 0x7ff0000000000000 := by omega
  rw [succ fin]
  exact ⟨fin, next (by omega)⟩

/-- `asif_m64_mid(c)` is the midpoint after the code `c`. -/
theorem mid_real {c : W64} (hc : c.toNat < 0x7ff0000000000000) :
    2^63 ≤ (asif_m64_mid c).m.toNat ∧ -1138 ≤ (asif_m64_mid c).e.toInt ∧
      (asif_m64_mid c).e.toInt ≤ 970 ∧
      scaled (asif_m64_mid c).m.toNat (asif_m64_mid c).e.toInt = cut .binary64 c.toNat := by
  obtain ⟨z, hz, lo, eq, val⟩ := mid_spec hc
  refine ⟨lo, by omega, by omega, ?_⟩
  unfold scaled cut
  have val : ((value (2^52) c.toNat + value (2^52) (c.toNat+1) : ℕ) : ℝ) * 2^z =
      (asif_m64_mid c).m.toNat * 2^(c.toNat/2^52 - 1) := by exact_mod_cast val
  have n : Format.binary64.n = 2^52 := rfl
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q + 1 := ⟨_, rfl⟩
  have q' : q = 1075 := hq
  rw [n, ← hq, show (asif_m64_mid c).e.toInt = ((c.toNat/2^52 - 1 : ℕ) : ℤ) - q - z by omega,
    eq_div_iff (by positivity), zpow_sub₀ two_ne_zero, zpow_sub₀ two_ne_zero,
    zpow_natCast, zpow_natCast, zpow_natCast]
  field_simp
  linarith [val]

end AsIfReal.Math64
