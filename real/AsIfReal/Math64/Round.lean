import AsIf.Math64.Round
import AsIfReal.Math64.Ops

/-!
The last step of the binary64 functions, over the reals. An interval around the result gives two
codes. If they are equal, that code is the result. If they are neighbors, the result is one of the
two, and the side of the midpoint between them decides.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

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

/-! From a double-double to the integer. -/

theorem trunc_real {z : ℤ} {u : ℕ} (u0 : 0 < u) (fs : |(z:ℝ)/u| < 2^63) :
    |((BitVec.ofInt 64 (z.tdiv u)).toInt : ℝ) - (z:ℝ)/u| < 1 ∧
      |((BitVec.ofInt 64 (z.tdiv u)).toInt : ℝ)| ≤ |(z:ℝ)/u| := by
  have ur : (0:ℝ) < u := by exact_mod_cast u0
  have split : z.tdiv u * u + z.tmod u = z := Int.tdiv_mul_add_tmod z u
  have small : |z.tmod u| < u := by
    have := Int.tmod_lt_of_pos z (b := u) (by exact_mod_cast u0)
    have := Int.lt_tmod_of_pos z (b := u) (by exact_mod_cast u0)
    rw [abs_lt]; constructor <;> omega
  have less : |z.tdiv u| * u ≤ |z| := by
    have h : (z.tdiv u).natAbs * u ≤ z.natAbs := by
      rw [Int.natAbs_tdiv, Int.natAbs_natCast]
      exact Nat.div_mul_le_self _ _
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h
  have lessr : |((z.tdiv u : ℤ) : ℝ)| ≤ |(z:ℝ)/u| := by
    rw [abs_div, abs_of_pos ur, le_div_iff₀ ur, ← Int.cast_abs, ← Int.cast_abs]
    exact_mod_cast less
  have fit : |z.tdiv u| < 2^63 := by
    have := lessr.trans_lt fs
    rw [← Int.cast_abs] at this
    exact_mod_cast this
  have e : (BitVec.ofInt 64 (z.tdiv u)).toInt = z.tdiv u := by
    rw [abs_lt] at fit
    rw [BitVec.toInt_ofInt, Int.bmod_def]
    omega
  rw [e]
  refine ⟨?_, lessr⟩
  have : ((z.tdiv u : ℤ) : ℝ) - (z:ℝ)/u = -((z.tmod u : ℤ) : ℝ)/u := by
    rw [eq_div_iff ur.ne', sub_mul, div_mul_cancel₀ _ ur.ne']
    have := congrArg (Int.cast (R := ℝ)) split
    push_cast at this
    linarith
  rw [this, abs_div, abs_neg, abs_of_pos ur, div_lt_one ur, ← Int.cast_abs]
  exact_mod_cast small

/-- The conversion to `int64_t` drops the fraction. -/
theorem d2i64_real {s : W64} (fs : |real64 s| < 2^63) :
    |((d2i64 s).toInt : ℝ) - real64 s| < 1 ∧ |((d2i64 s).toInt : ℝ)| ≤ |real64 s| := by
  have r : real64 s = (Float64.val s : ℝ)/(2^1074 : ℕ) := by
    unfold real64; rw [Nat.cast_pow, Nat.cast_ofNat]
  have t : d2i64 s = BitVec.ofInt 64 ((Float64.val s).tdiv (2^1074 : ℕ)) := by
    unfold d2i64; rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [r] at fs ⊢
  rw [t]
  exact trunc_real (Nat.pow_pos (by decide)) fs

/-- A positive normal number, from the fields of its word. -/
theorem real64_normal {w : W64} (h : w.toNat < 2^63) (hb : 1 ≤ w.toNat/2^52) :
    real64 w = ((2^52 + w.toNat % 2^52 : ℕ) : ℝ) * 2^(((w.toNat/2^52 : ℕ) : ℤ) - 1075) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Format.binary64.q := ⟨_, rfl⟩
  have q' : q = 1074 := hq
  have v : value (2^52) w.toNat = (2^52 + w.toNat % 2^52) * 2^(w.toNat/2^52 - 1) := by
    unfold value spacing
    rw [ite_eq_right (by omega)]
  rw [real64_pos h]
  unfold point
  rw [show Format.binary64.n = 2^52 from rfl, v, ← hq,
    show ((w.toNat/2^52 : ℕ) : ℤ) - 1075 = ((w.toNat/2^52 - 1 : ℕ) : ℤ) - q by omega,
    zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  push_cast
  ring

/-- The word of a power of two. -/
theorem real64_power {w : W64} {b : ℕ} (t : w.toNat = b * 2^52) (h1 : 1 ≤ b) (h2 : b ≤ 2046) :
    Float64.finite w ∧ real64 w = 2^((b : ℤ) - 1023) := by
  have d : w.toNat/2^52 = b := by rw [t]; exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))
  have r : w.toNat % 2^52 = 0 := by rw [t]; exact Nat.mul_mod_left _ _
  constructor
  · change w.toNat % 2^63 < 0x7ff0000000000000
    omega
  · have h := real64_normal (w := w) (by omega) (by omega)
    rw [d, r, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2:ℝ) 52,
      ← zpow_add₀ two_ne_zero, show ((52:ℕ):ℤ) + ((b:ℤ) - 1075) = (b:ℤ) - 1023 by omega] at h
    exact h

theorem real64_pow {j : W64} (h1 : 1 ≤ j.toNat) (h2 : j.toNat ≤ 2046) :
    Float64.finite (j <<< 52) ∧ real64 (j <<< 52) = 2^((j.toNat : ℤ) - 1023) := by
  refine real64_power ?_ h1 h2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

/-- The sum of a long positive integer and a short one of either sign. -/
theorem sum_toNat {m t : W64} (m1 : 2^52 ≤ m.toNat) (m2 : m.toNat < 2^53) :
    ((BitVec.setWidth 128 m <<< 61 + BitVec.signExtend 128 t).toNat : ℤ) =
      m.toNat * 2^61 + t.toInt := by
  have tl := t.toInt_lt
  have tg := t.le_toInt
  have a : (BitVec.setWidth 128 m <<< 61).toNat = m.toNat * 2^61 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show m.toNat < 2^128 by omega), Nat.mod_eq_of_lt (by omega)]
  have e : (BitVec.signExtend 128 t).toInt = t.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have n : ((BitVec.signExtend 128 t).toNat : ℤ) = t.toInt ∨
      ((BitVec.signExtend 128 t).toNat : ℤ) = t.toInt + 2^128 := by
    rw [← e, BitVec.toInt_eq_toNat_cond]
    split
    · exact .inl rfl
    · right; push_cast; ring
  rw [BitVec.toNat_add, a]
  omega

/-- **From a double-double to an integer.** `asif_m64_to_fix(hi, lo)` is `hi + lo` with an error
below one unit. -/
theorem to_fix_real {hi lo : W64} (fh : Float64.finite hi) (fl : Float64.finite lo)
    (big : (2:ℝ)^(-900:ℤ) ≤ real64 hi) (small : |real64 lo| ≤ real64 hi / 2^51) :
    2^112 ≤ (asif_m64_to_fix hi lo).v.toNat ∧ (asif_m64_to_fix hi lo).v.toNat < 2^115 ∧
      -1036 ≤ (asif_m64_to_fix hi lo).e.toInt ∧ (asif_m64_to_fix hi lo).e.toInt ≤ 910 ∧
      |scaled (asif_m64_to_fix hi lo).v.toNat (asif_m64_to_fix hi lo).e.toInt -
        (real64 hi + real64 lo)| < 2^(asif_m64_to_fix hi lo).e.toInt := by
  have h0 : 0 < real64 hi := lt_of_lt_of_le (by positivity) big
  have pos : hi.toNat < 2^63 := by
    by_contra n
    exact absurd ((real64_code hi).2.2 (not_lt.mp n)) (not_le.mpr h0)
  have fin : hi.toNat < 0x7ff0000000000000 := by
    have : hi.toNat % 2^63 < 0x7ff0000000000000 := fh
    omega
  have p900 : real64 (123#64 <<< 52) = (2:ℝ)^(-900:ℤ) := by
    rw [(real64_pow (j := 123#64) (by decide) (by decide)).2, show (123#64).toNat = 123 from rfl]
    norm_num
  have exp : 123 ≤ hi.toNat/2^52 := by
    by_contra n
    have lt : hi.toNat < (123#64 <<< 52).toNat := by
      rw [show (123#64 <<< 52).toNat = 123*2^52 from by decide]; omega
    have := point_lt (f := .binary64) lt
    rw [← real64_pos pos, ← real64_pos (by decide), p900] at this
    linarith
  have hv := real64_normal pos (by omega)
  unfold asif_m64_to_fix
  extract_lets u b m s v
  have bn : b.toNat = hi.toNat/2^52 := by
    simp only [b, u, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have mn : m.toNat = 2^52 + hi.toNat % 2^52 := by
    have f : (u &&& 0xfffffffffffff#64).toNat = hi.toNat % 2^52 := by
      rw [BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2^52-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    simp only [m]
    rw [BitVec.or_comm, BitVec.toNat_or, f, show (0x10000000000000#64).toNat = 2^52*1 from rfl,
      ← Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one]
  rw [← bn, ← mn] at hv
  have b2 : b.toNat ≤ 2046 := by omega
  have m1 : 2^52 ≤ m.toNat := by omega
  have m2 : m.toNat < 2^53 := by omega
  -- The factor of `lo`.
  have jn : (0x86f#64 - b).toNat = 2159 - b.toNat := by
    rw [BitVec.toNat_sub, show (0x86f#64).toNat = 2159 from rfl]
    omega
  obtain ⟨fc, hc⟩ := real64_pow (j := 0x86f#64 - b) (by omega) (by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = 1136 - b.toNat := ⟨_, rfl⟩
  have hc : real64 ((0x86f#64 - b) <<< 52) = 2^k := by
    rw [hc, jn]; congr 1; omega
  have ei : (BitVec.setWidth 32 b - 0x470#32).toInt = -k := by
    have w : (BitVec.setWidth 32 b).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have : (BitVec.setWidth 32 b).toInt = b.toNat := by
      rw [BitVec.toInt_eq_toNat_of_lt (by omega), w]
    rw [BitVec.toInt_sub, this, show (0x470#32).toInt = 1136 from rfl, Int.bmod_def]
    omega
  have two : (0:ℝ) < 2^k := by positivity
  have hv' : real64 hi * 2^k = m.toNat * 2^61 := by
    rw [hv, mul_assoc, ← zpow_add₀ two_ne_zero, show ((b.toNat:ℤ) - 1075 + k) = (61:ℕ) by omega,
      zpow_natCast]
  -- The scaled `lo` fits, and its truncation is off by less than one.
  have fits : |real64 lo * 2^k| ≤ 2^63 - 2^10 := by
    rw [abs_mul, abs_of_pos two]
    have h : |real64 lo| * 2^k ≤ real64 hi * 2^k / 2^51 := by
      rw [mul_div_right_comm]; gcongr
    rw [hv'] at h
    have : (m.toNat : ℝ) ≤ 2^53 - 1 := by
      have : (m.toNat : ℝ) + 1 ≤ 2^53 := by exact_mod_cast m2
      linarith
    refine h.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have r : |real64 lo * 2^k| ≤ 2^1023 := fits.trans (by
    have : (2:ℝ)^63 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith)
  have near : |((d2i64 s).toInt : ℝ) - real64 lo * 2^k| < 1 := by
    by_cases n : (2:ℝ)^(-1022:ℤ) ≤ |real64 lo * 2^k| ∨ 0 ≤ k
    · obtain ⟨-, e⟩ := dmul_pow fl fc hc r n
      have e : real64 s = real64 lo * 2^k := e
      rw [← e]
      exact (d2i64_real (by rw [e]; linarith)).1
    · rw [not_or, not_le] at n
      obtain ⟨-, e⟩ := dmul_pow_error fl fc hc r
      have e : |real64 s - real64 lo * 2^k| ≤ tiny := e
      have t : tiny ≤ 1/4 := by
        unfold tiny
        have : (2:ℝ)^2 ≤ 2^1075 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have q : (2:ℝ)^(-1022:ℤ) ≤ 1/4 := by
        have : (2:ℝ)^(-1022:ℤ) ≤ 2^(-2:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        exact this.trans (by norm_num)
      have l : |real64 lo * 2^k| < 1/4 := n.1.trans_le q
      clear q n
      generalize tiny = u at e t
      have sl : |real64 s| < 1 := by
        have := abs_sub_abs_le_abs_sub (real64 s) (real64 lo * 2^k)
        linarith
      have z := (d2i64_real (s := s) (by linarith)).2.trans_lt sl
      have z : (d2i64 s).toInt = 0 := by
        rw [← Int.cast_abs] at z
        have : |(d2i64 s).toInt| < 1 := by exact_mod_cast z
        exact Int.abs_lt_one_iff.mp this
      rw [z, Int.cast_zero, zero_sub, abs_neg]
      linarith
  have vn : (v.toNat : ℤ) = m.toNat * 2^61 + (d2i64 s).toInt := sum_toNat m1 m2
  have tl := (d2i64 s).toInt_lt
  have tg := (d2i64 s).le_toInt
  change 2^112 ≤ v.toNat ∧ v.toNat < 2^115 ∧ -1036 ≤ (BitVec.setWidth 32 b - 0x470#32).toInt ∧
    (BitVec.setWidth 32 b - 0x470#32).toInt ≤ 910 ∧
    |scaled v.toNat (BitVec.setWidth 32 b - 0x470#32).toInt - (real64 hi + real64 lo)| <
      2^(BitVec.setWidth 32 b - 0x470#32).toInt
  rw [ei]
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  have vr : (v.toNat : ℝ) = m.toNat * 2^61 + ((d2i64 s).toInt : ℝ) := by exact_mod_cast vn
  have inv : (2:ℝ)^(-k) * 2^k = 1 := by
    rw [← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero]
  have e : scaled v.toNat (-k) - (real64 hi + real64 lo) =
      (((d2i64 s).toInt : ℝ) - real64 lo * 2^k) * 2^(-k) := by
    unfold scaled
    rw [vr, ← hv']
    linear_combination (real64 hi + real64 lo) * inv
  have p : (0:ℝ) < 2^(-k) := by positivity
  rw [e, abs_mul, abs_of_pos p]
  exact mul_lt_of_lt_one_left p near

end AsIfReal.Math64
