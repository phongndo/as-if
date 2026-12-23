import AsIfReal.Math64.Atan2Core
import AsIfReal.Math64.Convert
import AsIf.Math64.Source.Atan2f

/-!
The reduction in the fast path of `atan2f`: the integer `i` with `i/4` next to `n/d`, and the
quotient `T`, whose two parts are exact in binary64.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {a b c n d t y : W64} {v w : ℝ} {e : ℤ} {B C : ℤ}

/-! Numbers with few bits, on which the operations are exact. -/

theorem constant {m : ℤ} {k n : ℕ} (h : Float64.val c = m * 2^k) (e : n + k = 1074) :
    real64 c = m/2^n := by
  unfold real64
  rw [h, ← e, pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_div_mul_right _ _ (by positivity)]

theorem fin (h : c.toNat % 2^63 < 0x7ff0000000000000) : finite c := h

/-- `v` is an integer of at most `B` units of `2^e`. -/
def Short (v : ℝ) (e B : ℤ) : Prop := ∃ m : ℤ, v = m*2^e ∧ |m| ≤ B

theorem Short.add (h : Short v e B) (g : Short w e C) : Short (v+w) e (B+C) := by
  obtain ⟨m, rfl, hm⟩ := h
  obtain ⟨k, rfl, hk⟩ := g
  exact ⟨m+k, by push_cast; ring, (abs_add_le _ _).trans (add_le_add hm hk)⟩

theorem Short.sub (h : Short v e B) (g : Short w e C) : Short (v-w) e (B+C) := by
  obtain ⟨m, rfl, hm⟩ := h
  obtain ⟨k, rfl, hk⟩ := g
  exact ⟨m-k, by push_cast; ring, (abs_sub _ _).trans (add_le_add hm hk)⟩

theorem Short.times (h : Short v e B) {k : ℕ} {K : ℤ} (hk : (k:ℤ) ≤ K) : Short (k*v) e (K*B) := by
  obtain ⟨m, rfl, hm⟩ := h
  refine ⟨k*m, by push_cast; ring, ?_⟩
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg k)]
  exact mul_le_mul hk hm (abs_nonneg _) ((Int.natCast_nonneg k).trans hk)

theorem Short.mono (h : Short v e B) (le : B ≤ C) : Short v e C := by
  obtain ⟨m, e, hm⟩ := h
  exact ⟨m, e, hm.trans le⟩

theorem Short.exact (h : Short v e B) (r : Rounded64 v y) (hB : B ≤ 2^53) (lo : -1074 ≤ e)
    (hi : e ≤ 900) : finite y ∧ real64 y = v := by
  obtain ⟨m, eq, hm⟩ := h
  refine r.exact_of eq (hm.trans hB) lo ?_
  have m1 : |(m:ℝ)| ≤ 2^53 := by rw [← Int.cast_abs]; exact_mod_cast hm.trans hB
  have e1 : (2:ℝ)^e ≤ 2^900 := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hi)
  have e0 : (0:ℝ) < 2^e := by positivity
  rw [eq, abs_mul, abs_of_pos e0]
  calc |(m:ℝ)| * 2^e ≤ 2^53 * 2^900 := mul_le_mul m1 e1 e0.le (by positivity)
    _ = 2^953 := by rw [← pow_add]
    _ ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- A positive number of 24 bits in the range of binary32. -/
structure Bits24 (w : W64) (N e : ℤ) : Prop where
  fin : finite w
  val : real64 w = N*2^e
  lo : 2^23 ≤ N
  hi : N < 2^24
  low : -172 ≤ e
  high : e ≤ 104

theorem Bits24.pos {N : ℤ} (h : Bits24 a N e) : 0 < real64 a := by
  have : (0:ℝ) < N := by exact_mod_cast (show (0:ℤ) < N by have := h.lo; omega)
  rw [h.val]; positivity

theorem Bits24.short {N : ℤ} (h : Bits24 a N e) : Short (real64 a) e (2^24) :=
  ⟨N, h.val, by have := h.lo; have := h.hi; rw [abs_of_nonneg] <;> omega⟩

/-- A product with a small integer. -/
theorem times_exact {N : ℤ} (h : Bits24 a N e) (fc : finite c) {k : ℕ} (hk : k ≤ 8)
    (ec : real64 c = k) : finite (dmul c a) ∧ real64 (dmul c a) = k * real64 a := by
  have r := dmul_rounded fc h.fin
  rw [ec] at r
  exact (h.short.times (K := 8) (by exact_mod_cast hk)).exact r (by norm_num)
    (by have := h.low; omega) (by have := h.high; omega)

/-! The point of the table next to `n/d`, and the quotient. -/

/-- `i` in the C code. -/
def index (n d : W64) : W :=
  (((bit (dlt d (dmul 0x4020000000000000#64 n))) +
    (bit (dlt (dmul 0x4008000000000000#64 d) (dmul 0x4020000000000000#64 n)))) +
    (bit (dlt (dmul 0x4014000000000000#64 d) (dmul 0x4020000000000000#64 n)))) +
    (bit (dlt (dmul 0x401c000000000000#64 d) (dmul 0x4020000000000000#64 n)))

theorem index_spec {N D e f : ℤ} (hn : Bits24 n N e) (hd : Bits24 d D f)
    (le : real64 n ≤ real64 d) : ∃ j : ℕ, j ≤ 4 ∧ index n d = BitVec.ofNat 32 j ∧
      |4*real64 n - j*real64 d| ≤ real64 d/2 ∧ (j ≠ 0 → real64 d < 8*real64 n) := by
  obtain ⟨f8, e8⟩ := times_exact hn (c := 0x4020000000000000#64) (fin (by decide)) (k := 8)
    le_rfl
    (by rw [constant (m := 8) (k := 1074) (n := 0) (by decide +kernel) rfl]; norm_num)
  obtain ⟨f3, e3⟩ := times_exact hd (c := 0x4008000000000000#64) (fin (by decide)) (k := 3)
    (by norm_num)
    (by rw [constant (m := 3) (k := 1074) (n := 0) (by decide +kernel) rfl]; norm_num)
  obtain ⟨f5, e5⟩ := times_exact hd (c := 0x4014000000000000#64) (fin (by decide)) (k := 5)
    (by norm_num)
    (by rw [constant (m := 5) (k := 1074) (n := 0) (by decide +kernel) rfl]; norm_num)
  obtain ⟨f7, e7⟩ := times_exact hd (c := 0x401c000000000000#64) (fin (by decide)) (k := 7)
    (by norm_num)
    (by rw [constant (m := 7) (k := 1074) (n := 0) (by decide +kernel) rfl]; norm_num)
  have d0 := hd.pos
  have n0 := hn.pos
  have c1 := dlt_iff hd.fin f8
  have c3 := dlt_iff f3 f8
  have c5 := dlt_iff f5 f8
  have c7 := dlt_iff f7 f8
  rw [e8] at c1 c3 c5 c7
  rw [e3] at c3
  rw [e5] at c5
  rw [e7] at c7
  push_cast at c1 c3 c5 c7
  unfold index
  generalize dlt d (dmul 0x4020000000000000#64 n) = q1 at *
  generalize dlt (dmul 0x4008000000000000#64 d) (dmul 0x4020000000000000#64 n) = q3 at *
  generalize dlt (dmul 0x4014000000000000#64 d) (dmul 0x4020000000000000#64 n) = q5 at *
  generalize dlt (dmul 0x401c000000000000#64 d) (dmul 0x4020000000000000#64 n) = q7 at *
  generalize real64 n = x at *
  generalize real64 d = z at *
  rcases lt_or_ge (7*z) (8*x) with g7 | g7
  · refine ⟨4, le_rfl, ?_, ?_, fun _ => by linarith⟩
    · rw [c1.mpr (by linarith), c3.mpr (by linarith), c5.mpr (by linarith), c7.mpr g7]; rfl
    · push_cast; rw [abs_le]; constructor <;> linarith
  rw [Bool.eq_false_iff.mpr (mt c7.mp (not_lt.mpr g7))]
  rcases lt_or_ge (5*z) (8*x) with g5 | g5
  · refine ⟨3, by norm_num, ?_, ?_, fun _ => by linarith⟩
    · rw [c1.mpr (by linarith), c3.mpr (by linarith), c5.mpr g5]; rfl
    · push_cast; rw [abs_le]; constructor <;> linarith
  rw [Bool.eq_false_iff.mpr (mt c5.mp (not_lt.mpr g5))]
  rcases lt_or_ge (3*z) (8*x) with g3 | g3
  · refine ⟨2, by norm_num, ?_, ?_, fun _ => by linarith⟩
    · rw [c1.mpr (by linarith), c3.mpr g3]; rfl
    · push_cast; rw [abs_le]; constructor <;> linarith
  rw [Bool.eq_false_iff.mpr (mt c3.mp (not_lt.mpr g3))]
  rcases lt_or_ge z (8*x) with g1 | g1
  · refine ⟨1, by norm_num, ?_, ?_, fun _ => g1⟩
    · rw [c1.mpr g1]; rfl
    · push_cast; rw [abs_le]; constructor <;> linarith
  · refine ⟨0, by norm_num, ?_, ?_, fun h => absurd rfl h⟩
    · rw [Bool.eq_false_iff.mpr (mt c1.mp (not_lt.mpr g1))]; rfl
    · push_cast; rw [abs_le]; constructor <;> linarith

/-- For `d < 8n` both numbers are short in the units of `n`. -/
theorem common {N D e f : ℤ} (hn : Bits24 n N e) (hd : Bits24 d D f) (le : real64 n ≤ real64 d)
    (lt : real64 d < 8*real64 n) : Short (real64 d) e (2^27) := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  have N1 : (N:ℝ) < 2^24 := by exact_mod_cast hn.hi
  have N0 : (2:ℝ)^23 ≤ N := by exact_mod_cast hn.lo
  have D1 : (D:ℝ) < 2^24 := by exact_mod_cast hd.hi
  have D0 : (2:ℝ)^23 ≤ D := by exact_mod_cast hd.lo
  rw [hn.val, hd.val] at le lt
  have ef : e ≤ f := by
    by_contra c
    have : (2:ℝ)^(f+1) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ two, zpow_one] at this
    have p : (0:ℝ) < 2^f := by positivity
    nlinarith [mul_le_mul N0 this (by positivity) (by linarith)]
  have fe : f ≤ e + 3 := by
    by_contra c
    have : (2:ℝ)^(e+4) ≤ 2^f := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ two, show (2:ℝ)^(4:ℤ) = 16 by norm_num] at this
    have p : (0:ℝ) < 2^e := by positivity
    nlinarith [mul_le_mul D0 this (by positivity) (by linarith)]
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ f - e by omega)
  refine ⟨D*2^k, ?_, ?_⟩
  · rw [hd.val, show f = k + e by omega, zpow_add₀ two, zpow_natCast]; push_cast; ring
  · have k3 : k ≤ 3 := by omega
    have : (2:ℤ)^k ≤ 2^3 := pow_le_pow_right₀ (by norm_num) k3
    have D2 := hd.hi
    have D3 := hd.lo
    rw [abs_of_nonneg (by positivity)]
    calc D * 2^k ≤ 2^24 * 2^3 := mul_le_mul D2.le this (by positivity) (by norm_num)
      _ = 2^27 := by norm_num

/-- `t` in the C code. -/
def quotient (same : Bool) (n d : W64) (i : W) : W64 :=
  ddiv (cond same (dsub (dmul 0x4010000000000000#64 n) (dmul (u32d i) d))
      (dsub (dmul (u32d i) d) (dmul 0x4010000000000000#64 n)))
    (dadd (dmul 0x4010000000000000#64 d) (dmul (u32d i) n))

/-- **The quotient has one rounding.** -/
theorem quotient_spec {N D e f : ℤ} (hn : Bits24 n N e) (hd : Bits24 d D f)
    (le : real64 n ≤ real64 d) {j : ℕ} (hj : j ≤ 4) (lt : j ≠ 0 → real64 d < 8*real64 n)
    (near : |4*real64 n - j*real64 d| ≤ real64 d/2) (same : Bool) {T : ℝ}
    (hT : T = (4*real64 n - j*real64 d)/(4*real64 d + j*real64 n)) :
    finite (quotient same n d (BitVec.ofNat 32 j)) ∧
      |real64 (quotient same n d (BitVec.ofNat 32 j)) - cond same T (-T)| ≤ |T|/2^53 + tiny := by
  have four : real64 0x4010000000000000#64 = (4:ℕ) := by
    rw [constant (m := 4) (k := 1074) (n := 0) (by decide +kernel) rfl]; norm_num
  obtain ⟨fc, ec⟩ := u32d_exact (BitVec.ofNat 32 j)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ec
  obtain ⟨f1, e1⟩ := times_exact hn (c := 0x4010000000000000#64) (fin (by decide))
    (by norm_num) four
  obtain ⟨f2, e2⟩ := times_exact hd fc (by omega) ec
  obtain ⟨f3, e3⟩ := times_exact hd (c := 0x4010000000000000#64) (fin (by decide))
    (by norm_num) four
  obtain ⟨f4, e4⟩ := times_exact hn fc (by omega) ec
  rw [Nat.cast_ofNat] at e1 e3
  have d0 := hd.pos
  have n0 := hn.pos
  have en := hn.low
  have en' := hn.high
  have ed := hd.low
  have ed' := hd.high
  have num : ∃ e', -1074 ≤ e' ∧ e' ≤ 900 ∧ Short (4*real64 n - j*real64 d) e' (2^53) := by
    refine ⟨e, by omega, by omega, ?_⟩
    have s := hn.short.times (k := 4) (K := 4) le_rfl
    by_cases h : j = 0
    · subst h
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact s.mono (by norm_num)
    · exact (s.sub ((common hn hd le (lt h)).times (K := 4) (by exact_mod_cast hj))).mono
        (by norm_num)
  have den : ∃ e', -1074 ≤ e' ∧ e' ≤ 900 ∧ Short (4*real64 d + j*real64 n) e' (2^53) := by
    by_cases h : j = 0
    · subst h
      refine ⟨f, by omega, by omega, ?_⟩
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact (hd.short.times (k := 4) (K := 4) le_rfl).mono (by norm_num)
    · refine ⟨e, by omega, by omega, ?_⟩
      exact (((common hn hd le (lt h)).times (k := 4) (K := 4) le_rfl).add
        (hn.short.times (K := 4) (by exact_mod_cast hj))).mono (by norm_num)
  obtain ⟨x1, l1, h1, s1⟩ := num
  obtain ⟨x2, l2, h2, s2⟩ := den
  have r2 := dadd_rounded f3 f4
  rw [e3, e4] at r2
  obtain ⟨g2, v2⟩ := s2.exact r2 le_rfl l2 h2
  have j0 : (0:ℝ) ≤ j * real64 n := by positivity
  have p : 0 < 4*real64 d + j*real64 n := by linarith
  have bound : |T| ≤ 1 := by
    rw [hT, abs_div, abs_of_pos p, div_le_one p]; linarith
  have range : |T| ≤ 2^1023 := bound.trans (one_le_pow₀ (by norm_num))
  unfold quotient
  cases same
  · have r1 := dsub_rounded f2 f1
    rw [e1, e2] at r1
    have s1' : Short (j*real64 d - 4*real64 n) x1 (2^53) := by
      obtain ⟨m, eq, hm⟩ := s1
      exact ⟨-m, by push_cast; linarith, by rwa [abs_neg]⟩
    obtain ⟨g1, v1⟩ := s1'.exact r1 le_rfl l1 h1
    have eq : (j*real64 d - 4*real64 n)/(4*real64 d + j*real64 n) = -T := by
      rw [hT, ← neg_div, neg_sub]
    have q := ddiv_spec g1 g2 (by rw [v2]; exact p.ne') (by rwa [v1, v2, eq, abs_neg])
    rwa [v1, v2, eq, abs_neg] at q
  · have r1 := dsub_rounded f1 f2
    rw [e1, e2] at r1
    obtain ⟨g1, v1⟩ := s1.exact r1 le_rfl l1 h1
    have q := ddiv_spec g1 g2 (by rw [v2]; exact p.ne') (by rwa [v1, v2, ← hT])
    rwa [v1, v2, ← hT] at q

end AsIfReal.Math64.Atan2
