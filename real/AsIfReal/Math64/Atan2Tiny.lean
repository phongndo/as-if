import AsIfReal.Math64.Atan2Angle
import AsIfReal.Math64.Round32

/-!
**Angles below `2^-25` in `atan2f`**, where the angle is just below the quotient `b/a`: `tiny_spec`.
The quotient of two numbers of 24 bits is a midpoint of binary32, or more than `2^-49` of its value
away from it (`apart`). Before that, the arguments of the C code as numbers of 24 bits.
-/

namespace AsIfReal.Math64.Atan2
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real TrigSide

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-! Codes and values. -/

theorem value_normal {n e m : ℕ} (hn : 0 < n) (he : 1 ≤ e) (hm : m < n) :
    value n (e*n + m) = (n + m)*2^(e-1) := by
  have h1 : (e*n + m)/n = e := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hm, Nat.add_zero]
  have h2 : (e*n + m)%n = m := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  unfold value spacing
  rw [h1, h2, ite_eq_right (by omega)]

theorem value_low {n m : ℕ} (hm : m < n) : value n m = m := by
  unfold value spacing
  rw [Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm]
  simp

theorem point_inj {f : Format} {i j : ℕ} (h : point f i = point f j) : i = j :=
  le_antisymm (point_le_iff.mp h.le) (point_le_iff.mp h.ge)

/-- A normal binary64 number. -/
theorem point_normal {E m : ℕ} (hE : 1 ≤ E) (hm : m < 2^52) :
    point .binary64 (E*2^52 + m) = ((2^52 + m : ℕ) : ℝ) * 2^((E:ℤ) - 1075) := by
  have h := value_normal (n := Format.binary64.n) Format.binary64.nt hE hm
  unfold point
  rw [show E*2^52 + m = E*Format.binary64.n + m from rfl, h, show Format.binary64.n = 2^52 from rfl,
    show Format.binary64.q = 1074 from rfl]
  generalize 2^52 + m = M
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
  congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
  congr 1
  omega

/-- An argument of the C code: a positive number of 24 bits, and its encoding. -/
structure Float24 (w : W64) (N E : ℕ) : Prop where
  code : w.toNat = E*2^52 + (N - 2^23)*2^29
  bits : Bits24 w N ((E:ℤ) - 1046)

/-- A positive finite code of binary32 as a number of 24 bits, also below the normal range. -/
theorem value_bits {n i : ℕ} (hn : n = 2^23) (i0 : 0 < i) (i1 : i < 255*2^23) :
    ∃ (N : ℕ) (e : ℤ), 2^23 ≤ N ∧ N < 2^24 ∧ -172 ≤ e ∧ e ≤ 104 ∧
      (value n i : ℝ)/2^149 = N * 2^e := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  by_cases h : i < 2^23
  · have p := Nat.pow_log_le_self 2 i0.ne'
    have q := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) i
    have l : Nat.log 2 i < 23 := Nat.log_lt_of_lt_pow i0.ne' h
    generalize Nat.log 2 i = t at p q l
    obtain ⟨s, hs⟩ : ∃ s, s + t = 23 := ⟨23 - t, by omega⟩
    have P : (0:ℕ) < 2^s := by positivity
    refine ⟨i*2^s, -149 - s, ?_, ?_, by omega, by omega, ?_⟩
    · calc 2^23 = 2^t*2^s := by rw [← pow_add, ← hs, Nat.add_comm]
        _ ≤ i*2^s := Nat.mul_le_mul_right _ p
    · calc i*2^s < 2^(t+1)*2^s := Nat.mul_lt_mul_of_pos_right q P
        _ = 2^24 := by rw [← pow_add]; congr 1; omega
    · rw [value_low (by omega), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
        ← zpow_natCast (2:ℝ) s, ← zpow_add₀ two, show (s:ℤ) + (-149 - s) = -149 by ring, zpow_neg,
        div_eq_mul_inv]
      rfl
  · obtain ⟨E, m, hm, rfl⟩ : ∃ E m, m < 2^23 ∧ i = E*2^23 + m :=
      ⟨i/2^23, i%2^23, Nat.mod_lt _ (by norm_num), by omega⟩
    have E1 : 1 ≤ E := by omega
    refine ⟨2^23 + m, (E:ℤ) - 150, by omega, by omega, by omega, by omega, ?_⟩
    have v := value_normal (n := n) (by omega) E1 (by omega : m < n)
    rw [hn] at v ⊢
    rw [v]
    generalize 2^23 + m = M
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two]
    congr 1
    omega

theorem real_code {b : W} (h : b.toNat < 0x7f800000) :
    real b = (value Format.binary32.n b.toNat : ℝ)/2^149 := by
  have := real_word (i := b.toNat) (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem f2d_bits {b : W} (h0 : 0 < b.toNat) (h1 : b.toNat < 0x7f800000) :
    real64 (f2d b) = real b ∧ ∃ N E : ℕ, Float24 (f2d b) N E := by
  have fb : EFT.Lane.finite b := by
    unfold EFT.Lane.finite
    exact lt_of_le_of_lt (Nat.mod_le _ _) h1
  obtain ⟨fw, ew⟩ := f2d_exact fb
  refine ⟨ew, ?_⟩
  obtain ⟨N, e, lo, hi, e0, e1, v⟩ := value_bits (n := Format.binary32.n) rfl h0 (by omega)
  rw [← real_code h1, ← ew] at v
  generalize f2d b = w at fw v
  obtain ⟨E, hE⟩ : ∃ E : ℕ, e = (E:ℤ) - 1046 := ⟨(e + 1046).toNat, by omega⟩
  subst hE
  have N0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have pos : 0 < real64 w := by rw [v]; positivity
  have s : w.toNat < 2^63 := by
    by_contra c
    linarith [(real64_code w).2.2 (not_lt.mp c)]
  refine ⟨N, E, ?_, fw, by rw [v]; push_cast; rfl, by exact_mod_cast lo, by exact_mod_cast hi,
    e0, e1⟩
  apply point_inj (f := .binary64)
  rw [← real64_pos s, v, point_normal (by omega) (by omega),
    show 2^52 + (N - 2^23)*2^29 = N*2^29 by omega, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_assoc, ← zpow_natCast (2:ℝ) 29, ← zpow_add₀ (by norm_num)]
  congr 2
  push_cast
  ring

/-! Midpoints and quotients. -/

/-- A midpoint has 25 bits. -/
theorem cut_bits {n i : ℕ} (hn : n = 2^23) : ∃ m s : ℕ, 0 < m ∧ m < 2^25 ∧
    value n i + value n (i+1) = m*2^s ∧ s = i/n - 1 := by
  have n0 : 0 < n := by omega
  refine ⟨2*((if i/n = 0 then 0 else n) + i%n) + 1, i/n - 1, by omega, ?_, ?_, rfl⟩
  · have := Nat.mod_lt i n0
    split <;> omega
  · rw [step n0, value, spacing]; ring

theorem above_integer {X Y : ℤ} (h1 : X ≤ 2^49) (h : X < Y) :
    (X:ℝ)*(1 + 1/2^49) ≤ Y := by
  have a : (X:ℝ) + 1 ≤ Y := by exact_mod_cast h
  have b : (X:ℝ) ≤ 2^49 := by exact_mod_cast h1
  have c : (X:ℝ)/2^49 ≤ 1 := by rw [div_le_one (by positivity)]; exact b
  linarith

/-- **A quotient above a midpoint is well above it.** -/
theorem apart {N M k : ℤ} {e f s : ℤ} (hM : 0 < M) (hN : N < 2^24) (hM1 : M < 2^24)
    (hk : 0 ≤ k) (hk1 : k < 2^25) (h : (k:ℝ)*2^s < N*2^e/(M*2^f)) :
    (k:ℝ)*2^s*(1 + 1/2^49) ≤ N*2^e/(M*2^f) := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have p : (0:ℝ) < M*2^f := by positivity
  rw [lt_div_iff₀ p] at h
  rw [le_div_iff₀ p]
  have kM : k*M ≤ 2^25*2^24 := mul_le_mul hk1.le hM1.le hM.le (by norm_num)
  have kM0 : 0 ≤ k*M := mul_nonneg hk hM.le
  have eq (x : ℝ) : (k:ℝ)*2^s*x*(M*2^f) = ((k*M : ℤ) : ℝ)*2^(s+f)*x := by
    rw [zpow_add₀ two]; push_cast; ring
  have h : ((k*M : ℤ) : ℝ)*2^(s+f) < N*2^e := by
    have := eq 1
    rw [mul_one, mul_one] at this
    rwa [← this]
  rw [eq]
  clear eq
  generalize s + f = g at h ⊢
  rcases le_total g e with le | le
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ e - g by omega)
    rw [show e = j + g by omega, zpow_add₀ two, zpow_natCast, ← mul_assoc] at h ⊢
    have q : (0:ℝ) < 2^g := by positivity
    have h := lt_of_mul_lt_mul_right h q.le
    have h : k*M < N*2^j := by exact_mod_cast h
    have := above_integer (by omega) h
    push_cast at this ⊢
    calc _ = (k:ℝ)*M*(1 + 1/2^49)*2^g := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this q.le
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ g - e by omega)
    rw [show g = j + e by omega, zpow_add₀ two, zpow_natCast, ← mul_assoc] at h ⊢
    have q : (0:ℝ) < 2^e := by positivity
    have h := lt_of_mul_lt_mul_right h q.le
    have h : k*M*2^j < N := by exact_mod_cast h
    have := above_integer (by omega) h
    push_cast at this ⊢
    calc _ = (k:ℝ)*M*2^j*(1 + 1/2^49)*2^e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this q.le

/-- The word before a positive one: smaller, but not by more than `2^-52` of its value. -/
theorem before {Q : W64} (s : Q.toNat < 2^63) (fQ : finite Q) (big : 1/2^1000 ≤ real64 Q) :
    finite (Q - 1#64) ∧ (Q - 1#64).toNat < 2^63 ∧ real64 (Q - 1#64) < real64 Q ∧
      real64 Q ≤ real64 (Q - 1#64)*(1 + 1/2^52) := by
  have eQ := real64_pos s
  have Q0 : 0 < Q.toNat := by
    rcases Nat.eq_zero_or_pos Q.toNat with h | h
    · have p : (0:ℝ) < 1/2^1000 := by positivity
      rw [eQ, h, point_zero] at big
      linarith
    · exact h
  have e : (Q - 1#64).toNat = Q.toNat - 1 := by
    have := Q.isLt
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; omega
  have s' : (Q - 1#64).toNat < 2^63 := by omega
  have eP := real64_pos s'
  rw [e] at eP
  have fP : finite (Q - 1#64) := by
    rw [finite_code] at fQ ⊢
    rw [e]
    omega
  refine ⟨fP, s', ?_, ?_⟩
  · rw [eP, eQ]; exact point_lt (by omega)
  · have g := point_succ (f := .binary64) (Q.toNat - 1)
    rw [Nat.sub_add_cancel Q0, ← eQ, ← eP] at g
    rcases gap_le (f := .binary64) (Q.toNat - 1) with h | ⟨-, h⟩
    · rw [← eP, show Format.binary64.n = 2^52 from rfl, Nat.cast_pow, Nat.cast_ofNat] at h
      rw [g]
      linarith
    · rw [Nat.sub_add_cancel Q0, ← eQ, show Format.binary64.n = 2^52 from rfl, Nat.cast_pow,
        Nat.cast_ofNat, show Format.binary64.q = 52 + 1022 from rfl, pow_add,
        ← div_div, div_self (by positivity)] at h
      have : (1:ℝ)/2^1022 < 1/2^1000 := one_div_lt_one_div_of_lt (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by norm_num))
      linarith

/-- The conversion of a word without a sign. -/
theorem d2f_near {a : W64} (ha : finite a) (s : a.toNat < 2^63) :
    Nearest .binary32 (real64 a) (d2f a).toNat := by
  obtain ⟨n, t⟩ := d2f_code ha
  have h := mt t.mp (not_le.mpr s)
  rwa [Nat.mod_eq_of_lt (not_le.mp h), abs_of_nonneg ((real64_code a).2.1 s)] at n

/-- Two numbers on the same side of every midpoint have one rounding. -/
theorem nearest_congr {f : Format} {v w : ℝ} {m : ℕ} (h : Nearest f w m)
    (same : ∀ i < f.inf, (cut f i < v ∧ cut f i < w) ∨ (v < cut f i ∧ w < cut f i)) :
    Nearest f v m := by
  refine ⟨h.1, fun i hi => (h.2 i hi).trans ?_⟩
  rcases same i hi with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl a, fun _ => .inl b⟩
  · exact ⟨fun c => by rcases c with c | c <;> linarith [c],
      fun c => by rcases c with c | c <;> linarith [c]⟩

theorem quotient_ge {b a : W64} {N M : ℤ} {e f : ℤ} (hb : Bits24 b N e) (ha : Bits24 a M f) :
    1/2^300 ≤ real64 b/real64 a := by
  have N1 : (2:ℝ)^23 ≤ N := by exact_mod_cast hb.lo
  have M1 : (M:ℝ) ≤ 2^24 := by exact_mod_cast ha.hi.le
  have M0 : (0:ℝ) < M := by exact_mod_cast (show (0:ℤ) < M by have := ha.lo; omega)
  have l1 : (2:ℝ)^(-172:ℤ) ≤ 2^e := zpow_le_zpow_right₀ (by norm_num) hb.low
  have l2 : (2:ℝ)^f ≤ 2^(104:ℤ) := zpow_le_zpow_right₀ (by norm_num) ha.high
  rw [hb.val, ha.val, le_div_iff₀ (by positivity)]
  calc 1/2^300*((M:ℝ)*2^f) ≤ 1/2^300*(2^24*2^(104:ℤ)) := by gcongr
    _ ≤ 2^23*2^(-172:ℤ) := by norm_num
    _ ≤ _ := by gcongr

/-- **The rounding of a tiny angle.** -/
theorem tiny_spec {b a : W64} {N M : ℤ} {e f : ℤ} (hb : Bits24 b N e) (ha : Bits24 a M f)
    (small : arctan (real64 b/real64 a) ≤ 1.001/2^25) :
    Nearest .binary32 (arctan (real64 b/real64 a)) (d2f (ddiv b a - 1#64)).toNat := by
  have two : (2:ℝ) ≠ 0 := by norm_num
  have b0 := hb.pos
  have a0 := ha.pos
  obtain ⟨q, hq⟩ : ∃ q, q = real64 b/real64 a := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  rw [← hq] at small ⊢
  have form : q = N*2^e/(M*2^f) := by rw [hq, hb.val, ha.val]
  have M0 : (0:ℝ) < M := by exact_mod_cast (show (0:ℤ) < M by have := ha.lo; omega)
  -- The quotient is about as small as the angle.
  have q8 : q ≤ 1/8 := by
    by_contra c
    have h1 := arctan_strictMono (not_le.mp c)
    have h2 := arctan_ge (x := 1/8) (by norm_num) le_rfl
    norm_num at small
    linarith
  have q25 : q ≤ 1.01/2^25 := by
    have := arctan_ge q0.le q8
    norm_num at small ⊢
    linarith
  have low : (1 - 0.35/2^50)*q ≤ arctan q := by
    have s := abs_le.mp (series_pos q0.le (by linarith) 1)
    simp only [ser, Finset.sum_range_succ, Finset.sum_range_zero] at s
    have c : q^3 ≤ q*(1.0201/2^50) := by
      rw [show q^3 = q*q^2 by ring]
      have : q^2 ≤ (1.01/2^25)^2 := by gcongr
      refine mul_le_mul_of_nonneg_left (this.trans ?_) q0.le
      norm_num
    norm_num at s c ⊢
    linarith [s.1]
  have high : arctan q < q := by
    have := lt_tan (arctan_pos.mpr q0) (arctan_lt_pi_div_two q)
    rwa [tan_arctan] at this
  -- The rounded quotient.
  have qmin : 1/2^300 ≤ q := by rw [hq]; exact quotient_ge hb ha
  have R := ddiv_rounded hb.fin ha.fin a0.ne'
  rw [← hq] at R
  obtain ⟨fQ, eQ⟩ := ddiv_spec hb.fin ha.fin a0.ne' (by
    rw [← hq, abs_of_pos q0]; exact (q8.trans (by norm_num)).trans (one_le_pow₀ (by norm_num)))
  rw [← hq, abs_of_pos q0] at eQ
  generalize ddiv b a = Q at R fQ eQ ⊢
  have T : tiny ≤ q/2^60 := by
    refine (tiny_le (k := 360) (by norm_num)).trans ?_
    rw [show (360:ℕ) = 300 + 60 from rfl, pow_add, ← div_div]
    gcongr
  have eQ := abs_le.mp eQ
  have big : 1/2^1000 ≤ real64 Q := by
    have : (1:ℝ)/2^1000 ≤ 1/2^301 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h : (1:ℝ)/2^301 = 1/2^300/2 := by rw [pow_succ, div_div]
    linarith [eQ.1]
  obtain ⟨fP, sP, P1, P2⟩ := before (R.pos q0) fQ big
  refine nearest_congr (d2f_near fP sP) fun i hi => ?_
  -- One midpoint.
  obtain ⟨m, s, m0, m1, hv, hs⟩ := cut_bits (n := Format.binary32.n) (i := i) rfl
  have s253 : s ≤ 253 := by
    have h : i < 0x7f800000 := hi
    rw [show Format.binary32.n = 2^23 from rfl] at hs
    omega
  have ec : cut .binary32 i = ((m:ℤ):ℝ)*2^((s:ℤ) - 150) := by
    unfold cut
    rw [hv, show Format.binary32.q + 1 = 150 from rfl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_assoc, zpow_sub₀ two, zpow_natCast, Int.cast_natCast]
    rfl
  rcases lt_or_ge (cut .binary32 i) q with lt | ge
  · left
    have g : cut .binary32 i*(1 + 1/2^49) ≤ q := by
      rw [ec, form] at lt ⊢
      exact apart (by have := ha.lo; omega) hb.hi ha.hi (by omega) (by exact_mod_cast m1) lt
    have c0 := cut_pos (f := .binary32) i
    constructor
    · refine lt_of_lt_of_le ?_ low
      norm_num at g ⊢
      linarith
    · norm_num at P2 g eQ T
      linarith [eQ.1]
  · right
    refine ⟨high.trans_le ge, P1.trans_le ?_⟩
    obtain ⟨c, fc, hc⟩ := exists_word (m := m) (e := (s:ℤ) - 150)
      (by rw [abs_of_nonneg (by omega)]; have : (m:ℤ) < 2^25 := by exact_mod_cast m1
          omega) (by omega) (by
        rw [← ec, abs_of_pos (cut_pos i)]
        refine (cut_lt_point hi).le.trans ?_
        rw [show point .binary32 Format.binary32.inf = 2^128 from point32_inf]
        exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    rw [ec, ← hc]
    exact R.le_word fc (by rw [hc, ← ec]; exact ge)

end AsIfReal.Math64.Atan2
