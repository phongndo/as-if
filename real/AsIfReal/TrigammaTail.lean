import AsIfReal.TrigammaTailParts

/-! `trigammaf` from `2^33` on: the rounded reciprocal, moved up when the next cut is within `1/(2x)`. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Trigamma Real
open AsIfReal.Softsign AsIfReal.Stirling

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

/-- The word `x` has the exponent field `f` and the significand `m`, and `t` is its value. -/
structure Big (x : W) (m f : ℕ) (t : ℝ) : Prop where
  m0 : 2^23 ≤ m
  m1 : m < 2^24
  f0 : 160 ≤ f
  f1 : f < 255
  word : x.toNat = f*2^23 + (m-2^23)
  code : value F.n x.toNat = m*2^(f-1)
  eq : t = m*2^(f-150)

theorem big_of {x : W} (lo : 0x50000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Big x (2^23 + x.toNat%2^23) (x.toNat/2^23) (real x) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = x.toNat/2^23 := ⟨_, rfl⟩
  rw [← hm, ← hf]
  have m0 : 2^23 ≤ m := by omega
  have m1 : m < 2^24 := by omega
  have word : x.toNat = f*2^23 + (m-2^23) := by omega
  have code : value F.n x.toNat = m*2^(f-1) := by rw [word]; exact (word_cut (by omega) m0 m1).1
  refine ⟨m0, m1, by omega, by omega, word, code, ?_⟩
  unfold real
  rw [val_signed, ite_eq_right (by omega), show x.toNat % 2^31 = x.toNat by omega, code, div_eq_iff (by positivity)]
  push_cast
  rw [mul_assoc, ← pow_add]; congr 2; omega

variable {x q : W} {m f : ℕ} {t T : ℝ}

theorem Big.low (h : Big x m f t) {k : ℕ} (hk : k ≤ f - 127) : 2^k ≤ t := by
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast h.m0
  have := h.f0
  rw [h.eq]
  calc (2:ℝ)^k ≤ 2^(23+(f-150)) := pow_le_pow_right₀ one_le_two (by omega)
    _ = 2^23*2^(f-150) := pow_add ..
    _ ≤ _ := by gcongr

theorem Big.up (h : Big x m f t) : (m:ℝ)*2^(f-150) < 2^150 := by
  have M1 : (m:ℝ) < 2^24 := by exact_mod_cast h.m1
  have := h.f1
  calc (m:ℝ)*2^(f-150) < 2^24*2^(f-150) := by gcongr
    _ = 2^(24+(f-150)) := (pow_add ..).symm
    _ ≤ 2^150 := pow_le_pow_right₀ one_le_two (by omega)

theorem Big.large (h : Big x m f t) : 2^33 ≤ t := h.low (by have := h.f0; omega)
theorem Big.pos (h : Big x m f t) : 0 < t := lt_of_lt_of_le (by positivity) h.large

/-- The rounded reciprocal. -/
theorem Big.recip (h : Big x m f t) : Nearest (1/t) (fdiv 0x3f800000#32 x) := by
  obtain ⟨m0, m1, f0, f1, word, code, rx⟩ := h
  have lo : 0x50000000 ≤ x.toNat := by omega
  have hi : x.toNat < 0x7f800000 := by omega
  have div : (fdiv 0x3f800000#32 x).toNat = round F (value F.n x.toNat) (2^149*2^149) := by
    have c := (round_correct F (d := value F.n x.toNat) (by rw [code]; positivity) (2^149*2^149)).1
    rw [Alg.fdiv_form (by rw [F_sign, F_inf]; decide) (by rw [F_sign, F_inf]; omega) (by rw [F_sign]; omega), F_sign,
      show x.toNat % 2^31 = x.toNat by omega, show (0x3f800000#32 : W).toNat % 2^31 = 0x3f800000 from rfl,
      show value F.n 0x3f800000 = 2^149 by decide +kernel, show F.q = 149 from rfl, decide_eq_false (by decide),
      decide_eq_false (by omega)]
    simp only [Bool.xor_self, Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    rw [F_inf] at c; omega
  have n := nearest_round (by rw [code]; positivity) (2^149*2^149) div
  convert n using 1
  rw [rx, code]
  push_cast
  have : (2:ℝ)^(f-1) = 2^(f-150)*2^149 := by rw [← pow_add]; congr 1; omega
  have M0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [this]; field_simp; norm_num

theorem Big.fin (h : Big x m f t) (rx : t = real x) : (fdiv 0x3f800000#32 x).toNat < 0x7f800000 := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; have := h.word; have := h.m0; have := h.m1; have := h.f1; omega
  have l := h.large
  have p := h.pos
  have d := (div_real Hypot1.real_one.1 fx (by rw [← rx]; exact p.ne') (by
    rw [Hypot1.real_one.2, abs_one, ← rx, abs_of_pos p]
    norm_num at *; linarith)).1
  unfold finite at d
  rw [F_sign, F_inf] at d
  have := h.recip.1
  omega

/-! ### The cuts next to the reciprocal -/

theorem side (t0 : 0 < t) (i : ℕ) : cut i < T/t ↔ cut i*t < T := by rw [lt_div_iff₀ t0]

theorem below_one (t0 : 0 < t) (nq : Nearest (1/t) q) (fin : q.toNat < 0x7f800000) (ne : ∀ i, cut i*t ≠ 1) {i : ℕ}
    (h : i < q.toNat) : cut i*t < 1 := by
  rcases (nq.2 i (by omega)).mp h with c | c
  · exact (side t0 i).mp c
  · exact absurd (by rw [c.1]; field_simp) (ne i)

theorem above_one (t0 : 0 < t) (nq : Nearest (1/t) q) (fin : q.toNat < 0x7f800000) (ne : ∀ i, cut i*t ≠ 1) :
    1 < cut q.toNat*t := by
  have := mt (nq.2 q.toNat fin).mpr (lt_irrefl _)
  push Not at this
  exact lt_of_le_of_ne (by by_contra c; exact absurd ((side t0 _).mpr (not_le.mp c)) (not_lt.mpr this.1)) (ne _).symm

theorem two_split : (2:ℝ)^150 = 2*2^149 := by norm_num

theorem cut_word (i : ℕ) : cut i < (value F.n (i+1) : ℝ)/2^149 := by
  have : value F.n i < value F.n (i+1) := value_strict (by omega)
  have : (value F.n i : ℝ) < value F.n (i+1) := by exact_mod_cast this
  unfold cut mid
  rw [div_lt_div_iff₀ (by positivity) (by positivity), two_split]
  push_cast
  have : (0:ℝ) < 2^149 := by positivity
  nlinarith

theorem word_next (i : ℕ) : (value F.n i : ℝ)/2^149*(1 + 1/2^25) ≤ cut i := by
  have := value_next i
  unfold cut mid
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), two_split]
  push_cast
  have : (0:ℝ) < 2^149 := by positivity
  nlinarith

/-- The cuts after the next one are far away. -/
theorem later (t0 : 0 < t) (above : 1 < cut q.toNat*t) (T2 : T < 1 + 1/2^32) {i : ℕ} (h : q.toNat < i) :
    T < cut i*t := by
  refine T2.trans ?_
  have c3 : cut (q.toNat+1) ≤ cut i := by
    unfold cut
    have : (mid (q.toNat+1) : ℝ) ≤ mid i := by exact_mod_cast mid_mono h
    gcongr
  have c4 : 1 < (value F.n (q.toNat+1) : ℝ)/2^149*t := above.trans (by gcongr; exact cut_word _)
  calc (1:ℝ) + 1/2^32 < 1*(1 + 1/2^25) := by norm_num
    _ ≤ (value F.n (q.toNat+1) : ℝ)/2^149*t*(1 + 1/2^25) := by gcongr
    _ = (value F.n (q.toNat+1) : ℝ)/2^149*(1 + 1/2^25)*t := by ring
    _ ≤ cut i*t := by gcongr; exact (word_next _).trans c3

/-- The test decides the cut above the reciprocal. -/
theorem nearest_of_test {w : W} (t0 : 0 < t) (nq : Nearest (1/t) q) (fin : q.toNat < 0x7f800000)
    (ne : ∀ i, cut i*t ≠ 1) (T1 : 1 < T) (T2 : T < 1 + 1/2^32)
    (test : (w.toNat = q.toNat + 1 ∧ cut q.toNat*t < T) ∨ (w.toNat = q.toNat ∧ T < cut q.toNat*t)) :
    Nearest (T/t) w := by
  have above := above_one t0 nq fin ne
  refine ⟨by rcases test with c | c <;> omega, fun i _ => ?_⟩
  have yes (h : cut i*t < T) (l : i < w.toNat) : i < w.toNat ↔ cut i < T/t ∨ (cut i = T/t ∧ i % 2 = 1) :=
    ⟨fun _ => .inl ((side t0 i).mpr h), fun _ => l⟩
  have no (h : T < cut i*t) (l : ¬ i < w.toNat) :
      i < w.toNat ↔ cut i < T/t ∨ (cut i = T/t ∧ i % 2 = 1) := by
    refine ⟨fun c => absurd c l, ?_⟩
    rintro (c | c)
    · exact absurd ((side t0 i).mp c) (not_lt.mpr h.le)
    · rw [c.1, div_mul_cancel₀ _ t0.ne'] at h; exact absurd h (lt_irrefl _)
  rcases lt_trichotomy i q.toNat with c | c | c
  · exact yes ((below_one t0 nq fin ne c).trans T1) (by rcases test with d | d <;> omega)
  · rcases test with d | d
    · exact yes (by rw [c]; exact d.2) (by omega)
    · exact no (by rw [c]; exact d.2) (by omega)
  · exact no (later t0 above T2 c) (by rcases test with d | d <;> omega)

/-! ### The distance of the cut -/

theorem scale (f0 : 160 ≤ f) (f1 : f < 175) : (2:ℝ)^(252-f)/2^150*2^(f-150) = 1/2^48 := by
  rw [div_mul_eq_mul_div, ← pow_add, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1; omega

/-- The cut next to the significand `r` in the scale `2^48`. -/
theorem cut_scaled (h : Big x m f t) (far : f < 175) {r : ℕ} (r0 : 2^23 ≤ r) (r1 : r < 2^24) :
    cut ((253-f)*2^23 + (r-2^23))*t = ((2*r+1)*m : ℕ)/2^48 := by
  rw [(word_cut (by omega) r0 r1).2, h.eq, show 253-f-1 = 252-f by omega,
    show (2*(r:ℝ)+1)*2^(252-f)/2^150*(m*2^(f-150)) = (2*r+1)*m*(2^(252-f)/2^150*2^(f-150)) by ring, scale h.f0 far]
  push_cast; ring

/-- From `2^48` on the distance of the cut is larger than the correction. -/
theorem far_cut (h : Big x m f t) (far : 175 ≤ f) (above : 1 < cut q.toNat*t) (T1 : T ≤ 1 + 1/(2*t) + 1/(6*t^2)) :
    T < cut q.toNat*t := by
  have c := cut_above (k := f-150) h.m1.le q.toNat (by rw [← h.eq]; exact above)
  rw [← h.eq] at c
  have t0 := h.pos
  refine lt_of_lt_of_le (lt_of_le_of_lt T1 ?_) c
  have big := h.low (k := 48) (by omega)
  have a : 1/(2*t) ≤ 1/2^49 := by gcongr; norm_num at *; linarith
  have b : 1/(6*t^2) ≤ 1/2^90 := by
    gcongr
    have : (2:ℝ)^48*2^48 ≤ t*t := by gcongr
    norm_num at *; linarith
  norm_num at *; linarith

/-- The reciprocal of a power of two is a word. -/
theorem recip_two (h : Big x m f t) (far : f < 175) (nq : Nearest (1/t) q) (p2 : m = 2^23) :
    q.toNat = (254-f)*2^23 := by
  obtain ⟨-, -, f0, -, -, -, rx⟩ := h
  obtain ⟨v, -⟩ := word_cut (f := 254-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)
  rw [Nat.sub_self, Nat.add_zero] at v
  have n : ((254-f)*2^23) % 2^32 = (254-f)*2^23 := Nat.mod_eq_of_lt (by omega)
  have same : q = BitVec.ofNat 32 ((254-f)*2^23) := by
    refine nq.unique (nearest_exact (by rw [BitVec.toNat_ofNat, n]; omega) ?_)
    rw [BitVec.toNat_ofNat, n, v, rx, p2, show 254-f-1 = 253-f by omega]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_mul_mul_comm, ← pow_add,
      show 253-f+(f-150) = 103 by omega]
    norm_num
  rw [same, BitVec.toNat_ofNat, n]

theorem two_cut (h : Big x m f t) (far : f < 175) (nq : Nearest (1/t) q) (p2 : m = 2^23) (T2 : T < 1 + 1/2^32) :
    T < cut q.toNat*t := by
  refine T2.trans ?_
  have f0 := h.f0
  obtain ⟨-, c⟩ := word_cut (f := 254-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)
  rw [Nat.sub_self, Nat.add_zero] at c
  rw [recip_two h far nq p2, c, h.eq, p2, show 254-f-1 = 252-f+1 by omega, pow_succ (2:ℝ) (252-f)]
  push_cast
  rw [show ((2:ℝ)*8388608+1)*(2^(252-f)*2)/2^150*(8388608*2^(f-150)) =
    (2*8388608+1)*2*8388608*(2^(252-f)/2^150*2^(f-150)) by ring, scale f0 far]
  norm_num

/-- The exponent field of the reciprocal, from below. -/
theorem field_low (h : Big x m f t) (far : f < 175) (nq : Nearest (1/t) q) : (253-f)*2^23 ≤ q.toNat := by
  have t0 := h.pos
  obtain ⟨-, m1, f0, -, -, -, rx⟩ := h
  have : (253-f)*2^23 - 1 < q.toNat := by
    refine (nq.2 _ (by omega)).mpr (.inl ((side t0 _).mpr ?_))
    have v := (word_cut (f := 253-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)).1
    rw [Nat.sub_self, Nat.add_zero, show 253-f-1 = 252-f by omega] at v
    have c := cut_word ((253-f)*2^23 - 1)
    rw [show (253-f)*2^23 - 1 + 1 = (253-f)*2^23 by omega, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat] at c
    have M1 : (m:ℝ) < 2^24 := by exact_mod_cast m1
    calc cut ((253-f)*2^23 - 1)*t < 2^23*2^(252-f)/2^149*t := mul_lt_mul_of_pos_right c t0
      _ = 2^24*m*(2^(252-f)/2^150*2^(f-150)) := by rw [rx]; ring
      _ = 2^24*m/2^48 := by rw [scale f0 far]; ring
      _ ≤ 2^24*2^24/2^48 := by gcongr
      _ = 1 := by norm_num
  omega

/-- The exponent field of the reciprocal, from above. -/
theorem field_high (h : Big x m f t) (far : f < 175) (m2 : 2^23 + 1 ≤ m)
    (below : ∀ i, i < q.toNat → cut i*t < 1) : q.toNat < (254-f)*2^23 := by
  by_contra n
  have b := below ((253-f)*2^23 + (2^24-1-2^23)) (by omega)
  rw [cut_scaled h far (by norm_num) (by norm_num), div_lt_one (by positivity)] at b
  have b : (2*(2^24-1)+1)*m < 2^48 := by exact_mod_cast b
  omega

/-- The cut above the reciprocal is `(2^48+g)/2^48/t` with a small `g`. -/
theorem gap_of (h : Big x m f t) (far : f < 175) (m2 : 2^23 + 1 ≤ m) (nq : Nearest (1/t) q)
    (below : ∀ i, i < q.toNat → cut i*t < 1) (above : 1 < cut q.toNat*t) :
    ∃ r g, 2^23 ≤ r ∧ r < 2^24 ∧ r = 2^23 + q.toNat%2^23 ∧ 1 ≤ g ∧ g < 2*m ∧ (2*r+1)*m = 2^48 + g ∧
      cut q.toNat*t = ((2^48 + g : ℕ) : ℝ)/2^48 := by
  have lower := field_low h far nq
  have upper := field_high h far m2 below
  obtain ⟨r, hr⟩ : ∃ r, r = 2^23 + q.toNat % 2^23 := ⟨_, rfl⟩
  have r0 : 2^23 ≤ r := by omega
  have r1 : r < 2^24 := by omega
  have qw : q.toNat = (253-f)*2^23 + (r-2^23) := by omega
  have cq : cut q.toNat*t = ((2*r+1)*m : ℕ)/2^48 := by rw [qw]; exact cut_scaled h far r0 r1
  have big : 2^48 < (2*r+1)*m := by
    rw [cq, one_lt_div (by positivity)] at above
    exact_mod_cast above
  have small : (2*(r-1)+1)*m < 2^48 := by
    by_cases e : r = 2^23
    · rw [e]
      calc (2*(2^23-1)+1)*m ≤ (2^24-1)*2^24 := Nat.mul_le_mul (by norm_num) h.m1.le
        _ < 2^48 := by norm_num
    · have b := below (q.toNat - 1) (by omega)
      rw [show q.toNat - 1 = (253-f)*2^23 + ((r-1)-2^23) by omega, cut_scaled h far (by omega) (by omega),
        div_lt_one (by positivity)] at b
      exact_mod_cast b
  have e : (2*r+1)*m = (2*(r-1)+1)*m + 2*m := by rw [← Nat.add_mul]; congr 1; omega
  generalize (2*(r-1)+1)*m = B at *
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt big
  refine ⟨r, g+1, r0, r1, hr, by omega, by omega, by omega, ?_⟩
  rw [cq, hg, Nat.add_assoc]

/-! ### The integer test -/

/-- The products just above the bound belong to no input. -/
theorem key_33 {g r : ℕ} (m0 : 2^23 ≤ m) (m1 : m < 2^24) (hg : (2*r+1)*m = 2^48 + g) (d : 2^37 < g*m) :
    2^28 < 6*m*(g*m - 2^37) := by
  have dv : m ∣ 2^48 + g := ⟨2*r+1, by rw [← hg, Nat.mul_comm]⟩
  by_contra n
  have s : g*m - 2^37 ≤ 5 := by
    by_contra c
    have : 6*m*6 ≤ 6*m*(g*m - 2^37) := Nat.mul_le_mul_left _ (by omega)
    omega
  have lo : 2^13 ≤ g := by
    by_contra c
    have : g*m ≤ (2^13-1)*2^24 := Nat.mul_le_mul (by omega) m1.le
    omega
  have hi : g < 2^13 + 256*33 := by
    by_contra c
    have : (2^13 + 256*33)*2^23 ≤ g*m := Nat.mul_le_mul (by omega) m0
    omega
  have sp := List.all_eq_true.mp sparse_33 (g*m - 2^37 - 1) (List.mem_range.mpr (by omega))
  exact sparse_sound sp (by omega) (by omega) lo hi (by norm_num) dv

theorem key_34 {g r : ℕ} (m0 : 2^23 ≤ m) (m1 : m < 2^24) (hg : (2*r+1)*m = 2^48 + g) (d : 2^36 < g*m) :
    2^26 < 6*m*(g*m - 2^36) := by
  have dv : m ∣ 2^48 + g := ⟨2*r+1, by rw [← hg, Nat.mul_comm]⟩
  by_contra n
  have s : g*m - 2^36 ≤ 1 := by
    by_contra c
    have : 6*m*2 ≤ 6*m*(g*m - 2^36) := Nat.mul_le_mul_left _ (by omega)
    omega
  have lo : 2^12 ≤ g := by
    by_contra c
    have : g*m ≤ (2^12-1)*2^24 := Nat.mul_le_mul (by omega) m1.le
    omega
  have hi : g < 2^12 + 256*17 := by
    by_contra c
    have : (2^12 + 256*17)*2^23 ≤ g*m := Nat.mul_le_mul (by omega) m0
    omega
  exact sparse_sound sparse_34 (by omega) (by omega) lo hi (by norm_num) dv

/-- The next term of the series is less than one unit. -/
theorem key {g r j : ℕ} (m0 : 2^23 ≤ m) (m1 : m < 2^24) (hj : 10 ≤ j) (hg : (2*r+1)*m = 2^48 + g)
    (d : 2^(47-j) < g*m) : 2^(48-2*j) < 6*m*(g*m - 2^(47-j)) := by
  by_cases e : j = 10
  · subst e; exact key_33 m0 m1 hg d
  by_cases e : j = 11
  · subst e; exact key_34 m0 m1 hg d
  have a : 2^(48-2*j) ≤ 2^24 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 6*m*1 ≤ 6*m*(g*m - 2^(47-j)) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The two terms after the first on the scale `2^48*m`. -/
theorem half_term {j : ℕ} (hj : j ≤ 47) (m0 : 0 < m) (rx : t = m*2^j) : 1/(2*t) = 2^(47-j)/(2^48*m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast m0
  rw [rx, div_eq_div_iff (by positivity) (by positivity), one_mul,
    show (2:ℝ)^(47-j)*(2*(m*2^j)) = 2^(47-j)*2^1*2^j*m by ring, ← pow_add, ← pow_add]
  congr 2; omega

theorem third_term {j : ℕ} (hj : 2*j ≤ 48) (m0 : 0 < m) (rx : t = m*2^j) :
    1/(6*t^2) = 2^(48-2*j)/(2^48*(6*m^2)) := by
  have mp : (0:ℝ) < m := by exact_mod_cast m0
  rw [rx, div_eq_div_iff (by positivity) (by positivity), one_mul,
    show (2:ℝ)^(48-2*j)*(6*(m*2^j)^2) = 2^(48-2*j)*(2^j)^2*(6*m^2) by ring, ← pow_mul, ← pow_add]
  congr 2; omega

/-- The test fails: the cut is above the sum of three terms. -/
theorem test_no {g j : ℕ} (hj : 2*j ≤ 48) (m0 : 0 < m) (rx : t = m*2^j) (d : 2^(47-j) < g*m)
    (k : 2^(48-2*j) < 6*m*(g*m - 2^(47-j))) : 1 + 1/(2*t) + 1/(6*t^2) < 1 + ((g*m : ℕ) : ℝ)/(2^48*m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast m0
  have k3 : (2:ℝ)^(48-2*j) < 6*m*((g*m : ℕ) - 2^(47-j)) := by
    have : ((2^(48-2*j) : ℕ) : ℝ) < ((6*m*(g*m - 2^(47-j)) : ℕ) : ℝ) := by exact_mod_cast k
    rw [Nat.cast_mul, Nat.cast_sub d.le] at this
    push_cast at this ⊢
    exact this
  rw [half_term (by omega) m0 rx, third_term hj m0 rx, add_assoc]
  gcongr
  generalize ((g*m : ℕ) : ℝ) = G at *
  calc 2^(47-j)/(2^48*(m:ℝ)) + 2^(48-2*j)/(2^48*(6*m^2)) = (6*m*2^(47-j) + 2^(48-2*j))/(2^48*(6*m^2)) := by field_simp
    _ < (6*m*G)/(2^48*(6*m^2)) := by gcongr; linarith
    _ = G/(2^48*m) := by field_simp

/-- **Large inputs.** -/
theorem tail_correct {x : W} (lo : 0x50000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    Nearest (trigamma (real x)) (asif_mc_trigamma_tail x (fdiv 0x3f800000#32 x)) := by
  have h := big_of lo hi
  have fin := h.fin rfl
  have wn := tail_nat lo hi fin
  generalize 2^23 + x.toNat%2^23 = m at *
  generalize x.toNat/2^23 = f at *
  have nq := h.recip
  generalize asif_mc_trigamma_tail x (fdiv 0x3f800000#32 x) = w at *
  generalize fdiv 0x3f800000#32 x = q at *
  generalize real x = t at *
  have t0 := h.pos
  have large := h.large
  obtain ⟨T0, T1⟩ := trigamma_large large
  have ne (i : ℕ) : cut i*t ≠ 1 := by rw [h.eq]; exact cut_ne h.up i
  have T00 : 1 < trigamma t*t := by
    have : 0 < 1/(2*t) := by positivity
    linarith
  have T2 : trigamma t*t < 1 + 1/2^32 := by
    have a : 1/(2*t) ≤ 1/2^33 := by gcongr; linarith
    have b : 1/(6*t^2) ≤ 1/2^40 := by
      gcongr
      nlinarith
    norm_num at *; linarith
  have e : trigamma t = trigamma t*t/t := by rw [mul_div_cancel_right₀ _ t0.ne']
  rw [e]
  have above := above_one t0 nq fin ne
  generalize trigamma t*t = T at *
  refine nearest_of_test t0 nq fin ne T00 T2 ?_
  by_cases far : 175 ≤ f
  · exact .inr ⟨by rw [wn, ite_eq_right (by omega)]; rfl, far_cut h far above T1⟩
  have far := not_le.mp far
  have f0 := h.f0
  by_cases p2 : m = 2^23
  · refine .inr ⟨?_, two_cut h far nq p2 T2⟩
    rw [wn, ite_eq_right]
    · rfl
    rintro ⟨-, h⟩
    rw [p2] at h
    unfold recipSig at h
    rw [ite_eq_left rfl, show 2^23*(2*2^24+1) % 2^32*2^23 = 2^46 by norm_num] at h
    exact absurd (Nat.pow_le_pow_iff_right (by norm_num) |>.mp h) (by omega)
  have m0 := h.m0
  have m1 := h.m1
  obtain ⟨r, g, r0, r1, hr, g0, g1, hg, cq⟩ := gap_of h far (by omega) nq (fun i => below_one t0 nq fin ne) above
  have rs : recipSig m q.toNat = r := by unfold recipSig; rw [ite_eq_right p2, hr]
  have md : m*(2*recipSig m q.toNat + 1) % 2^32 = g := by rw [rs, Nat.mul_comm, hg]; omega
  rw [md] at wn
  have rx := h.eq
  obtain ⟨j, hj⟩ : ∃ j, j = f-150 := ⟨_, rfl⟩
  rw [← hj] at rx
  rw [show 197-f = 47-j by omega] at wn
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have split : (((2^48 + g : ℕ) : ℝ))/2^48 = 1 + (g*m : ℕ)/(2^48*m) := by push_cast; field_simp; norm_num
  rw [cq, split]
  by_cases d : g*m ≤ 2^(47-j)
  · left
    refine ⟨by rw [wn, ite_eq_left ⟨by omega, d⟩], lt_of_le_of_lt ?_ T0⟩
    rw [half_term (by omega) (by omega) rx]
    have : ((g*m : ℕ) : ℝ) ≤ 2^(47-j) := by exact_mod_cast d
    gcongr
  · have d := not_le.mp d
    exact .inr ⟨by rw [wn, ite_eq_right fun h => absurd h.2 (not_le.mpr d)]; rfl,
      T1.trans_lt (test_no (by omega) (by omega) rx d (key m0 m1 (by omega) hg d))⟩

end AsIfReal.Trigamma
