import AsIfReal.E1Big
import AsIfReal.E1Cells
import AsIf.MathCore.E1eMain

/-!
`as_if_e1ef_cr` from `2^25` on. Up to `2^126` the program moves the rounded reciprocal down when the cut below it lies
above `1/(x+1)`. From there on it divides and scales.
-/

namespace AsIfReal.E1e
open AsIf AsIf.E1e AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign AsIfReal.E1 Real

set_option exponentiation.threshold 600
set_option maxRecDepth 10000

variable {x : ℝ}

/-- The first two terms of the asymptotic series, and its remainder. -/
theorem G_series (hx : 0 < x) : 1/x - 1/x^2 ≤ G x ∧ G x ≤ 1/x - 1/x^2 + 2/x^3 := by
  have h : 1/x - 1/x^2 ≤ G x ∧ G x - 2/x^3 ≤ 1/x - 1/x^2 := by
    refine tail (R := fun t => 1/t - 1/t^2) (R' := fun t => -(1/t^2) + 2/t^3) (M := 1/x + 1/x^2) (ρ := 2/x^3) hx ?_ ?_ ?_ ?_
    · intro t ht
      have t0 : t ≠ 0 := (hx.trans_le ht).ne'
      have a : HasDerivAt (fun t : ℝ => 1/t) (-(1/t^2)) t :=
        ((hasDerivAt_inv t0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp [one_div])).congr_deriv
          (by rw [one_div])
      have b : HasDerivAt (fun t : ℝ => 1/t^2) (-(2/t^3)) t := by
        refine (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 t0)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by simp [one_div])).congr_deriv ?_
        field_simp; push_cast; ring
      exact (a.sub b).congr_deriv (by ring)
    · intro t ht
      have t0 : 0 < t := hx.trans_le ht
      have a : 1/t ≤ 1/x := by gcongr
      have b : 1/t^2 ≤ 1/x^2 := by gcongr
      have c : 0 < 1/t := by positivity
      have d : 0 < 1/t^2 := by positivity
      rw [abs_le]; constructor <;> linarith
    · intro t ht
      have t0 : 0 < t := hx.trans_le ht
      have e : -(1/t^2) + 2/t^3 - (1/t - 1/t^2) + 1/t = 2/t^3 := by ring
      rw [e]; positivity
    · intro t ht
      have t0 : 0 < t := hx.trans_le ht
      have e : -(1/t^2) + 2/t^3 - (1/t - 1/t^2) + 1/t = 2/t^3 := by ring
      rw [e]; gcongr
  exact ⟨h.1, by linarith [h.2]⟩

/-! ### Cuts -/

theorem cut_le {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
  have : (mid i : ℝ) ≤ mid j := by exact_mod_cast mid_mono h
  unfold cut; gcongr

theorem value_next (c : ℕ) : (value F.n c : ℝ)*(1 + 1/2^24) ≤ value F.n (c+1) := by
  have s := step (n := F.n) (by decide) c
  have b : value F.n c ≤ (2^24-1) * spacing F.n c := by
    have := Division.mant_lt (n := 2^23) (by decide) c
    change Dyadic.mant (2^23) c * spacing (2^23) c ≤ (2^24-1) * spacing (2^23) c
    exact Nat.mul_le_mul_right _ (by omega)
  have : 2^24 * value F.n c + value F.n c ≤ 2^24 * value F.n (c+1) := by omega
  have : (2^24 * value F.n c + value F.n c : ℝ) ≤ 2^24 * value F.n (c+1) := by exact_mod_cast this
  norm_num at this ⊢; linarith

theorem cut_next (c : ℕ) : cut c*(1 + 1/2^24) ≤ cut (c+1) := by
  have a := value_next c
  have b := value_next (c+1)
  unfold cut mid
  rw [div_mul_eq_mul_div]
  push_cast
  gcongr
  linarith

/-- No cut is the reciprocal of a number below `2^150` with a significand of 24 bits. -/
theorem cut_ne {m k : ℕ} (hm : (m:ℝ)*2^k < 2^150) (i : ℕ) : cut i*(m*2^k) ≠ 1 := by
  obtain ⟨M, e, eq, ub, -, lb⟩ := mid_spec i
  intro h
  have form : cut i*(m*2^k) = (((2*M+1)*(m*2^(e+k)) : ℕ) : ℝ)/2^150 := by
    unfold cut; rw [eq]; push_cast; rw [pow_add]; ring
  rw [form, div_eq_one_iff_eq (by positivity)] at h
  have h : (2*M+1)*(m*2^(e+k)) = 2^150 := by exact_mod_cast h
  have c : Nat.Coprime (2*M+1) (2^150) := (Nat.coprime_two_right.mpr ⟨M, rfl⟩).pow_right 150
  have one := Nat.Coprime.eq_one_of_dvd c ⟨_, h.symm⟩
  obtain rfl : M = 0 := by omega
  obtain rfl : e = 0 := by omega
  have h' : m*2^k = 2^150 := by simpa using h
  have : (m:ℝ)*2^k = 2^150 := by exact_mod_cast h'
  exact absurd hm (not_lt.mpr this.symm.le)

/-- The cuts times an integer significand. Below 1 they are at least `2^-48` below. -/
theorem cut_below {m k : ℕ} (hm : m < 2^24) (i : ℕ) (h : cut i*(m*2^k) < 1) : cut i*(m*2^k) ≤ 1 - 1/2^48 := by
  obtain ⟨M, e, eq, ub, -, -⟩ := mid_spec i
  have form : cut i*(m*2^k) = (((2*M+1)*m*2^(e+k) : ℕ) : ℝ)/2^150 := by
    unfold cut; rw [eq]; push_cast; rw [pow_add]; ring
  rw [form, div_lt_one (by positivity)] at h
  have h : (2*M+1)*m*2^(e+k) < 2^150 := by exact_mod_cast h
  have le : (2*M+1)*m*2^(e+k) + 2^102 ≤ 2^150 := by
    by_cases room : 102 ≤ e+k
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le room
      have a : (2*M+1)*m*2^(e+k) = ((2*M+1)*m*2^d)*2^102 := by rw [hd, pow_add]; ring
      rw [a, show 2^150 = 2^48*2^102 by norm_num] at h ⊢
      rw [show (2*M+1)*m*2^d*2^102 + 2^102 = ((2*M+1)*m*2^d + 1)*2^102 by ring]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right h))
    · have a : 2^(e+k) ≤ 2^101 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b : (2*M+1)*m ≤ (2^25-1)*(2^24-1) := Nat.mul_le_mul (by omega) (by omega)
      have c := Nat.mul_le_mul b a
      refine (Nat.add_le_add_right c _).trans (by norm_num)
  have le : (((2*M+1)*m*2^(e+k) : ℕ) : ℝ) + 2^102 ≤ 2^150 := by exact_mod_cast le
  rw [form, div_le_iff₀ (by positivity)]
  have : (1 - 1/2^48)*(2:ℝ)^150 = 2^150 - 2^102 := by norm_num
  linarith

/-- The value and the cut above the word with the exponent field `f` and the significand `r`. -/
theorem word_cut {f r : ℕ} (f0 : 1 ≤ f) (r0 : 2^23 ≤ r) (r1 : r < 2^24) :
    value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) ∧ cut (f*2^23 + (r-2^23)) = (2*r+1)*2^(f-1)/2^150 := by
  have v : value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) := by
    rw [value_fields (by omega), show (f*2^23 + (r-2^23)) % 2^23 = r-2^23 by omega,
      show (f*2^23 + (r-2^23))/2^23 = f by omega, show 2^23 + (r-2^23) = r by omega]
  refine ⟨v, ?_⟩
  have s := step (n := F.n) (by decide) (f*2^23 + (r-2^23))
  have g : spacing F.n (f*2^23 + (r-2^23)) = 2^(f-1) := by
    unfold spacing; rw [F_n]; congr 1; omega
  unfold cut mid
  rw [s, g, v]; push_cast; ring

/-- The rounding function of the proofs gives the word nearest to `N/d` units. -/
theorem nearest_quotient {d : ℕ} (hd : 0 < d) (N : ℕ) {w : W} (hw : w.toNat = round F d N) :
    Nearest ((N:ℝ)/d/2^149) w := by
  have c := round_correct F hd N
  rw [F_inf, ← hw] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  have D : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have m : mid i*d = d*value F.n i + d*value F.n (i+1) := by unfold mid; ring
  have p : (2:ℝ)^149 ≠ 0 := by positivity
  rw [key, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ p, div_lt_div_iff₀ two_pos D,
    div_eq_div_iff two_ne_zero D.ne']
  have a : ((mid i : ℕ) : ℝ)*d < N*2 ↔ mid i*d < 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  have b : ((mid i : ℕ) : ℝ)*d = N*2 ↔ mid i*d = 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  rw [a, b, m]
  exact Iff.rfl

/-- A word from `2^25` on, as a significand and a power of 2. -/
theorem parts {x : W} (lo : 0x4c000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : ∃ m f, m = 2^23 + x.toNat%2^23 ∧
    f = x.toNat/2^23 ∧ 2^23 ≤ m ∧ m < 2^24 ∧ 152 ≤ f ∧ f < 255 ∧ value F.n x.toNat = m*2^(f-1) ∧ finite x ∧
    real x = m*2^(f-150) ∧ ∀ k ≤ f - 127, (2:ℝ)^k ≤ real x := by
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = x.toNat/2^23 := ⟨_, rfl⟩
  have m0 : 2^23 ≤ m := by omega
  have m1 : m < 2^24 := by omega
  have f0 : 152 ≤ f := by omega
  have f1 : f < 255 := by omega
  have code : value F.n x.toNat = m*2^(f-1) := by
    have := (word_cut (f := f) (r := m) (by omega) m0 m1).1
    rwa [show f*2^23 + (m-2^23) = x.toNat by omega] at this
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have rx : real x = m*2^(f-150) := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), show x.toNat % 2^31 = x.toNat by omega, code, div_eq_iff (by positivity)]
    push_cast
    rw [mul_assoc, ← pow_add]; congr 2; omega
  refine ⟨m, f, hm, hf, m0, m1, f0, f1, code, fx, rx, fun k h => ?_⟩
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  rw [rx]
  calc (2:ℝ)^k ≤ 2^(23+(f-150)) := pow_le_pow_right₀ one_le_two (by omega)
    _ = 2^23*2^(f-150) := pow_add ..
    _ ≤ _ := by gcongr

/-! ### Up to `2^126` -/

set_option maxHeartbeats 2000000 in
theorem tail_correct {x : W} (lo : 0x4c000000 ≤ x.toNat) (hi : x.toNat < 0x7e800000)
    (far : Far 5 (G (real x)) ∨ 2^37 ≤ real x) :
    Nearest (G (real x)) (asif_mc_e1e_tail x (fdiv 0x3f800000#32 x)) := by
  obtain ⟨m, f, hm, hf, m0, m1, f0, f1, code, fx, rx, low⟩ := parts lo (by omega)
  have f2 : f < 253 := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = real x := ⟨_, rfl⟩
  rw [← ht] at rx low far ⊢
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  have M1 : (m:ℝ) < 2^24 := by exact_mod_cast m1
  have t25 : 2^25 ≤ t := low 25 (by omega)
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) t25
  have t2 : t < 2^126 := by
    rw [rx]
    calc (m:ℝ)*2^(f-150) < 2^24*2^(f-150) := by gcongr
      _ = 2^(24+(f-150)) := (pow_add ..).symm
      _ ≤ 2^126 := pow_le_pow_right₀ one_le_two (by omega)
  have t1 : (m:ℝ)*2^(f-150) < 2^150 := by rw [← rx]; exact t2.trans (by norm_num)
  obtain ⟨S0, S1⟩ := G_series t0
  have L := G_lower t0
  have Hi := G_lt t0
  obtain ⟨V, hV⟩ : ∃ V, V = G t := ⟨_, rfl⟩
  rw [← hV] at S0 S1 L Hi far ⊢
  have V1 : V*t < 1 := by rwa [lt_div_iff₀ t0] at Hi
  have V2 : 1 ≤ V*(t+1) := by rwa [div_le_iff₀ (by linarith)] at L
  have V0 : 0 < V := lt_of_lt_of_le (by positivity) L
  -- The rounded reciprocal.
  have div : (fdiv 0x3f800000#32 x).toNat = round F (value F.n x.toNat) (2^149*2^149) := by
    have xs : x.toNat % F.sign = x.toNat := by rw [F_sign]; omega
    have e := Alg.fdiv_form (a := 0x3f800000#32) (b := x) (by rw [F_sign, F_inf]; decide) (by rw [xs, F_inf]; omega)
      (by rw [xs]; omega)
    have one : value F.n ((0x3f800000#32 : W).toNat % F.sign) * 2^F.q = 2^149*2^149 := by decide +kernel
    have s1 : (decide (F.sign ≤ (0x3f800000#32 : W).toNat) ^^ decide (F.sign ≤ x.toNat)) = false := by
      rw [F_sign, decide_eq_false (show ¬ 2^31 ≤ (0x3f800000#32 : W).toNat by decide),
        decide_eq_false (show ¬ 2^31 ≤ x.toNat by omega)]
      rfl
    rw [xs, one, s1] at e
    have c := (round_correct F (d := value F.n x.toNat) (by rw [code]; positivity) (2^149*2^149)).1
    rw [F_inf] at c
    rw [e, BitVec.toNat_ofNat]
    simp only [Format.pack, Bool.false_eq_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt c (by norm_num))
  have nq : Nearest (1/t) (fdiv 0x3f800000#32 x) := by
    have n := nearest_quotient (by rw [code]; positivity) (2^149*2^149) div
    convert n using 1
    rw [rx, code]
    push_cast
    have : (2:ℝ)^(f-1) = 2^(f-150)*2^149 := by rw [← pow_add]; congr 1; omega
    have m0 : (0:ℝ) < m := by linarith [show (0:ℝ) < 2^23 by positivity]
    rw [this]; field_simp; norm_num
  have ne (i : ℕ) : cut i*t ≠ 1 := by rw [rx]; exact cut_ne t1 i
  have side (i : ℕ) : cut i < 1/t ↔ cut i*t < 1 := by rw [lt_div_iff₀ t0]
  have fin : (fdiv 0x3f800000#32 x).toNat < 0x7f800000 := by
    by_contra c
    have h := (nq.2 0x3f800000 (by norm_num)).mp (by omega)
    have b : (1:ℝ) ≤ cut 0x3f800000 := by
      unfold cut; rw [show mid 0x3f800000 = 16777217*2^126 by decide +kernel]; norm_num
    have d : 1/t ≤ 1/2^25 := by gcongr
    rcases h with h | h <;> norm_num [-abs_nonneg, -abs_pos] at *
    linarith
  have below {i : ℕ} (h : i < (fdiv 0x3f800000#32 x).toNat) : cut i*t < 1 := by
    rcases (nq.2 i (by omega)).mp h with c | c
    · exact (side i).mp c
    · exact absurd (by rw [c.1]; field_simp) (ne i)
  have above {i : ℕ} (h : (fdiv 0x3f800000#32 x).toNat ≤ i) (h2 : i < 0x7f800000) : 1 < cut i*t := by
    have := mt (nq.2 i h2).mpr (by omega)
    push Not at this
    exact lt_of_le_of_ne (by by_contra c; exact absurd ((side _).mpr (not_le.mp c)) (not_lt.mpr this.1)) (ne _).symm
  have q0 : 0 < (fdiv 0x3f800000#32 x).toNat := by
    by_contra c
    have h := above (i := 0) (by omega) (by norm_num)
    have z : cut 0 = 1/2^150 := by unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
    rw [z, one_div_mul_eq_div, lt_div_iff₀ (by positivity)] at h
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have wn := fun g => tail_nat (g := g) lo (by omega) q0
  rw [← hm, ← hf] at wn
  generalize asif_mc_e1e_tail x (fdiv 0x3f800000#32 x) = w at *
  generalize fdiv 0x3f800000#32 x = q at *
  obtain ⟨p, hp⟩ : ∃ p, p = q.toNat - 1 := ⟨_, rfl⟩
  have pq : q.toNat = p+1 := by omega
  have cp := below (i := p) (by omega)
  have cq := above (i := p+1) (by omega) (by omega)
  have earlier {i : ℕ} (h : i < p) : cut i < V := by
    have a : cut i*(1 + 1/2^24) ≤ cut p := (mul_le_mul_of_nonneg_right (cut_le (by omega : i ≤ p-1)) (by positivity)).trans (by
      have := cut_next (p-1); rwa [show p-1+1 = p by omega] at this)
    have c0 : 0 ≤ cut i := by unfold cut; positivity
    have b : cut i*(1 + 1/2^24)*t < 1 := (mul_le_mul_of_nonneg_right a t0.le).trans_lt cp
    have c : cut i*(t+1) ≤ cut i*((1 + 1/2^24)*t) := by
      gcongr
      norm_num at t25 ⊢; linarith
    by_contra n
    have n := not_lt.mp n
    have : V*(t+1) ≤ cut i*(t+1) := by gcongr
    linarith
  have later {i : ℕ} (h : p < i) (h2 : i < 0x7f800000) : V < cut i := by
    have := above (i := i) (by omega) h2
    by_contra n
    have : cut i*t ≤ V*t := by gcongr; exact not_lt.mp n
    linarith
  suffices test : (w.toNat = p ∧ V < cut p) ∨ (w.toNat = p+1 ∧ cut p < V) by
    refine ⟨by rcases test with c | c <;> omega, fun i hi => ?_⟩
    have yes (h : cut i < V) (l : i < w.toNat) : i < w.toNat ↔ cut i < V ∨ (cut i = V ∧ i % 2 = 1) :=
      ⟨fun _ => .inl h, fun _ => l⟩
    have no (h : V < cut i) (l : ¬ i < w.toNat) : i < w.toNat ↔ cut i < V ∨ (cut i = V ∧ i % 2 = 1) := by
      refine ⟨fun c => absurd c l, ?_⟩
      rintro (c | c)
      · exact absurd c (not_lt.mpr h.le)
      · rw [c.1] at h; exact absurd h (lt_irrefl _)
    rcases lt_trichotomy i p with c | c | c
    · exact yes (earlier c) (by rcases test with d | d <;> omega)
    · rcases test with d | d
      · exact no (by rw [c]; exact d.2) (by omega)
      · exact yes (by rw [c]; exact d.2) (by omega)
    · exact no (later c hi) (by rcases test with d | d <;> omega)
  have c0 : 0 ≤ cut p := by unfold cut; positivity
  -- A cut below `1/(x+1)`.
  have right (h : cut p*(t+1) < 1) : cut p < V := by
    by_contra n
    have : V*(t+1) ≤ cut p*(t+1) := by gcongr; exact not_lt.mp n
    linarith
  -- The cut below the reciprocal as a multiple of `2^-48/x`.
  obtain ⟨r, r0, r1, rs, cr, small⟩ : ∃ r, 2^23 + 1 ≤ r ∧ r ≤ 2^24 ∧ recipSig m q.toNat = r ∧
      cut p*t = ((m*(2*r-1) : ℕ) : ℝ)/2^48 ∧ 2^48 < m*(2*r-1) + 2^26 := by
    have scale : (2:ℝ)^(252-f)/2^150*2^(f-150) = 1/2^48 := by
      rw [div_mul_eq_mul_div, ← pow_add, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
      congr 1; omega
    by_cases p2 : m = 2^23
    · have same : q = BitVec.ofNat 32 ((254-f)*2^23) := by
        have n : ((254-f)*2^23) % 2^32 = (254-f)*2^23 := Nat.mod_eq_of_lt (by omega)
        have v := (word_cut (f := 254-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)).1
        rw [Nat.sub_self, Nat.add_zero] at v
        refine nq.unique (nearest_exact (by rw [BitVec.toNat_ofNat, n]; omega) ?_)
        rw [BitVec.toNat_ofNat, n, v, rx, p2, show 254-f-1 = 253-f by omega]
        push_cast
        rw [div_eq_div_iff (by positivity) (by positivity), one_mul, mul_mul_mul_comm, ← pow_add,
          show 253-f+(f-150) = 103 by omega]
        norm_num
      have qn : q.toNat = (254-f)*2^23 := by rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have c := (word_cut (f := 253-f) (r := 2^24-1) (by omega) (by norm_num) (by norm_num)).2
      rw [show (253-f)*2^23 + (2^24-1-2^23) = p by omega, show 253-f-1 = 252-f by omega] at c
      refine ⟨2^24, by norm_num, le_rfl, by unfold recipSig; rw [ite_eq_left p2], ?_, by rw [p2]; norm_num⟩
      rw [c, rx, show (2*((2^24-1 : ℕ) : ℝ)+1)*2^(252-f)/2^150*(m*2^(f-150)) =
        (2*((2^24-1 : ℕ) : ℝ)+1)*m*(2^(252-f)/2^150*2^(f-150)) by ring, scale]
      push_cast; norm_num; ring
    have m2 : 2^23 + 1 ≤ m := by omega
    have M2 : (2:ℝ)^23 + 1 ≤ m := by exact_mod_cast m2
    have M3 : (m:ℝ) ≤ 2^24 - 1 := by
      have : m + 1 ≤ 2^24 := m1
      have : (m:ℝ) + 1 ≤ 2^24 := by exact_mod_cast this
      linarith
    have form {r : ℕ} (r0 : 2^23 ≤ r) (r1 : r < 2^24) : cut ((253-f)*2^23 + (r-2^23))*t = (2*r+1)*m/2^48 := by
      rw [(word_cut (by omega) r0 r1).2, rx, show 253-f-1 = 252-f by omega,
        show (2*(r:ℝ)+1)*2^(252-f)/2^150*(m*2^(f-150)) = (2*r+1)*m*(2^(252-f)/2^150*2^(f-150)) by ring, scale]
      ring
    have lower : (253-f)*2^23 < q.toNat := by
      by_contra n
      have a := above (i := (253-f)*2^23) (by omega) (by omega)
      have b := form (r := 2^23) le_rfl (by norm_num)
      rw [Nat.sub_self, Nat.add_zero] at b
      rw [b, lt_div_iff₀ (by positivity)] at a
      have c := mul_le_mul_of_nonneg_left M3 (show (0:ℝ) ≤ 2*((2^23 : ℕ) : ℝ)+1 by positivity)
      have d : (2*((2^23 : ℕ) : ℝ)+1)*(2^24-1) < 1*2^48 := by norm_num
      linarith
    have upper : q.toNat < (254-f)*2^23 := by
      by_contra n
      have a := below (i := (254-f)*2^23 - 1) (by omega)
      have b := form (r := 2^24-1) (by norm_num) (by norm_num)
      rw [show (253-f)*2^23 + (2^24-1-2^23) = (254-f)*2^23 - 1 by omega] at b
      rw [b, div_lt_iff₀ (by positivity)] at a
      have c := mul_le_mul_of_nonneg_left M2 (show (0:ℝ) ≤ 2*((2^24-1 : ℕ) : ℝ)+1 by positivity)
      have d : 1*2^48 ≤ (2*((2^24-1 : ℕ) : ℝ)+1)*(2^23+1) := by norm_num
      linarith
    obtain ⟨r, hr⟩ : ∃ r, r = 2^23 + q.toNat % 2^23 := ⟨_, rfl⟩
    have r0 : 2^23 + 1 ≤ r := by omega
    have r1 : r < 2^24 := by omega
    have a := form (r := r-1) (by omega) (by omega)
    rw [show (253-f)*2^23 + (r-1-2^23) = p by omega] at a
    have b := form (r := r) (by omega) r1
    rw [show (253-f)*2^23 + (r-2^23) = p+1 by omega] at b
    refine ⟨r, r0, r1.le, by unfold recipSig; rw [ite_eq_right p2, hr], ?_, ?_⟩
    · rw [a, show 2*r-1 = 2*(r-1)+1 by omega]; push_cast; ring
    · rw [b, lt_div_iff₀ (by positivity), one_mul] at cq
      have big : 2^48 < (2*r+1)*m := by exact_mod_cast cq
      have e : (2*r+1)*m = m*(2*r-1) + 2*m := by
        rw [show 2*r+1 = 2*r-1+2 by omega]; ring
      omega
  have lt : m*(2*r-1) < 2^48 := by
    rw [cr, div_lt_one (by positivity)] at cp
    exact_mod_cast cp
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt lt
  obtain ⟨g', hg'⟩ : ∃ g', g' = g+1 := ⟨_, rfl⟩
  rw [Nat.add_assoc, ← hg'] at hg
  have wn := wn g' (by omega) (by rw [rs]; omega)
  have cg : cut p*t = 1 - (g':ℝ)/2^48 := by
    have h : ((2^48 : ℕ) : ℝ) = ((m*(2*r-1) + g' : ℕ) : ℝ) := by exact_mod_cast hg
    rw [cr, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
    push_cast at h ⊢
    linarith
  by_cases big : 175 ≤ f
  · right
    refine ⟨by rw [wn, ite_eq_right (by omega)]; omega, right ?_⟩
    have a := cut_below (k := f-150) m1 p (by rw [← rx]; exact cp)
    rw [← rx] at a
    have t48 := low 48 (by omega)
    have b : cut p ≤ 1/2^48*(cut p*t) := by
      calc cut p = 1/2^48*(cut p*2^48) := by ring
        _ ≤ _ := by gcongr
    have c : 1/2^48*(cut p*t) < 1/2^48*1 := by gcongr
    rw [mul_add, mul_one]; linarith
  obtain ⟨j, hj⟩ : ∃ j, j = f-150 := ⟨_, rfl⟩
  rw [← hj] at rx wn
  rw [show 198-f = 48-j by omega] at wn
  have pow : 2^(48-j)*2^j = 2^48 := by rw [← pow_add]; congr 1; omega
  have J0 : 0 < 2^j := by positivity
  by_cases d : g'*m + g'/2^j < 2^(48-j)
  · left
    refine ⟨by rw [wn, ite_eq_left (show f < 175 ∧ g'*m + g'/2^j < 2^(48-j) from ⟨by omega, d⟩)]; omega, ?_⟩
    have d1 : g'*m < 2^(48-j) := lt_of_le_of_lt (Nat.le_add_right _ _) d
    rcases far with far | far
    · -- `G(x)` lies on the same side as `1/(x+1)`.
      have s : g' < (2^(48-j) - g'*m)*2^j := (Nat.div_lt_iff_lt_mul J0).mp (by omega)
      have s : g' + g'*m*2^j < 2^48 := by
        have e : (2^(48-j) - g'*m)*2^j + g'*m*2^j = 2^48 := by rw [← Nat.add_mul, Nat.sub_add_cancel d1.le, pow]
        omega
      have s : (g':ℝ)*(t+1) < 2^48 := by
        have : (g':ℝ) + g'*m*2^j < 2^48 := by exact_mod_cast s
        rw [rx]; linarith
      have c : 1/(t+1) < cut p := by
        rw [div_lt_iff₀ (by linarith)]
        have : t < cut p*(t+1)*t := by
          rw [show cut p*(t+1)*t = cut p*t*(t+1) by ring, cg]
          have : (g':ℝ)/2^48*(t+1) < 1 := by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; exact s
          linarith
        exact lt_of_mul_lt_mul_right (by linarith) t0.le
      have near : |1/(t+1) - V| ≤ 5/2^52*V := by
        have u : 1/t - 1/t^2 + 1/t^3 - 1/t^4 ≤ 1/(t+1) := by
          rw [le_div_iff₀ (by linarith)]
          have : (1/t - 1/t^2 + 1/t^3 - 1/t^4)*(t+1) = 1 - 1/t^4 := by field_simp; ring
          rw [this]; have : 0 < 1/t^4 := by positivity
          linarith
        have v : 1/t^3 + 1/t^4 ≤ 5/2^52*V := by
          have a : 1/t^3 + 1/t^4 = (1/t)^2*(1 + 1/t)*(1/t) := by field_simp
          have b : 1/t ≤ 1/2^25 := by gcongr
          have c : 1/t ≤ (1 + 1/t)*V := by
            rw [show 1/t = 1/t*1 by ring]
            calc 1/t*1 ≤ 1/t*(V*(t+1)) := by gcongr
              _ = _ := by field_simp
          rw [a]
          calc (1/t)^2*(1 + 1/t)*(1/t) ≤ (1/2^25)^2*(1 + 1/2^25)*((1 + 1/2^25)*V) := by
                gcongr
                exact c.trans (by gcongr)
            _ = (1/2^25)^2*(1 + 1/2^25)*(1 + 1/2^25)*V := by ring
            _ ≤ _ := by gcongr; norm_num
        have w : 1/t^2 = 1/t^2 := rfl
        have z : 2/t^3 = 1/t^3 + 1/t^3 := by ring
        rw [abs_le]; constructor <;> linarith
      have a := abs_le.mp near
      rcases lt_abs.mp (far p) with h | h
      · exfalso; linarith [a.1, a.2]
      · linarith
    · -- The distance of the cut is a multiple of a large power of 2.
      have j1 : 14 ≤ j := by
        by_contra n
        have : t < 2^37 := by
          rw [rx]
          calc (m:ℝ)*2^j < 2^24*2^j := by gcongr
            _ = 2^(24+j) := (pow_add ..).symm
            _ ≤ 2^37 := pow_le_pow_right₀ one_le_two (by omega)
        linarith
      have s : g'*m*2^j + 2^j ≤ 2^48 := by
        calc g'*m*2^j + 2^j = (g'*m+1)*2^j := by ring
          _ ≤ 2^(48-j)*2^j := Nat.mul_le_mul_right _ d1
          _ = 2^48 := pow
      have s : (g':ℝ)*t + 2^j ≤ 2^48 := by
        have : (g':ℝ)*m*2^j + 2^j ≤ 2^48 := by exact_mod_cast s
        rw [rx]; linarith
      have J : (2:ℝ)^14 ≤ 2^j := pow_le_pow_right₀ one_le_two j1
      -- on the scale `t^2`
      have a : V*t^2 ≤ t - 1 + 2/t := by
        calc V*t^2 ≤ (1/t - 1/t^2 + 2/t^3)*t^2 := by gcongr
          _ = _ := by field_simp
      have b : cut p*t^2 = t - (g':ℝ)*t/2^48 := by rw [pow_two, ← mul_assoc, cg]; ring
      have c : (g':ℝ)*t/2^48 ≤ 1 - 2^14/2^48 := by
        rw [div_le_iff₀ (by positivity)]; norm_num at J s ⊢; linarith
      have e : 2/t ≤ 2/2^37 := by gcongr
      by_contra n
      have : cut p*t^2 ≤ V*t^2 := by gcongr; exact not_lt.mp n
      rw [b] at this
      norm_num at this a c e; linarith
  · right
    refine ⟨by rw [wn, ite_eq_right fun h => d h.2]; omega, right ?_⟩
    have s : 2^48 ≤ g' + g'*m*2^j := by
      by_contra n
      apply d
      have d1 : g'*m < 2^(48-j) := by
        refine Nat.lt_of_mul_lt_mul_right (a := 2^j) ?_
        rw [pow]; omega
      have : g'/2^j < 2^(48-j) - g'*m := by
        rw [Nat.div_lt_iff_lt_mul J0, Nat.sub_mul, pow]; omega
      omega
    have s : 2^48 < g'*(m*2^j+1) := by
      refine lt_of_le_of_ne (by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; omega) fun e => ?_
      have odd : Nat.Coprime (m*2^j+1) (2^48) := by
        refine (Nat.coprime_two_right.mpr ?_).pow_right 48
        rw [show j = j-1+1 by omega, pow_succ]
        exact ⟨m*2^(j-1), by ring⟩
      have one := Nat.Coprime.eq_one_of_dvd odd ⟨g', by rw [e, Nat.mul_comm]⟩
      have : 0 < m*2^j := Nat.mul_pos (by omega) J0
      omega
    have s : (2:ℝ)^48 < g'*(t+1) := by
      have : (2:ℝ)^48 < g'*(m*2^j+1) := by exact_mod_cast s
      rw [rx]; exact this
    have : cut p*(t+1)*t < t := by
      rw [show cut p*(t+1)*t = cut p*t*(t+1) by ring, cg]
      have : 1 < (g':ℝ)/2^48*(t+1) := by rw [div_mul_eq_mul_div, one_lt_div (by positivity)]; exact s
      linarith
    exact lt_of_mul_lt_mul_right (by linarith) t0.le

end AsIfReal.E1e
