import AsIfReal.E1Start
import AsIfReal.E1High
import AsIfReal.E1Zone
import AsIf.MathCore.E1Cover

/-!
From the runs to correct rounding of `as_if_e1f_cr`. No rounding midpoint lies between `E_1(x)` and the number that the
last operation rounds, unless the input is listed with its result.
-/

namespace AsIfReal.E1
open AsIf AsIf.E1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Rounding -/

/-- A number on the same side of every midpoint rounds in the same way. -/
theorem nearest_same {V F : ℝ} {y : W} (h : Nearest V y) (same : ∀ i, (cut i < V ∧ cut i < F) ∨ (V < cut i ∧ F < cut i)) :
    Nearest F y := by
  refine ⟨h.1, fun i hi => (h.2 i hi).trans ?_⟩
  rcases same i with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c) <;> exfalso <;> linarith [c]

theorem side_of {V F ε c : ℝ} (near : |V - F| ≤ ε) (far : ε < |F - c|) : (c < V ∧ c < F) ∨ (V < c ∧ F < c) := by
  have n := abs_le.mp near
  rcases lt_abs.mp far with h | h
  · exact .inl ⟨by linarith [n.1], by linarith [(abs_nonneg _).trans near]⟩
  · exact .inr ⟨by linarith [n.2], by linarith [(abs_nonneg _).trans near]⟩

/-- The last addition rounds a positive pair to the nearest word. -/
theorem pair_nearest {r : DF} (h : finite r.hi) (l : finite r.lo) (pos : 0 < dv r) :
    Nearest (dv r) (fadd r.hi r.lo) := by
  rcases nearest_sum h l (show real r.hi + real r.lo ≠ 0 from pos.ne') with n | n
  · exact n.2
  · exact absurd n.1 (not_lt.mpr pos.le)

theorem cut_mono {i j : ℕ} (h : i ≤ j) : cut i ≤ cut j := by
  have : (mid i : ℝ) ≤ mid j := by exact_mod_cast mid_mono h
  unfold cut; gcongr

/-- The word with the significand `n` and the last place `2^-q`. -/
theorem word_at {q n : ℕ} (q1 : q + 1 ≤ 149) (n1 : 2^23 ≤ n) (n2 : n < 2^24) :
    (149-q)*2^23 + n < 0x7f800000 ∧ real (BitVec.ofNat 32 ((149-q)*2^23 + n)) = (n:ℝ)/2^q := by
  have lt : (149-q)*2^23 + n < 0x7f800000 := by omega
  refine ⟨lt, ?_⟩
  rw [real_word (by omega), value_fields (by omega), show ((149-q)*2^23 + n)/2^23 - 1 = 149-q by omega,
    show 2^23 + ((149-q)*2^23 + n) % 2^23 = n by omega]
  have e : (2:ℝ)^149 = 2^(149-q)*2^q := by rw [← pow_add]; congr 1; omega
  rw [e]; push_cast; field_simp

theorem finite_code {x : W} (h : x.toNat < 0x7f800000) : finite x := by unfold finite; rw [F_sign, F_inf]; omega

/-- Positive words are ordered like their codes. -/
theorem real_code {x : W} (h : x.toNat < 0x7f800000) : real x = (value F.n x.toNat : ℝ)/2^149 := by
  have := real_word (i := x.toNat) (by omega)
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem real_mono {x y : W} (hx : x.toNat < 0x7f800000) (hy : y.toNat < 0x7f800000) : real x < real y ↔ x.toNat < y.toNat := by
  rw [real_code hx, real_code hy, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]
  constructor
  · intro h; by_contra c; have := value_le.mpr (not_lt.mp c); omega
  · exact fun h => value_strict h

/-! ### Above 5/4 -/

variable {ups : List Run} {backs : List Back}

theorem up_rounds (facts : Facts ups backs) {x : W} (h1 : 0x3fa00000 < x.toNat) (h2 : x.toNat < 0x42c80000) :
    Nearest (E1 (real x)) (as_if_e1f_cr x) := by
  have f := facts.up
  simp only [Bool.and_eq_true] at f
  obtain ⟨light, link, span⟩ := f
  -- the light checks of a run
  have light (u : Run) (hu : u ∈ ups) := List.all_eq_true.mp light u hu
  have parts {u : Run} (hu : u ∈ ups) : u.kind = .up ∧ u.ok = true ∧ u.P.w = 0 ∧ u.P.g + u.P.r + 1 ≤ 149 ∧
      (∃ z ∈ highZones, z.A*2^u.P.g ≤ u.b.X*64 ∧ u.a.X*64 ≤ z.B*2^u.P.g ∧ z.T ≤ u.P.T) ∧
      ∀ p ∈ u.list, u.b.X*2^u.P.r ≤ p.1 ∧ p.1 < u.a.X*2^u.P.r := by
    have := light u hu
    simp only [Run.light, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, Nat.ble_eq, List.any_eq_true, List.all_eq_true,
      Nat.blt_eq] at this
    obtain ⟨a, b, c, d, e, g⟩ := this
    exact ⟨a, b, c, d, e, g⟩
  have start : ∀ u ∈ ups.head?, Run.starts u := by
    intro u hu
    have h := facts.upFirst
    rw [Option.mem_def] at hu
    rw [hu] at h
    simp only [Option.any_some, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨U, g, X, hf, y, κ⟩ := h
    have m : u ∈ ups := List.mem_of_head? hu
    unfold Run.starts Good
    rw [(parts m).1, (parts m).2.2.1, U, g, X, hf, y, κ, show ((800:ℕ):ℝ)*2^0/2^3 = 100 by norm_num]
    exact start_high
  have all := chain_sound (kinds := fun k => k = .up) (by rintro _ _ rfl rfl; exact ⟨rfl, Iff.rfl⟩) ups
    (fun u hu => ⟨(parts hu).1, (parts hu).2.1, fun _ => (parts hu).2.2.1, facts.upSweep u hu⟩) link start
  -- the numbers of a run
  have range {u : Run} (hu : u ∈ ups) : 2^23 ≤ u.b.X*2^u.P.r ∧ u.a.X*2^u.P.r ≤ 2^24 := by
    have := (parts hu).2.1
    simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq] at this
    exact this.2.2.2.2
  have base {u : Run} (hu : u ∈ ups) : u.base = (149-(u.P.g+u.P.r))*2^23 := by
    unfold Run.base; rw [(parts hu).2.2.1, Nat.add_zero]
  have place {u : Run} (hu : u ∈ ups) {n : ℕ} (n1 : u.b.X*2^u.P.r ≤ n) (n2 : n < u.a.X*2^u.P.r) (e : u.base + n = x.toNat) :
      real x = Run.at u n := by
    have r := range hu
    have w := (word_at (parts hu).2.2.2.1 (n := n) (by omega) (by omega)).2
    rw [← base hu, e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
    rw [w]; unfold Run.at; rw [(parts hu).2.2.1, pow_zero, mul_one]
  by_cases l : ∃ u ∈ ups, ∃ p ∈ u.list, u.base + p.1 = x.toNat
  · obtain ⟨u, hu, p, hp, e⟩ := l
    obtain ⟨n1, n2⟩ := (parts hu).2.2.2.2.2 p hp
    rcases all u hu p.1 n1 n2 with ⟨w, m, near⟩ | ⟨no, -⟩
    · have pt := List.all_eq_true.mp (facts.upPoints u hu) _ m
      dsimp only at pt
      rw [Nat.beq_eq, e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at pt
      rw [(parts hu).1, ← place hu n1 n2 e] at near
      rwa [← pt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at near
    · exact absurd (List.mem_map_of_mem hp) no
  · push Not at l
    obtain ⟨r, hr, r1, r2⟩ := spans_sound span h1.le h2
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    dsimp only [Run.lo, Run.hi] at r1 r2
    obtain ⟨n, hn⟩ : ∃ n, n = x.toNat - u.base := ⟨_, rfl⟩
    have e : u.base + n = x.toNat := by omega
    have n1 : u.b.X*2^u.P.r ≤ n := by omega
    have n2 : n < u.a.X*2^u.P.r := by omega
    have pl := place hu n1 n2 e
    rcases all u hu n n1 n2 with ⟨w, m, -⟩ | ⟨-, far⟩
    · exact absurd e (l u hu _ m)
    have soft : x ∉ hardWords := by
      intro h
      have t := List.all_eq_true.mp facts.table x h
      rw [show Nat.ble x.toNat 0x3fa00000 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, cond_f, List.any_eq_true] at t
      obtain ⟨v, hv, t⟩ := t
      obtain ⟨p, hp, t⟩ := List.any_eq_true.mp t
      exact l v hv p hp (Nat.beq_eq.mp t)
    rw [ordinary (by omega) h2 soft, show Nat.ble x.toNat 0x3fa00000 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, cond_f]
    obtain ⟨z, hz, zA, zB, zT⟩ := (parts hu).2.2.2.2.1
    have G0 : (0:ℝ) < 2^u.P.g := by positivity
    have R0 : (0:ℝ) < 2^u.P.r := by positivity
    have w0 := (parts hu).2.2.1
    have val : real x*(2^u.P.g*2^u.P.r) = n := by
      rw [pl]; unfold Run.at; rw [w0, pow_zero, mul_one, pow_add]; field_simp
    have fx : finite x := finite_code (by omega)
    obtain ⟨V, near, err⟩ := high_zone hz fx (by
      rw [div_le_iff₀ (by positivity)]
      have a : (z.A:ℝ)*2^u.P.g ≤ u.b.X*64 := by exact_mod_cast zA
      have b : (u.b.X:ℝ)*2^u.P.r ≤ n := by exact_mod_cast n1
      rw [← val] at b
      have b : (u.b.X:ℝ) ≤ real x*2^u.P.g := le_of_mul_le_mul_right (by linarith) R0
      refine le_of_mul_le_mul_right ?_ G0
      linarith) (by
      rw [lt_div_iff₀ (by positivity)]
      have a : (u.a.X:ℝ)*64 ≤ z.B*2^u.P.g := by exact_mod_cast zB
      have b : (n:ℝ) < u.a.X*2^u.P.r := by exact_mod_cast n2
      rw [← val] at b
      have b : real x*2^u.P.g < u.a.X := lt_of_mul_lt_mul_right (by linarith) R0.le
      refine lt_of_mul_lt_mul_right ?_ G0.le
      linarith)
    rw [(parts hu).1, ← pl] at far
    have p : 0 < E1 (real x) := by
      by_contra c
      have x0 : 0 < real x := by
        rw [pl]; unfold Run.at
        have := (range hu).1
        have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        positivity
      exact c (pos x0)
    refine nearest_same near fun i => side_of err ((mul_le_mul_of_nonneg_right ?_ p.le).trans_lt (far i))
    gcongr

/-! ### Up to 5/4 -/

/-- `E_1` at the ends of the range. -/
theorem low_range {X : ℝ} (x0 : 1/2^149 ≤ X) (x1 : X ≤ 5/4) : 0.145 ≤ E1 X ∧ E1 X ≤ 102.8 := by
  have p : (0:ℝ) < 1/2^149 := by positivity
  have c := c0_bounds
  constructor
  · refine le_trans ?_ (E1_mono (p.trans_le x0) x1)
    have s := abs_le.mp (series_near (x := 5/4) (by norm_num) le_rfl)
    have l : log (5/4) ≤ 0.2236 := by
      have h : (31:ℕ)*log (5/4) ≤ (10:ℕ)*log 2 := by
        rw [← log_pow, ← log_pow]
        exact log_le_log (by positivity) (by norm_num)
      have := log_two_lt_d9
      push_cast at h
      linarith
    have q : 0.9467 ≤ pt 17 (5/4) := by simp only [pt, tm]; norm_num
    have n : (1.1:ℝ)/2^50 ≤ 0.000001 := by norm_num
    linarith [s.1, c.1]
  · refine (E1_mono p x0).trans ((at_power 149).trans ?_)
    have a := ((pt_low p.le (X := 1/2^149) (by norm_num) 17).1).2
    have n : (1:ℝ)/2^149 ≤ 0.001 := by norm_num
    have m : (1:ℝ)/2^40 ≤ 0.001 := by norm_num
    push_cast
    linarith

theorem zone_of {p : ℕ × ℕ} (h : p ∈ lowZones) : ∃ z ∈ zones, (z.1:ℝ) = (p.1:ℝ)/64 ∧ z.2 = p.2 := by
  simp only [lowZones, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(9/64, 11680), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(1/4, 6360), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(9/16, 1512), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(17/16, 660), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(2, 386), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(4, 273), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(8, 242), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(16, 229), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(32, 222), by simp [zones], by norm_num, rfl⟩
  · exact ⟨(64, 219), by simp [zones], by norm_num, rfl⟩

theorem low_rounds (facts : Facts ups backs) {x : W} (h1 : 0 < x.toNat) (h2 : x.toNat ≤ 0x3fa00000) :
    Nearest (E1 (real x)) (as_if_e1f_cr x) := by
  have f := facts.back
  simp only [Bool.and_eq_true] at f
  obtain ⟨light, link, span⟩ := f
  have parts {u : Back} (hu : u ∈ backs) : u.own = true ∧ u.ok = true ∧
      (∃ z ∈ lowZones, z.1*2^u.P.g ≤ u.a.M*64 ∧ z.2 ≤ u.P.T) ∧
      ∀ p ∈ u.list, u.a.M*2^u.P.r ≤ p.s ∧ p.s < u.b.M*2^u.P.r := by
    have := List.all_eq_true.mp light u hu
    simp only [Back.light, Bool.and_eq_true, Nat.ble_eq, List.any_eq_true, List.all_eq_true, Nat.blt_eq] at this
    exact this
  have start : ∀ u ∈ backs.head?, Back.starts E1 u := by
    intro u hu
    have h := facts.backFirst
    rw [Option.mem_def] at hu
    rw [hu] at h
    simp only [Option.any_some, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨U, g, M, X, e, κ, η⟩ := h
    have m : u ∈ backs := List.mem_of_head? hu
    unfold Back.starts
    rw [(parts m).1, U, g, M, X, e, κ, η]
    exact start_low
  have all := chain_back (k := fun x => exp (-x)) (.inl ⟨rfl, rfl, rfl⟩) backs (fun u hu => ⟨(parts hu).1, (parts hu).2.1, facts.backSweep u hu⟩) link start
  have fin : x.toNat < 0x7f800000 := by omega
  have fx : finite x := finite_code fin
  have rx := real_code fin
  have xlo : 1/2^149 ≤ real x := by
    rw [rx]
    have : value F.n 0 < value F.n x.toNat := value_strict h1
    have : (1:ℝ) ≤ value F.n x.toNat := by exact_mod_cast (show 1 ≤ value F.n x.toNat by omega)
    gcongr
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) xlo
  have le_word {c : ℕ} (hc : c < 0x7f800000) (h : x.toNat ≤ c) : real x ≤ real (BitVec.ofNat 32 c) := by
    rw [rx, real_word (by omega)]
    have : value F.n x.toNat ≤ value F.n c := value_le.mpr h
    gcongr
  have xhi : real x ≤ 5/4 := by
    refine (le_word (c := 0x3fa00000) (by norm_num) h2).trans (le_of_eq ?_)
    rw [real_word (by norm_num), show value F.n 0x3fa00000 = 5*2^147 by decide +kernel]; norm_num
  obtain ⟨F1, F2⟩ := low_range xlo xhi
  by_cases l : ∃ u ∈ backs, ∃ p ∈ u.list, p.x = x.toNat
  · obtain ⟨u, hu, p, hp, e⟩ := l
    obtain ⟨n1, n2⟩ := (parts hu).2.2.2 p hp
    rcases all u hu p.s n1 n2 x h1 fin with ⟨c, hc, cx, near⟩ | ⟨-, no⟩
    · have pt := List.all_eq_true.mp (facts.backPoints u hu) _ hc
      rw [show Nat.beq c.x 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, cond_f, Nat.beq_eq, cx,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] at pt
      rwa [← pt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at near
    · exact absurd e (no p hp rfl)
  · push Not at l
    have soft : x ∉ hardWords := by
      intro h
      have t := List.all_eq_true.mp facts.table x h
      rw [Nat.ble_eq.mpr h2, cond_t, List.any_eq_true] at t
      obtain ⟨v, hv, t⟩ := t
      obtain ⟨p, hp, t⟩ := List.any_eq_true.mp t
      exact l v hv p hp (Nat.beq_eq.mp t)
    rw [ordinary h1 (by omega) soft, Nat.ble_eq.mpr h2, cond_t]
    have small : real (BitVec.ofNat 32 0x32800000) = 1/2^26 := by
      rw [real_word (by norm_num), show value F.n 0x32800000 = 2^123 by decide +kernel]
      norm_num
    obtain ⟨o, e1, e2⟩ := le_near h1 h2 x0 xhi
      (fun h => by rw [← small]; exact (real_mono fin (by decide)).mpr h)
      (fun h => by
        rw [← small]; by_contra c
        exact h ((real_mono fin (by decide)).mp (not_le.mp c)))
    have err {z : ℚ × ℕ} (hz : z ∈ zones) (lo : (z.1:ℝ)*(1-1/2^20) ≤ E1 (real x)) := le_zone x0 xhi e1 e2 hz lo
    have rough := err (z := (9/64, 11680)) (by simp [zones]) (by push_cast; norm_num at F1 ⊢; linarith)
    have rough : |dv (asif_e1_le_df x) - E1 (real x)| ≤ 1/2^38*E1 (real x) :=
      rough.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
    have ro := abs_le.mp rough
    have V0 : 0 < dv (asif_e1_le_df x) := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
    refine nearest_same (pair_nearest o.hi o.lo V0) fun i => ?_
    generalize dv (asif_e1_le_df x) = V at *
    by_cases i1 : i < 0x3e100000
    · -- below 9/64
      left
      have c : cut i ≤ 9/64 := by
        refine (cut_mono (show i ≤ 0x3e0fffff by omega)).trans ?_
        unfold cut
        rw [show mid 0x3e0fffff = 18874367*2^123 by decide +kernel]; norm_num
      constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith
    by_cases i2 : 0x42ce0000 ≤ i
    · right
      have c : 103 ≤ cut i := by
        refine le_trans ?_ (cut_mono i2)
        unfold cut
        rw [show mid 0x42ce0000 = 27000833*2^132 by decide +kernel]; norm_num
      constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith
    obtain ⟨r, hr, r1, r2⟩ := spans_sound span (c := i) (by omega) (by omega)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    rw [List.mem_reverse] at hu
    dsimp only [Back.lo, Back.hi] at r1 r2
    have ok := (parts hu).2.1
    simp only [Back.ok, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
    obtain ⟨T1, q5, q35, -, s1, s2⟩ := ok
    obtain ⟨s, hs⟩ : ∃ s, s = i - u.base := ⟨_, rfl⟩
    have e : i = (149-(u.P.g+u.P.r))*2^23 + s := by unfold Back.base at *; omega
    have n1 : u.a.M*2^u.P.r ≤ s := by omega
    have n2 : s < u.b.M*2^u.P.r := by omega
    have cu := (cuts (q := u.P.g+u.P.r) (s := s) (by omega) (by omega) (by omega)).1
    rw [← e] at cu
    rcases all u hu s n1 n2 x h1 fin with ⟨c, hc, cx, -⟩ | ⟨far, -⟩
    · exact absurd cx (l u hu c hc)
    rw [← cu] at far
    obtain ⟨p, hp, z1, z2⟩ := (parts hu).2.2.1
    obtain ⟨z, hz, ez, eT⟩ := zone_of hp
    have F0 : 0 ≤ E1 (real x) := by linarith
    by_cases big : (z.1:ℝ)*(1-1/2^20) ≤ E1 (real x)
    · refine side_of (err hz big) ((mul_le_mul_of_nonneg_right ?_ F0).trans_lt far)
      rw [eT]; gcongr
    · right
      have big := not_le.mp big
      -- the midpoint is above the lower end of the range of values
      have c : (z.1:ℝ) ≤ cut i := by
        rw [ez, cu, div_le_div_iff₀ (by norm_num) (by positivity), pow_succ, pow_add]
        have a : (p.1:ℝ)*2^u.P.g ≤ u.a.M*64 := by exact_mod_cast z1
        have b : (u.a.M:ℝ)*2^u.P.r ≤ s := by exact_mod_cast n1
        have R0 : (0:ℝ) < 2^u.P.r := by positivity
        calc (p.1:ℝ)*(2^u.P.g*2^u.P.r*2) = (p.1*2^u.P.g)*2^u.P.r*2 := by ring
          _ ≤ (u.a.M*64)*2^u.P.r*2 := by gcongr
          _ = (u.a.M*2^u.P.r)*128 := by ring
          _ ≤ s*128 := by gcongr
          _ ≤ (2*(s:ℝ)+1)*64 := by linarith
      constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith

/-! ### At 100 and above -/

theorem far_rounds {X : ℝ} (h : 100 ≤ X) : Nearest (E1 X) 0x00000000#32 := by
  refine nearest_zero ?_
  have X0 : 0 < X := by linarith
  refine (le_exp X0).trans ?_
  obtain ⟨r, hr, e⟩ := exp_100
  have e := abs_le.mp e
  have r1 : 1.1*2^144 ≤ r := by rw [hr]; norm_num
  have big : (2:ℝ)^144 ≤ exp 100 := by
    norm_num at e r1 ⊢; linarith [e.1]
  have m : exp (-X) ≤ exp (-100) := exp_le_exp.mpr (by linarith)
  have a : exp (-100) ≤ 1/2^144 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) big
  calc exp (-X)/X ≤ 1/2^144/100 := by gcongr; exact m.trans a
    _ ≤ 1/2^150 := by norm_num

end AsIfReal.E1
