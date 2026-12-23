import AsIfReal.E1eLow
import AsIfReal.E1eTail
import AsIfReal.E1eStart

/-!
From the runs to correct rounding of `as_if_e1ef_cr`. No rounding midpoint lies between `e^x*E_1(x)` and the number that
the last operation rounds, unless the input is listed with its result.
-/

namespace AsIfReal.E1e
open AsIf AsIf.E1 AsIf.E1e AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign AsIfReal.E1 Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The word with the significand `n` and the last place `2^w/2^q`. -/
theorem word_place {q w n : ℕ} (q1 : q + 1 ≤ 149 + w) (n1 : 2^23 ≤ n) (n2 : n < 2^24)
    (top : (149+w-q)*2^23 + n < 0x7f800000) : real (BitVec.ofNat 32 ((149+w-q)*2^23 + n)) = (n:ℝ)*2^w/2^q := by
  rw [real_word (by omega), value_fields (by omega), show ((149+w-q)*2^23 + n)/2^23 - 1 = 149+w-q by omega,
    show 2^23 + ((149+w-q)*2^23 + n) % 2^23 = n by omega, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add]
  congr 2; omega

variable {ups : List Run} {backs : List Back}

theorem isLin_iff {k : Kind} : isLin k = true ↔ ∃ b, k = .lin b := by cases k <;> simp [isLin]

/-! ### From 5/4 to `2^37` -/

theorem up_rounds (facts : AsIf.E1e.Facts ups backs) {x : W} (h1 : 0x3fa00000 < x.toNat) (h2 : x.toNat < 0x52000000) :
    Nearest (G (real x)) (as_if_e1ef_cr x) := by
  have f := facts.up
  simp only [Bool.and_eq_true] at f
  obtain ⟨light, link, span⟩ := f
  have parts {u : Run} (hu : u ∈ ups) : isLin u.kind = true ∧ u.ok = true ∧ u.P.g + u.P.r + 1 ≤ 149 + u.P.w ∧
      ((∃ z ∈ gtZones, z.A*2^u.P.g ≤ u.b.X*2^u.P.w*64 ∧ u.a.X*2^u.P.w*64 ≤ z.B*2^u.P.g ∧ z.T ≤ u.P.T) ∨
        2^25*2^u.P.g ≤ u.b.X*2^u.P.w ∧ 5 ≤ u.P.T) ∧
      ∀ p ∈ u.list, u.b.X*2^u.P.r ≤ p.1 ∧ p.1 < u.a.X*2^u.P.r := by
    have := List.all_eq_true.mp light u hu
    simp only [lightRun, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.any_eq_true, List.all_eq_true, Nat.blt_eq] at this
    obtain ⟨a, b, c, -, e, g⟩ := this
    exact ⟨a, b, c, e, g⟩
  have fn {u : Run} (hu : u ∈ ups) : fnOf u.kind = G := by
    obtain ⟨b, e⟩ := isLin_iff.mp (parts hu).1
    rw [e]; rfl
  have start : ∀ u ∈ ups.head?, Run.starts u := by
    intro u hu
    have h := facts.upFirst
    rw [Option.mem_def] at hu
    rw [hu] at h
    simp only [Option.any_some, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨U, X, y, κ⟩ := h
    obtain ⟨b, e⟩ := isLin_iff.mp (parts (List.mem_of_head? hu)).1
    unfold Run.starts Good
    rw [e]
    dsimp only
    have pos : (u.a.X:ℝ)*2^u.P.w/2^u.P.g = 2^37 := by
      have X : (u.a.X:ℝ)*2^u.P.w = 2^37*2^u.P.g := by exact_mod_cast X
      rw [X]; field_simp
    rw [pos, U, y, κ]
    exact start_top
  have all := chain_sound (kinds := fun k => isLin k = true) (by
      intro a b ha hb
      obtain ⟨p, rfl⟩ := isLin_iff.mp ha
      obtain ⟨q, rfl⟩ := isLin_iff.mp hb
      exact ⟨rfl, by simp⟩) ups
    (fun u hu => ⟨(parts hu).1, (parts hu).2.1, fun e => (by have := (parts hu).1; rw [e] at this; simp [isLin] at this),
      facts.upSweep u hu⟩) link start
  -- the numbers of a run
  have range {u : Run} (hu : u ∈ ups) : 2^23 ≤ u.b.X*2^u.P.r ∧ u.a.X*2^u.P.r ≤ 2^24 := by
    have := (parts hu).2.1
    simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq] at this
    exact this.2.2.2.2
  have place {u : Run} (hu : u ∈ ups) {n : ℕ} (n1 : u.b.X*2^u.P.r ≤ n) (n2 : n < u.a.X*2^u.P.r) (e : u.base + n = x.toNat) :
      real x = Run.at u n := by
    have r := range hu
    have base : u.base = (149 + u.P.w - (u.P.g+u.P.r))*2^23 := rfl
    have w := word_place (parts hu).2.2.1 (n := n) (by omega) (by omega) (by rw [← base, e]; omega)
    rw [← base, e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
    exact w
  by_cases l : ∃ u ∈ ups, ∃ p ∈ u.list, u.base + p.1 = x.toNat
  · obtain ⟨u, hu, p, hp, e⟩ := l
    obtain ⟨n1, n2⟩ := (parts hu).2.2.2.2 p hp
    rcases all u hu p.1 n1 n2 with ⟨w, m, near⟩ | ⟨no, -⟩
    · have pt := List.all_eq_true.mp (facts.upPoints u hu) _ m
      dsimp only at pt
      rw [Nat.beq_eq, e, BitVec.ofNat_toNat, BitVec.setWidth_eq] at pt
      rw [fn hu, ← place hu n1 n2 e] at near
      rwa [← pt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at near
    · exact absurd (List.mem_map_of_mem hp) no
  push Not at l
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
  have G0 : (0:ℝ) < 2^u.P.g := by positivity
  have R0 : (0:ℝ) < 2^u.P.r := by positivity
  have W0 : (0:ℝ) < 2^u.P.w := by positivity
  have val : real x*(2^u.P.g*2^u.P.r) = n*2^u.P.w := by
    rw [pl]; unfold Run.at; rw [pow_add]; field_simp
  have fin : x.toNat < 0x7f800000 := by omega
  have fx : finite x := finite_code fin
  have b1 : (u.b.X:ℝ)*2^u.P.w ≤ real x*2^u.P.g := by
    have b : (u.b.X:ℝ)*2^u.P.r ≤ n := by exact_mod_cast n1
    have b := mul_le_mul_of_nonneg_right b W0.le
    rw [← val] at b
    exact le_of_mul_le_mul_right (by linarith) R0
  have b2 : real x*2^u.P.g < u.a.X*2^u.P.w := by
    have b : (n:ℝ) < u.a.X*2^u.P.r := by exact_mod_cast n2
    have b := mul_lt_mul_of_pos_right b W0
    rw [← val] at b
    exact lt_of_mul_lt_mul_right (by linarith) R0.le
  have x0 : 0 < real x := by
    rw [pl]; unfold Run.at
    have := (range hu).1
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  have p : 0 < G (real x) := G_pos x0
  have edge : real (BitVec.ofNat 32 0x4c000000) = 2^25 := by
    rw [real_word (by norm_num), show value F.n 0x4c000000 = 2^174 by decide +kernel]; push_cast; norm_num
  rw [fn hu, ← pl] at far
  rcases (parts hu).2.2.2.1 with ⟨z, hz, zA, zB, zT⟩ | ⟨zA, zT⟩
  · -- the continued fraction
    have zA : (z.A:ℝ)*2^u.P.g ≤ u.b.X*2^u.P.w*64 := by exact_mod_cast zA
    have zB : (u.a.X:ℝ)*2^u.P.w*64 ≤ z.B*2^u.P.g := by exact_mod_cast zB
    have hA : (z.A:ℝ)/2^6 ≤ real x := by
      rw [div_le_iff₀ (by positivity)]
      refine le_of_mul_le_mul_right ?_ G0
      linarith
    have hB : real x < (z.B:ℝ)/2^6 := by
      rw [lt_div_iff₀ (by positivity)]
      refine lt_of_mul_lt_mul_right ?_ G0.le
      linarith
    have top : x.toNat < 0x4c000000 := by
      have B : z.B ≤ 2^31 := by
        have all : (gtZones.all fun g => Nat.ble g.B (2^31)) = true := by decide +kernel
        exact Nat.ble_eq.mp (List.all_eq_true.mp all z hz)
      refine (real_mono fin (y := BitVec.ofNat 32 0x4c000000) (by decide)).mp ?_
      rw [edge]
      refine hB.trans_le ?_
      have : (z.B:ℝ) ≤ 2^31 := by exact_mod_cast B
      rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    have soft : x ∉ AsIf.E1e.hardWords := by
      intro h
      have t := List.all_eq_true.mp facts.table x h
      rw [show Nat.ble x.toNat 0x3fa00000 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, cond_f, List.any_eq_true] at t
      obtain ⟨v, hv, t⟩ := t
      obtain ⟨p, hp, t⟩ := List.any_eq_true.mp t
      exact l v hv p hp (Nat.beq_eq.mp t)
    rw [AsIf.E1e.ordinary (by omega) top soft, show Nat.ble x.toNat 0x3fa00000 = false by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega, cond_f]
    obtain ⟨o, err⟩ := gt_zone hz fx hA hB
    have T20 : z.T ≤ 2^20 := by
      have all : (gtZones.all fun g => Nat.ble g.T (2^20)) = true := by decide +kernel
      exact Nat.ble_eq.mp (List.all_eq_true.mp all z hz)
    have V0 : 0 < dv (asif_e1e_gt_df x) := by
      have t : (z.T:ℝ)/2^52 ≤ 1/2 := by
        have : (z.T:ℝ) ≤ 2^20 := by exact_mod_cast T20
        rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
      have := abs_le.mp (err.trans (mul_le_mul_of_nonneg_right t p.le))
      linarith [this.1]
    refine nearest_same (pair_nearest o.hi o.lo V0) fun i => side_of err ((mul_le_mul_of_nonneg_right ?_ p.le).trans_lt (far i))
    gcongr
  · -- the integer test
    have big : 2^25 ≤ real x := by
      have zA : (2:ℝ)^25*2^u.P.g ≤ u.b.X*2^u.P.w := by exact_mod_cast zA
      exact le_of_mul_le_mul_right (zA.trans b1) G0
    have lo : 0x4c000000 ≤ x.toNat := by
      by_contra c
      have := (real_mono fin (y := BitVec.ofNat 32 0x4c000000) (by decide)).mpr (by
        change x.toNat < 0x4c000000; omega)
      rw [edge] at this
      linarith
    rw [AsIf.E1e.of_far lo fin, AsIf.E1e.far_tail (by omega)]
    refine tail_correct lo (by omega) (.inl fun i => (mul_le_mul_of_nonneg_right ?_ p.le).trans_lt (far i))
    have : (5:ℝ) ≤ u.P.T := by exact_mod_cast zT
    gcongr

/-! ### Up to 5/4 -/

/-- `G` at the ends of the range. -/
theorem G_range {X : ℝ} (x0 : 1/2^149 ≤ X) (x1 : X ≤ 5/4) : 0.504 ≤ G X ∧ G X ≤ 102.9 := by
  have p : (0:ℝ) < 1/2^149 := by positivity
  constructor
  · refine le_trans ?_ (G_mono (p.trans_le x0) x1)
    have a := (low_range (X := 5/4) (by norm_num) le_rfl).1
    have b := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num)
    have c := exp_one_gt_d9
    have e : exp (5/4) = exp 1*exp (1/4) := by rw [← exp_add]; norm_num
    have d : 3.48 ≤ exp (5/4) := by
      rw [e]
      calc (3.48:ℝ) ≤ 2.7182818283*(1 + 1/4 + (1/4)^2/2) := by norm_num
        _ ≤ _ := mul_le_mul c.le b (by norm_num) (exp_pos 1).le
    unfold G
    calc (0.504:ℝ) ≤ 3.48*0.145 := by norm_num
      _ ≤ _ := mul_le_mul d a (by norm_num) (exp_pos _).le
  · refine (G_mono p x0).trans ?_
    have a := (low_range (X := 1/2^149) le_rfl (by norm_num)).2
    have a0 := (low_range (X := 1/2^149) le_rfl (by norm_num)).1
    have b : exp (1/2^149) ≤ 1.0001 := (exp_small (by norm_num)).trans (by norm_num)
    unfold G
    calc _ ≤ 1.0001*102.8 := mul_le_mul b a (by linarith) (by norm_num)
      _ ≤ _ := by norm_num

theorem low_rounds (facts : AsIf.E1e.Facts ups backs) {x : W} (h1 : 0 < x.toNat) (h2 : x.toNat ≤ 0x3fa00000) :
    Nearest (G (real x)) (as_if_e1ef_cr x) := by
  have f := facts.back
  simp only [Bool.and_eq_true] at f
  obtain ⟨light, link, span⟩ := f
  have parts {u : Back} (hu : u ∈ backs) : u.own = false ∧ u.ok = true ∧
      (∃ z ∈ AsIf.E1e.lowZones, z.1*2^u.P.g ≤ u.a.M*64 ∧ z.2 ≤ u.P.T) ∧
      ∀ p ∈ u.list, u.a.M*2^u.P.r ≤ p.s ∧ p.s < u.b.M*2^u.P.r := by
    have := List.all_eq_true.mp light u hu
    simp only [lightBack, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, List.any_eq_true, List.all_eq_true, Nat.blt_eq] at this
    exact this
  have start : ∀ u ∈ backs.head?, Back.starts G u := by
    intro u hu
    have h := facts.backFirst
    rw [Option.mem_def] at hu
    rw [hu] at h
    simp only [Option.any_some, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨U, g, M, X, κ, η⟩ := h
    have m : u ∈ backs := List.mem_of_head? hu
    unfold Back.starts
    rw [(parts m).1, U, g, M, X, κ, η]
    exact start_half _
  have all := chain_back (k := fun x => 1 - x*G x) (.inr ⟨rfl, rfl, rfl⟩) backs
    (fun u hu => ⟨(parts hu).1, (parts hu).2.1, facts.backSweep u hu⟩) link start
  have fin : x.toNat < 0x7f800000 := by omega
  have fx : finite x := finite_code fin
  have rx := real_code fin
  have xlo : 1/2^149 ≤ real x := by
    rw [rx]
    have : value F.n 0 < value F.n x.toNat := value_strict h1
    have : (1:ℝ) ≤ value F.n x.toNat := by exact_mod_cast (show 1 ≤ value F.n x.toNat by omega)
    gcongr
  have x0 : 0 < real x := lt_of_lt_of_le (by positivity) xlo
  have xhi : real x ≤ 5/4 := by
    have : value F.n x.toNat ≤ value F.n 0x3fa00000 := value_le.mpr h2
    rw [show value F.n 0x3fa00000 = 5*2^147 by decide +kernel] at this
    have : (value F.n x.toNat : ℝ) ≤ 5*2^147 := by exact_mod_cast this
    rw [rx, div_le_iff₀ (by positivity)]
    refine this.trans (by norm_num)
  obtain ⟨F1, F2⟩ := low_range xlo xhi
  obtain ⟨G1, G2⟩ := G_range xlo xhi
  by_cases l : ∃ u ∈ backs, ∃ p ∈ u.list, p.x = x.toNat
  · obtain ⟨u, hu, p, hp, e⟩ := l
    obtain ⟨n1, n2⟩ := (parts hu).2.2.2 p hp
    rcases all u hu p.s n1 n2 x h1 fin with ⟨c, hc, cx, near⟩ | ⟨-, no⟩
    · have pt := List.all_eq_true.mp (facts.backPoints u hu) _ hc
      rw [show Nat.beq c.x 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, cond_f, Nat.beq_eq, cx,
        BitVec.ofNat_toNat, BitVec.setWidth_eq] at pt
      rwa [← pt, BitVec.ofNat_toNat, BitVec.setWidth_eq] at near
    · exact absurd e (no p hp rfl)
  push Not at l
  have soft : x ∉ AsIf.E1e.hardWords := by
    intro h
    have t := List.all_eq_true.mp facts.table x h
    rw [Nat.ble_eq.mpr h2, cond_t, List.any_eq_true] at t
    obtain ⟨v, hv, t⟩ := t
    obtain ⟨p, hp, t⟩ := List.any_eq_true.mp t
    exact l v hv p hp (Nat.beq_eq.mp t)
  rw [AsIf.E1e.ordinary h1 (by omega) soft, Nat.ble_eq.mpr h2, cond_t]
  have small : real (BitVec.ofNat 32 0x32800000) = 1/2^26 := by
    rw [real_word (by norm_num), show value F.n 0x32800000 = 2^123 by decide +kernel]
    norm_num
  obtain ⟨o, e1, e2⟩ := le_near h1 h2 x0 xhi
    (fun h => by rw [← small]; exact (real_mono fin (by decide)).mpr h)
    (fun h => by
      rw [← small]; by_contra c
      exact h ((real_mono fin (by decide)).mp (not_le.mp c)))
  -- the number that is rounded, with the tolerance of a range of results
  have rounded {z : ℕ × ℕ} (hz : z ∈ AsIf.E1e.lowZones) (lo : (z.1:ℝ)/64*(1-1/2^20) ≤ G (real x)) :
      ∃ V, Nearest V (AsIf.E1e.low x) ∧ |V - G (real x)| ≤ (z.2:ℝ)/2^52*G (real x) := by
    obtain ⟨k, T, k7, T20, xk, err, le⟩ := low_zone x0 xhi e1 e2 hz lo F1
    obtain ⟨V, near, e⟩ := low_near fx x0 k7 xk o T20 F1 F2 err
    refine ⟨V, near, e.trans ?_⟩
    have : ((T + 384 + 80*2^k : ℕ) : ℝ) ≤ z.2 := by exact_mod_cast le
    have G0 : 0 ≤ G (real x) := by linarith
    gcongr
  have G0 : 0 ≤ G (real x) := by linarith
  -- every cut has the same side, for the range in which it lies
  have sides (i : ℕ) : ∃ V, Nearest V (AsIf.E1e.low x) ∧ ((cut i < V ∧ cut i < G (real x)) ∨ (V < cut i ∧ G (real x) < cut i)) := by
    obtain ⟨V, near, rough⟩ := rounded (z := (32, 12224)) (by simp [AsIf.E1e.lowZones]) (by push_cast; norm_num at G1 ⊢; linarith)
    have rough : |V - G (real x)| ≤ 1/2^38*G (real x) := rough.trans (mul_le_mul_of_nonneg_right (by norm_num) G0)
    have ro := abs_le.mp rough
    by_cases i1 : i < 0x3f000000
    · refine ⟨V, near, .inl ?_⟩
      have c : cut i ≤ 1/2 := by
        refine (cut_mono (show i ≤ 0x3effffff by omega)).trans ?_
        unfold cut
        rw [show mid 0x3effffff = 33554431*2^124 by decide +kernel]; norm_num
      constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith
    by_cases i2 : 0x42ce0000 ≤ i
    · refine ⟨V, near, .inr ?_⟩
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
    obtain ⟨z, hz, z1, z2⟩ := (parts hu).2.2.1
    by_cases big : (z.1:ℝ)/64*(1-1/2^20) ≤ G (real x)
    · obtain ⟨V, near, err⟩ := rounded hz big
      refine ⟨V, near, side_of err ((mul_le_mul_of_nonneg_right ?_ G0).trans_lt far)⟩
      gcongr
    · refine ⟨V, near, .inr ?_⟩
      have big := not_le.mp big
      have c : (z.1:ℝ)/64 ≤ cut i := by
        rw [cu, div_le_div_iff₀ (by norm_num) (by positivity), pow_succ, pow_add]
        have a : (z.1:ℝ)*2^u.P.g ≤ u.a.M*64 := by exact_mod_cast z1
        have b : (u.a.M:ℝ)*2^u.P.r ≤ s := by exact_mod_cast n1
        have R0 : (0:ℝ) < 2^u.P.r := by positivity
        calc (z.1:ℝ)*(2^u.P.g*2^u.P.r*2) = (z.1*2^u.P.g)*2^u.P.r*2 := by ring
          _ ≤ (u.a.M*64)*2^u.P.r*2 := by gcongr
          _ = (u.a.M*2^u.P.r)*128 := by ring
          _ ≤ s*128 := by gcongr
          _ ≤ (2*(s:ℝ)+1)*64 := by linarith
      generalize (z.1:ℝ)/64 = q at *
      constructor <;> norm_num [-abs_nonneg, -abs_pos] at * <;> linarith
  -- so the result is the nearest word
  obtain ⟨V, near, -⟩ := sides 0
  refine ⟨near.1, fun i hi => ?_⟩
  obtain ⟨V, near, s⟩ := sides i
  refine (near.2 i hi).trans ?_
  rcases s with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c) <;> exfalso <;> linarith [c]

end AsIfReal.E1e
