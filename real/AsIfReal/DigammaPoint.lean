import AsIfReal.DigammaTile
import AsIfReal.LogNormPdf
import AsIf.MathCore.DigammaPoint

/-! The results of the checked inputs are correctly rounded. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Digamma AsIfReal.Stirling
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselJ.Run (Is wordK_sound)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {P : ℕ} {p : ℤ} {a L : Model} {w x : W} {y : ℝ}

theorem lands_sound (h : lands P p a = true) (n : Near P a 0 y) (hw : Is w p) : Rounds y w := by
  unfold lands at h
  simp only [forceNat_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq] at h
  generalize Nat.add _ _ = c at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have cw : w.toNat % 2^31 = c := value_inj (by rw [h3, ← hw.eq]; exact ((val_code w).1).symm)
  have T : (0:ℝ) < 2^P := by positivity
  -- The magnitude.
  have key {t : ℝ} {b : Model} (n : Near P b 0 t) (h4 : ((mid (c-1) * 2^P : ℕ) : ℤ) < b.lo*2^150) (h5 : b.hi*2^150 < mid c * 2^P)
      {u : W} (hu : u.toNat = c) : 0 < t ∧ Nearest t u := by
    have l := n.lower (by norm_num)
    have r := n.upper (by norm_num)
    have h4 : (mid (c-1) : ℝ) * 2^P < b.lo*2^150 := by exact_mod_cast h4
    have h5 : (b.hi:ℝ)*2^150 < mid c * 2^P := by exact_mod_cast h5
    have l2 : cut (c-1) < t := by
      unfold cut; rw [div_lt_iff₀ (by positivity)]
      refine lt_of_mul_lt_mul_right ?_ T.le
      calc _ < b.lo*(2:ℝ)^150 := h4
        _ ≤ t*2^P*2^150 := by gcongr
        _ = _ := by ring
    have r2 : t < cut c := by
      unfold cut; rw [lt_div_iff₀ (by positivity)]
      refine lt_of_mul_lt_mul_right ?_ T.le
      calc t*2^150*2^P = t*2^P*2^150 := by ring
        _ ≤ b.hi*(2:ℝ)^150 := by gcongr
        _ < _ := h5
    refine ⟨lt_of_le_of_lt (by unfold cut; positivity) l2, AsIfReal.LogNormPdf.nearest_of_cuts (by omega) (by omega) ?_ ?_⟩
    · rw [hu]; exact l2
    · rw [hu]; exact r2
  have v0 : p.natAbs ≠ 0 := by
    rw [← h3]; intro z
    have := value_inj (i := c) (j := 0) (z.trans (by decide +kernel))
    omega
  have sg := (val_code w).2
  have zero : Near P (⟨[], 0⟩ : Model) 0 0 := by unfold Near; simp [ev]
  by_cases neg : p < 0
  · rw [decide_eq_true neg, Bool.cond_true] at h4 h5
    have m := zero.axpy (-1) n
    rw [show (0:ℝ) + ((-1:ℤ):ℝ)*y = -y by push_cast; ring] at m
    have s : 2^31 ≤ w.toNat := by
      by_contra k
      have := sg.1 (by omega)
      rw [hw.eq] at this; omega
    obtain ⟨y0, N⟩ := key (u := w &&& 0x7fffffff#32) m h4 h5 (by rw [mag_eq]; exact cw)
    exact .inr ⟨by linarith, s, N⟩
  · rw [decide_eq_false neg, Bool.cond_false] at h4 h5
    have m := zero.axpy 1 n
    rw [show (0:ℝ) + ((1:ℤ):ℝ)*y = y by push_cast; ring] at m
    have s : w.toNat < 2^31 := by
      by_contra k
      have := sg.2 (by omega)
      rw [hw.eq] at this; omega
    exact .inl (key m h4 h5 (by omega))

theorem psiP_sound (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) {A : ℕ} (A0 : 0 < A) {f : Model → Bool} (h : psiP P L A f = true) :
    ∃ a, Near P a 0 (digamma (A/2^149)) ∧ f a = true := by
  have N0 : 0 < 2^149 := Nat.pow_pos (by decide)
  unfold psiP at h
  have key {n e : ℕ} (h : (psiOk n e (2^149) 0 A && psiF (2^P) 1 L n e (2^149) 0 A f) = true) :
      ∃ a, Near P a 0 (digamma (A/2^149)) ∧ f a = true := by
    rw [Bool.and_eq_true, psiF_eq] at h
    have n := psi_near (v := 0) (K := 1) (by norm_num) hL N0 A0 h.1 (G := 0) (by norm_num)
    refine ⟨_, ?_, h.2⟩
    rw [Int.cast_zero, zero_mul, add_zero, Nat.cast_pow, Nat.cast_ofNat] at n
    exact n
  cases c : Nat.blt A (8*2^149) <;> rw [c] at h
  · rw [Bool.cond_false] at h
    cases d : Nat.blt A (40*2^149) <;> rw [d] at h
    · rw [Bool.cond_false, forceNat_eq] at h; exact key h
    · rw [Bool.cond_true] at h; exact key h
  · rw [Bool.cond_true] at h; exact key h

theorem posTest_sound (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) (h : posTest P L x p = true) (hp : Is w p) :
    Rounds (digamma (real x)) w := by
  unfold posTest at h
  rw [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, h⟩ := h
  have T : (2:ℝ)^149 ≠ 0 := by positivity
  have rx : real x = A/2^149 := by
    unfold real; rw [← Int.toNat_of_nonneg (show 0 ≤ val x by omega), ← hA]; rfl
  cases c : Nat.blt A (2^149) <;> rw [c] at h
  · rw [Bool.cond_false] at h
    obtain ⟨a, n, h⟩ := psiP_sound hL A0 h
    rw [rx]; exact lands_sound h n hp
  · rw [Bool.cond_true] at h
    obtain ⟨a, n, h⟩ := psiP_sound hL (by omega) h
    rw [recipF_eq, modelAxpyF_eq] at h
    have r := (recip_near (P := P) (K := 1) (N := 2^149) (H := 0) (v := 0) A0 (by simp) (by norm_num)).1
    have m := n.axpy (-1) r
    have Ap : (0:ℝ) < A := by exact_mod_cast A0
    have e : digamma (((2^149 + A : ℕ):ℝ)/2^149) + ((-1:ℤ):ℝ)*(((2^149 : ℕ):ℝ)/((A:ℝ) + ((0:ℤ):ℝ)*0)) = digamma (real x) := by
      rw [show (((2^149 + A : ℕ):ℝ)/2^149) = real x + 1 by rw [rx]; push_cast; field_simp; ring,
        digamma_add_one (not_pole (by rw [rx]; positivity)), rx]
      push_cast; field_simp; ring
    rw [e] at m
    exact lands_sound h m hp

theorem negTest_sound (hL : ∀ t, |t| ≤ 1 → Near P L t (Real.log 2)) (h : negTest P L x p = true) (hp : Is w p) :
    Rounds (digamma (real x)) w := by
  unfold negTest at h
  rw [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (-val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, h⟩ := h
  have T : (0:ℝ) < 2^149 := by positivity
  have c149 : ((2^149 : ℕ):ℝ) = 2^149 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have Ap : (0:ℝ) < A := by exact_mod_cast A0
  have rx : real x = -(A/2^149) := by
    have : val x = -((A:ℕ):ℤ) := by omega
    unfold real; rw [this]; push_cast; ring
  cases c : Nat.blt A (2^149) <;> rw [c] at h
  · rw [Bool.cond_false, forceNat_eq, Bool.and_eq_true, turnF_eq] at h
    obtain ⟨ok, h⟩ := h
    obtain ⟨a, n, h⟩ := psiP_sound hL (by omega) h
    rw [addF_eq] at h
    obtain ⟨r0, r1, t⟩ := turn_near (P := P) (K := 1) (v := 0) (by norm_num) hL ok
    have e2 : (A:ℝ)/2^149 = (A/2^149 : ℕ) + ((A % 2^149 : ℕ) + (((0:ℕ):ℤ):ℝ)*0)/((2^149 : ℕ):ℝ) := by
      have d := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod A (2^149))
      rw [Nat.cast_add, Nat.cast_mul, c149] at d
      rw [mul_zero, add_zero, c149, div_eq_iff T.ne', add_mul, div_mul_cancel₀ _ T.ne', mul_comm]; exact d.symm
    have ni : ∀ k : ℤ, (A:ℝ)/2^149 ≠ k := by
      intro k hk
      refine not_int r0 r1 (k - (A/2^149 : ℕ)) ?_
      rw [e2] at hk; rw [Int.cast_sub, Int.cast_natCast (A/2^149)]; exact eq_sub_of_add_eq' hk
    have tt := turn_add ((((A % 2^149 : ℕ):ℝ) + (((0:ℕ):ℤ):ℝ)*0)/((2^149 : ℕ):ℝ)) (A/2^149)
    rw [← e2] at tt
    rw [← tt] at t
    have s := t.add n
    rw [show ((2^149 + A : ℕ):ℝ)/2^149 = 1 + A/2^149 by rw [Nat.cast_add, c149, add_div, div_self T.ne'], add_comm (turn _), ← digamma_left ni, ← rx] at s
    exact lands_sound h s hp
  · have lt := Nat.blt_eq.mp c
    rw [Bool.cond_true, polesF_eq] at h
    obtain ⟨a, n, h⟩ := psiP_sound hL (by omega) h
    rw [addF_eq] at h
    have q := poles_near (P := P) (K := 1) (N := 2^149) (R := A) (H := 0) (v := 0) (by norm_num) (by omega) (by omega) A0 lt
    have s := q.add n
    have l1 : (A:ℝ)/2^149 < 1 := by rw [div_lt_one T]; exact_mod_cast lt
    have e : 1/(((A:ℝ) + (((0:ℕ):ℤ):ℝ)*0)/((2^149 : ℕ):ℝ)) - 1/(1 - ((A:ℝ) + (((0:ℕ):ℤ):ℝ)*0)/((2^149 : ℕ):ℝ)) +
        digamma (((2*2^149 - A : ℕ):ℝ)/2^149) = digamma (real x) := by
      rw [rx, digamma_first (by positivity) l1]
      rw [mul_zero, add_zero, c149, Nat.cast_sub (by omega), Nat.cast_mul, c149, Nat.cast_ofNat, sub_div, mul_div_assoc, div_self T.ne', mul_one]
    rw [e] at s
    exact lands_sound h s hp

/-- The code has the result `w`, and the value rounds to `w`. -/
theorem code_right {n : ℕ} (l : Lands y n) (c : codeIs n p = true) (hw : Is w p) : Rounds y w := by
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := l
  unfold codeIs at c
  rw [Bool.and_eq_true, Nat.beq_eq] at c
  obtain ⟨c1, c2⟩ := c
  have cw : w.toNat % 2^31 = n % 2147483648 := value_inj (by rw [← c1, ← hw.eq]; exact ((val_code w).1).symm)
  have sg := (val_code w).2
  by_cases s : 2147483648 ≤ n
  · rw [Nat.ble_eq.mpr s, Bool.cond_true, decide_eq_true_eq] at c2
    obtain ⟨a, b⟩ := l4 s
    have s' : 2^31 ≤ w.toNat := by
      by_contra k
      have := sg.1 (by omega)
      rw [hw.eq] at this; omega
    have m : (w &&& 0x7fffffff#32).toNat = n % 2147483648 := by rw [mag_eq]; exact cw
    refine .inr ⟨by have : 0 ≤ cut (n % 2147483648 - 1) := by unfold cut; positivity
                    linarith, s', AsIfReal.LogNormPdf.nearest_of_cuts (by omega) (by omega) ?_ ?_⟩
    · rw [m]; exact a
    · rw [m]; exact b
  · rw [show Nat.ble 2147483648 n = false from Bool.eq_false_iff.mpr fun c => by rw [Nat.ble_eq] at c; omega, Bool.cond_false, decide_eq_true_eq] at c2
    obtain ⟨a, b⟩ := l3 (by omega)
    have s' : w.toNat < 2^31 := by
      by_contra k
      have := sg.2 (by omega)
      rw [hw.eq] at this; omega
    have m : w.toNat = n % 2147483648 := by rw [← cw, Nat.mod_eq_of_lt s']
    refine .inl ⟨lt_of_le_of_lt (by unfold cut; positivity) a, AsIfReal.LogNormPdf.nearest_of_cuts (by omega) (by omega) ?_ ?_⟩
    · rw [m]; exact a
    · rw [m]; exact b

variable {b o : ℕ} {cuts : Marks} {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ}

theorem codes_pos (h : codes false b o cuts = true) (he : ex ∈ cuts) (ht : t ∈ ex.2) (hx : x = word false b (t.1 - o))
    (l : Lands y t.2.1) : Rounds y (fadd (asif_digamma_pos_df ⟨x, 0#32⟩).hi (asif_digamma_pos_df ⟨x, 0#32⟩).lo) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h ex he) t ht
  rw [forceWord_eq, Bool.cond_false, ← hx] at g
  obtain ⟨p, hp, g⟩ := posK_sound g
  exact code_right l g hp

theorem codes_neg (h : codes true b o cuts = true) (he : ex ∈ cuts) (ht : t ∈ ex.2) (hx : x = word true b (t.1 - o))
    (l : Lands y t.2.1) : Rounds y (fadd (AsIf.Digamma.left x).hi (AsIf.Digamma.left x).lo) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h ex he) t ht
  rw [forceWord_eq, Bool.cond_true, ← hx] at g
  obtain ⟨p, hp, g⟩ := leftK_sound g
  exact code_right l g hp

theorem hardAll_pos {l : List ℕ} (h : hardAll false b o l = true) {i : ℕ} (hi : i ∈ l) (hx : x = word false b (i - o)) :
    x ∈ hardWords ∨ Rounds (digamma (real x)) (fadd (asif_digamma_pos_df ⟨x, 0#32⟩).hi (asif_digamma_pos_df ⟨x, 0#32⟩).lo) := by
  unfold hardAll withLog at h
  rw [ratioF_eq, List.all_eq_true] at h
  have h := h i hi
  rw [forceWord_eq, Bool.cond_false, ← hx, Bool.or_eq_true] at h
  refine h.imp isHard_mem fun h => ?_
  obtain ⟨p, hp, h⟩ := posK_sound h
  exact posTest_sound log_two h hp

theorem hardAll_neg {l : List ℕ} (h : hardAll true b o l = true) {i : ℕ} (hi : i ∈ l) (hx : x = word true b (i - o)) :
    x ∈ hardWords ∨ Rounds (digamma (real x)) (fadd (AsIf.Digamma.left x).hi (AsIf.Digamma.left x).lo) := by
  unfold hardAll withLog at h
  rw [ratioF_eq, List.all_eq_true] at h
  have h := h i hi
  rw [forceWord_eq, Bool.cond_true, ← hx, Bool.or_eq_true] at h
  refine h.imp isHard_mem fun h => ?_
  obtain ⟨p, hp, h⟩ := leftK_sound h
  exact negTest_sound log_two h hp

theorem logAll_sound {l : List ℕ} (h : logAll b l = true) {i : ℕ} (hi : i ∈ l) (hx : x = word false b i) :
    x ∈ hardWords ∨ Rounds (digamma (real x)) (as_if_logf_cr x) := by
  unfold logAll withLog at h
  rw [ratioF_eq, List.all_eq_true] at h
  have h := h i hi
  rw [forceWord_eq, forceWord_eq, ← hx, Bool.or_eq_true] at h
  refine h.imp isHard_mem fun h => ?_
  obtain ⟨p, hp, h⟩ := wordK_sound h
  exact posTest_sound log_two h hp

/-- A listed input is hard, or it has a mark. -/
theorem listed_cases {hard : List ℕ} {i : ℕ} (h : i ∈ listed hard cuts) : i ∈ hard ∨ ∃ ex ∈ cuts, ∃ t ∈ ex.2, t.1 = i := by
  unfold listed at h
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · obtain ⟨ex, he, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    exact .inr ⟨ex, he, t, ht, e⟩

/-- The entries of the table are right. -/
theorem hard_right (h : x ∈ hardWords) : Rounds (digamma (real x)) (as_if_digammaf_cr x) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  rw [lookup_hit l hl]
  have t := table_right
  unfold withLog at t
  rw [ratioF_eq, List.all_eq_true] at t
  have t := t l hl
  simp only [forceWord_eq] at t
  obtain ⟨_, i, t⟩ := wordK_sound t
  cases c : decide (val (at1 l 0#32) < 0) <;> rw [c] at t
  · exact posTest_sound log_two t i
  · exact negTest_sound log_two t i

end AsIfReal.Digamma
