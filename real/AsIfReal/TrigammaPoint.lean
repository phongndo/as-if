import AsIfReal.DigammaTile
import AsIfReal.LogNormPdf
import AsIfReal.TrigammaPlane
import AsIfReal.TrigammaNeg
import AsIf.MathCore.TrigammaPoint

/-! The results of the checked inputs below 0 are correctly rounded. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Trigamma AsIfReal.Stirling
open AsIf.Sweep (forceNat_eq)
open AsIf.BesselJ.Run (Is wordK_sound)
open AsIf.Digamma (Marks Tree word listed)
open AsIfReal.Digamma (Lands)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {p : ℤ} {w x : W} {y : ℝ}

theorem lands_sound {P : ℕ} {a : Model} (h : lands P p a = true) (n : Near P a 0 y) (hw : Is w p) : Rounds y w := by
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

/-- A listed input is hard, or it has a mark. -/
theorem listed_cases {cuts : Marks} {hard : List ℕ} {i : ℕ} (h : i ∈ listed hard cuts) : i ∈ hard ∨ ∃ ex ∈ cuts, ∃ t ∈ ex.2, t.1 = i := by
  unfold listed at h
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · obtain ⟨ex, he, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, e⟩ := List.mem_map.mp h
    exact .inr ⟨ex, he, t, ht, e⟩

/-- `1/r^2 + 1/(1-r)^2`. -/
noncomputable def polesOf (r : ℝ) : ℝ := 1/r^2 + 1/(1-r)^2

/-- The rest of `(π/sin (π*r))^2`. -/
noncomputable def bulkOf (r : ℝ) : ℝ := trigamma (1+r) + trigamma (2-r)

theorem csc_neg (r : ℝ) : csc (-r) = csc r := by unfold csc; rw [mul_neg, Real.sin_neg, neg_sq]

theorem csc_split {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : csc r = polesOf r + bulkOf r := by
  have ni : ∀ n : ℤ, -r ≠ n := by
    intro n e
    have a : (n:ℝ) < 0 := by linarith
    have b : (-1:ℝ) < n := by linarith
    have a : n < 0 := by exact_mod_cast a
    have b : -1 < n := by exact_mod_cast b
    omega
  have a := trigamma_reflect ni (by linarith)
  have b := trigamma_low (x := -r) (by linarith) (by linarith)
  have c := trigamma_add_one (x := 1 + -r) (by linarith)
  have d : csc r = trigamma (-r) + trigamma (1 - -r) := by rw [← csc_neg]; unfold csc; linarith
  rw [d, b, c, show 1 - -r = 1 + r by ring, show 1 + -r + 1 = 2 - r by ring, show 1 + -r = 1 - r by ring, neg_sq]
  unfold polesOf bulkOf; ring

/-- **The function below 0**, at `-(m+r)`. -/
theorem trigamma_split (m : ℕ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    trigamma (-(m+r)) = polesOf r + bulkOf r + -trigamma (1 + (m+r)) := by
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have ni : ∀ n : ℤ, -(m+r) ≠ n := by
    intro n e
    have a : ((n + m : ℤ):ℝ) < 0 := by push_cast; linarith
    have b : (-1:ℝ) < ((n + m : ℤ):ℝ) := by push_cast; linarith
    have a : n + m < 0 := by exact_mod_cast a
    have b : -1 < n + m := by exact_mod_cast b
    omega
  have a := trigamma_reflect ni (by linarith)
  have e : csc (-(m+r)) = csc r := by
    rw [show -(m+r) = -r + ((-(m:ℤ) : ℤ) : ℝ) by push_cast; ring, csc_int, csc_neg]
  rw [← csc_split r0 r1, ← e, a, show 1 - -(m+r) = 1 + (m+r) by ring]
  unfold csc; ring

theorem c149 : ((2^149 : ℕ):ℝ) = 2^149 := by rw [Nat.cast_pow, Nat.cast_ofNat]

theorem negTest_sound (h : negTest x p = true) (hp : Is w p) : Rounds (trigamma (real x)) w := by
  unfold negTest at h
  rw [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (-val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, h⟩ := h
  have T : (0:ℝ) < 2^149 := by positivity
  have N0 : 0 < 2^149 := Nat.pow_pos (by decide)
  have rx : real x = -(A/2^149) := by
    have : val x = -((A:ℕ):ℤ) := by omega
    unfold real; rw [this]; push_cast; ring
  have at0 (B : ℕ) : ((B:ℝ) + ((0:ℕ):ℤ)*0)/((2^149 : ℕ):ℝ) = B/2^149 := by rw [mul_zero, add_zero, c149]
  have z1 : |(0:ℝ)| ≤ 1 := by norm_num
  cases c : Nat.blt A (2^149) <;> rw [c] at h
  · rw [Bool.cond_false, forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨R0, h⟩ := h
    obtain ⟨a, h, na⟩ := poles_models N0 R0 h
    obtain ⟨b, h, nb⟩ := bulk_models N0 R0 h
    obtain ⟨d, h, nd⟩ := slow_models N0 A0 h
    rw [addF_eq, addF_eq] at h
    have s := ((na 0 z1).add (nb 0 z1)).add (nd 0 z1)
    dsimp only at s
    rw [at0, at0] at s
    refine lands_sound h ?_ hp
    have R1 : A % 2^149 < 2^149 := Nat.mod_lt _ N0
    have e : (A:ℝ)/2^149 = (A/2^149 : ℕ) + ((A % 2^149 : ℕ):ℝ)/2^149 := by
      have d := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod A (2^149))
      rw [Nat.cast_add, Nat.cast_mul, c149] at d
      rw [div_eq_iff T.ne', add_mul, div_mul_cancel₀ _ T.ne', mul_comm]; exact d.symm
    have := trigamma_split (A/2^149) (r := ((A % 2^149 : ℕ):ℝ)/2^149) (by have : (0:ℝ) < (A % 2^149 : ℕ) := by exact_mod_cast R0
                                                                          positivity)
      (by rw [div_lt_one T, ← c149]; exact_mod_cast R1)
    rw [← e] at this
    rw [rx, this]
    exact s
  · rw [Bool.cond_true] at h
    obtain ⟨a, h, na⟩ := below_models N0 A0 h
    have s := na 0 z1
    dsimp only at s
    rw [at0, ← rx] at s
    exact lands_sound h s hp

theorem posTest_sound (h : posTest x p = true) (hp : Is w p) : Rounds (trigamma (real x)) w := by
  unfold posTest at h
  rw [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, h⟩ := h
  have rx : real x = A/2^149 := by
    have : val x = ((A:ℕ):ℤ) := by omega
    unfold real; rw [this]; push_cast; rfl
  obtain ⟨a, h, na⟩ := above_models (Nat.pow_pos (by decide)) A0 h
  have s := na 0 (by norm_num)
  dsimp only at s
  rw [mul_zero, add_zero, c149, ← rx] at s
  exact lands_sound h s hp

variable {neg : Bool} {b o i : ℕ} {cuts : Marks} {ex : List (ℕ × Tree) × List (ℕ × ℕ × ℕ)} {t : ℕ × ℕ × ℕ}

theorem codes_sound (h : codes neg b o cuts = true) (he : ex ∈ cuts) (ht : t ∈ ex.2) (hx : x = word neg b (t.1 - o))
    (l : Lands y t.2.1) : Rounds y (codeOf neg x) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h ex he) t ht
  rw [forceWord_eq, ← hx] at g
  obtain ⟨p, hp, g⟩ := runK_sound g
  exact code_right l g hp

theorem hardAll_sound {l : List ℕ} (h : hardAll neg b o l = true) (hi : i ∈ l) (hx : x = word neg b (i - o)) :
    x ∈ hardWords ∨ Rounds (trigamma (real x)) (codeOf neg x) := by
  have h := List.all_eq_true.mp h i hi
  rw [forceWord_eq, ← hx, Bool.or_eq_true] at h
  refine h.imp isHard_mem fun h => ?_
  obtain ⟨p, hp, h⟩ := runK_sound h
  cases neg
  · exact posTest_sound h hp
  · exact negTest_sound h hp

/-- The entries of the table are right. -/
theorem hard_right (h : x ∈ hardWords) : Rounds (trigamma (real x)) (as_if_trigammaf_cr x) := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  rw [lookup_hit l hl]
  have t := List.all_eq_true.mp table_right l hl
  simp only [forceWord_eq] at t
  obtain ⟨_, i, t⟩ := wordK_sound t
  cases c : decide (val (at1 l 0#32) < 0) <;> rw [c] at t
  · exact posTest_sound t i
  · exact negTest_sound t i

end AsIfReal.Trigamma
