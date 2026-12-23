import AsIfReal.E1Gt
import AsIfReal.E1Big
import AsIf.MathCore.E1Zones
import AsIf.MathCore.E1Main

/-! The error of the branches above 5/4, for ranges of inputs. -/

namespace AsIfReal.E1
open AsIf AsIf.E1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIfReal.Softsign Real

set_option maxRecDepth 10000

/-- The row of an input. -/
theorem span_sound {A B T s : ℕ} {X : ℝ} : ∀ (l : List (ℕ × ℕ × ℕ)), spanOk A B T l = true →
    (∀ p ∈ l.head?, (p.1:ℝ)/2^s ≤ X) → (A:ℝ)/2^s ≤ X → X < (B:ℝ)/2^s →
    ∃ i, ∃ p ∈ l[i]?, ∃ q ∈ l[i+1]?, (p.1:ℝ)/2^s ≤ X ∧ X ≤ (q.1:ℝ)/2^s ∧ p.2.2 ≤ T := by
  have S0 : (0:ℝ) < 2^s := by positivity
  have le {a b : ℕ} (h1 : (a:ℝ)/2^s ≤ X) (h2 : X < (b:ℝ)/2^s) (h : b ≤ a) : False := by
    have : (b:ℝ)/2^s ≤ (a:ℝ)/2^s := by gcongr
    linarith
  intro l
  induction l with
  | nil => intro h; cases h
  | cons p l ih =>
    intro h hp hA hB
    have hp0 := hp p (by simp)
    cases l with
    | nil => simp only [spanOk, Nat.ble_eq] at h; exact (le hp0 hB h).elim
    | cons q l =>
      simp only [spanOk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
      obtain ⟨h, rest⟩ := h
      by_cases c : X < (q.1:ℝ)/2^s
      · refine ⟨0, p, by simp, q, by simp, hp0, c.le, ?_⟩
        rcases h with h | h | h
        · exact h
        · exact (le hp0 hB h).elim
        · exact (le hA c h).elim
      · obtain ⟨i, p', h1, q', h2, h3⟩ := ih (by simpa only [spanOk, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] using rest)
          (by intro z hz; simp at hz; subst hz; exact not_lt.mp c) hA hB
        exact ⟨i+1, p', by simpa using h1, q', by simpa using h2, h3⟩

/-- A comparison with a constant of the program. -/
theorem fle_real {c x : W} (hc : finite c) (fx : finite x) {v : ℕ} (hv : val c = v*2^143) :
    fle c x = decide ((v:ℝ)/2^6 ≤ real x) := by
  rw [Bool.eq_iff_iff, fle_iff hc fx, decide_eq_true_iff, hv]
  unfold real
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (2:ℝ)^149 = 2^143*2^6 := by norm_num
  rw [e, ← mul_assoc, mul_le_mul_iff_left₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- The branch of a range. -/
theorem levels_of {z : Zone} (h : z.branch = true) {x : W} (fx : finite x) (hA : (z.A:ℝ)/2^6 ≤ real x)
    (hB : real x < (z.B:ℝ)/2^6) : asif_e1e_gt_df x = levels z.n (min z.n 16) x ∧ z.n ≤ 52 ∧ rowsOk z.n 6 (rowsOf z.n) = true := by
  have c1 := fle_real (c := 0x41800000#32) (by decide) fx (v := 1024) (by decide +kernel)
  have c2 := fle_real (c := 0x40c00000#32) (by decide) fx (v := 384) (by decide +kernel)
  have c3 := fle_real (c := 0x40200000#32) (by decide) fx (v := 160) (by decide +kernel)
  have up {a : ℕ} (h : a ≤ z.A) : (a:ℝ)/2^6 ≤ real x := le_trans (by gcongr) hA
  have dn {a : ℕ} (h : z.B ≤ a) : ¬ (a:ℝ)/2^6 ≤ real x := by
    have : (z.B:ℝ)/2^6 ≤ (a:ℝ)/2^6 := by gcongr
    linarith
  rw [gt_is, c1, c2, c3]
  simp only [Zone.branch, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with ⟨n, a, b⟩ | ⟨n, a, b⟩ | ⟨n, a, b⟩ | ⟨n, a⟩ <;> rw [n]
  · rw [decide_eq_false (dn (by omega)), decide_eq_false (dn (by omega)), decide_eq_false (dn (by omega))]
    exact ⟨rfl, by decide, rows52_ok⟩
  · rw [decide_eq_false (dn (by omega)), decide_eq_false (dn (by omega)), decide_eq_true (up (by omega))]
    exact ⟨rfl, by decide, rows32_ok⟩
  · rw [decide_eq_false (dn (by omega)), decide_eq_true (up (by omega))]
    exact ⟨rfl, by decide, rows18_ok⟩
  · rw [decide_eq_true (up (by omega))]
    exact ⟨rfl, by decide, rows10_ok⟩

/-- **The continued fraction for each range of inputs.** -/
theorem gt_zone {z : Zone} (hz : z ∈ gtZones) {x : W} (fx : finite x) (hA : (z.A:ℝ)/2^6 ≤ real x)
    (hB : real x < (z.B:ℝ)/2^6) : Ok (asif_e1e_gt_df x) ∧ |dv (asif_e1e_gt_df x) - G (real x)| ≤ z.T/2^52*G (real x) := by
  have ok := List.all_eq_true.mp gtZones_ok z hz
  simp only [Bool.and_eq_true] at ok
  obtain ⟨br, st, sp⟩ := ok
  obtain ⟨e, n1, rows⟩ := levels_of br fx hA hB
  obtain ⟨i, p, hp, q, hq, h1, h2, h3⟩ := span_sound (s := 6) _ sp (fun p hp => by
    generalize rowsOf z.n = l at *
    cases l with
    | nil => cases hp
    | cons r l =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      subst hp
      have : r.1 ≤ z.A := Nat.ble_eq.mp st
      exact le_trans (by gcongr) hA) hA hB
  obtain ⟨o, near⟩ := (rows_sound n1 (by norm_num) _ rows).2 i p hp q hq x fx h1 h2
  rw [e]
  refine ⟨o, near.trans ?_⟩
  have g : 0 ≤ G (real x) := by
    have := le_trans (abs_nonneg _) near
    by_contra c
    have c := not_le.mp c
    have p0 : (0:ℝ) ≤ p.2.2/2^52 := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos p0 c.le
    have x0 : 0 < real x := lt_of_lt_of_le (div_pos (by
      have := (rows_sound n1 (s := 6) (by norm_num) _ rows).1
      have br := br
      simp only [Zone.branch, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at br
      have : 0 < z.A := by omega
      exact_mod_cast this) (by positivity)) hA
    linarith [G_pos x0]
  gcongr

theorem gt_cover {X : ℝ} (lo : 5/4 ≤ X) (hi : X < 2^25) : ∃ z ∈ gtZones, (z.A:ℝ)/2^6 ≤ X ∧ X < (z.B:ℝ)/2^6 := by
  by_contra none
  push Not at none
  have step (z : Zone) (hz : z ∈ gtZones) (a : (z.A:ℝ)/2^6 ≤ X) : (z.B:ℝ)/2^6 ≤ X := none z hz a
  have a := step ⟨80, 84, 52, 3479⟩ (by simp [gtZones]) (by norm_num; linarith)
  have a := step ⟨84, 92, 52, 2083⟩ (by simp [gtZones]) a
  have a := step ⟨92, 104, 52, 861⟩ (by simp [gtZones]) a
  have a := step ⟨104, 128, 52, 327⟩ (by simp [gtZones]) a
  have a := step ⟨128, 160, 52, 138⟩ (by simp [gtZones]) a
  have a := step ⟨160, 176, 32, 337⟩ (by simp [gtZones]) a
  have a := step ⟨176, 208, 32, 162⟩ (by simp [gtZones]) a
  have a := step ⟨208, 384, 32, 111⟩ (by simp [gtZones]) a
  have a := step ⟨384, 1024, 18, 130⟩ (by simp [gtZones]) a
  have a := step ⟨1024, 2^31, 10, 118⟩ (by simp [gtZones]) a
  norm_num at a hi
  linarith

/-- **`e1f` above 5/4 rounds a number close to `E_1(x)`.** -/
theorem high_zone {z : Zone} (hz : z ∈ highZones) {x : W} (fx : finite x) (hA : (z.A:ℝ)/2^6 ≤ real x)
    (hB : real x < (z.B:ℝ)/2^6) : ∃ V, Nearest V (AsIf.E1.high x) ∧ |V - E1 (real x)| ≤ z.T/2^52*E1 (real x) := by
  have ok := List.all_eq_true.mp highZones_ok z hz
  simp only [Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨A80, B1, n7, all⟩ := ok
  have x1 : 5/4 ≤ real x := by
    have : (80:ℝ)/2^6 ≤ z.A/2^6 := by gcongr; exact_mod_cast A80
    norm_num at this ⊢; linarith
  have B2 : (z.B:ℝ)/2^6 ≤ 2^z.n := by
    have : (z.B:ℝ) ≤ 64*2^z.n := by exact_mod_cast B1
    rw [div_le_iff₀ (by positivity)]; linarith
  have p7 : (2:ℝ)^z.n ≤ 2^7 := pow_le_pow_right₀ (by norm_num) n7
  obtain ⟨g, hg, h1, h2⟩ := gt_cover x1 (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
  obtain ⟨o, near⟩ := gt_zone hg fx h1 h2
  have T := List.all_eq_true.mp all g hg
  simp only [Bool.or_eq_true, Nat.ble_eq] at T
  have T : g.T + 384 + 80*2^z.n ≤ z.T := by
    have lt {a b : ℕ} (h1 : (a:ℝ)/2^6 ≤ real x) (h2 : real x < (b:ℝ)/2^6) (h : b ≤ a) : False := by
      have : (b:ℝ)/2^6 ≤ (a:ℝ)/2^6 := by gcongr
      linarith
    rcases T with T | T | T
    · exact (lt hA h2 T).elim
    · exact (lt h1 hB T).elim
    · exact T
  have T20 : g.T ≤ 2^20 := by
    have all : (gtZones.all fun g => Nat.ble g.T (2^20)) = true := by decide +kernel
    exact Nat.ble_eq.mp (List.all_eq_true.mp all g hg)
  obtain ⟨V, n, e⟩ := big_near fx x1 n7 (hB.le.trans B2) o T20 near
  refine ⟨V, n, e.trans ?_⟩
  have := (pos (show 0 < real x by linarith)).le
  gcongr

end AsIfReal.E1
