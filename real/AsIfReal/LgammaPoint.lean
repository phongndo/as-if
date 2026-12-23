import AsIfReal.LgammaModel
import AsIfReal.DigammaPoint
import AsIf.MathCore.LgammaPoint

/-! The results of the checked inputs are correctly rounded. -/

namespace AsIfReal.Lgamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Stirling AsIf.Lgamma AsIfReal.Stirling
open AsIf.Sweep
open AsIf.BesselJ.Run (Is wordK_sound)
open AsIf.Digamma (word Marks listed codeIs lands withLog ratio ratioF_eq)
open AsIfReal.Digamma (Lands lands_sound code_right listed_cases log_two)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {P b o n : ℕ} {p : ℤ} {L : Model} {w x : AsIf.MathCore.W} {y : ℝ} {cuts : Marks} {ex : List (ℕ × AsIf.Digamma.Tree) × List (ℕ × ℕ × ℕ)}
  {t : ℕ × ℕ × ℕ}

/-- The function below 0 in its parts. -/
theorem left_parts {a r : ℝ} (n : ℕ) (r0 : 0 < r) (r1 : r < 1) (e : a = n + r) : lgam (-a) = pole r + ring' r + -lgam (1+a) := by
  have ni (k : ℤ) : a ≠ k := by
    intro h
    have h1 : (n:ℝ) < k := by linarith
    have h2 : (k:ℝ) < n + 1 := by linarith
    have h1 : (n:ℤ) < k := by exact_mod_cast h1
    have h2 : k < n + 1 := by exact_mod_cast h2
    omega
  rw [lgam_left (by rw [e]; positivity) ni, e, gap_add, gap_eq r0 r1, Real.log_mul r0.ne' (by linarith)]
  unfold pole ring'; ring

/-- `lands_sound` of `digammaf` for all finite results, also those above `2^125`. -/
theorem lands_val {a : Model} (h : lands P p a = true) (n : Near P a 0 y) (hw : val w = p) : Rounds y w := by
  unfold lands at h
  simp only [forceNat_eq, modelAxpyF_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq] at h
  generalize Nat.add _ _ = c at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have cw : w.toNat % 2^31 = c := value_inj (by rw [h3, ← hw]; exact ((val_code w).1).symm)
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
      rw [hw] at this; omega
    obtain ⟨y0, N⟩ := key (u := w &&& 0x7fffffff#32) m h4 h5 (by rw [mag_eq]; exact cw)
    exact .inr ⟨by linarith, s, N⟩
  · rw [decide_eq_false neg, Bool.cond_false] at h4 h5
    have m := zero.axpy 1 n
    rw [show (0:ℝ) + ((1:ℤ):ℝ)*y = y by push_cast; ring] at m
    have s : w.toNat < 2^31 := by
      by_contra k
      have := sg.2 (by omega)
      rw [hw] at this; omega
    exact .inl (key m h4 h5 (by omega))

theorem posTest_sound (hL : Two P L) (hP : P ≤ 139) (h : posTest P L n x p = true) (hp : val w = p) : Rounds (lgam (real x)) w := by
  unfold posTest at h
  simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, h⟩ := h
  have rx : real x = A/2^149 := by
    unfold real; rw [← Int.toNat_of_nonneg (show 0 ≤ val x by omega), ← hA]; rfl
  obtain ⟨m, h, q⟩ := posG_models hL hP _ _ (Nat.pow_pos (by decide)) A0 h
  have q := q 0 (by norm_num)
  rw [mul_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat, ← rx] at q
  exact lands_val h q hp

theorem negTest_sound (hL : Two P L) (hP : P ≤ 139) (h : negTest P L n x p = true) (hp : val w = p) : Rounds (lgam (real x)) w := by
  unfold negTest at h
  simp only [forceNat_eq, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨A, hA⟩ : ∃ A, A = (-val x).toNat := ⟨_, rfl⟩
  rw [← hA] at h
  obtain ⟨A0, R0, h⟩ := h
  have T : (0:ℝ) < 2^149 := by positivity
  have c149 : ((2^149 : ℕ):ℝ) = 2^149 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have rx : real x = -(A/2^149) := by
    have : val x = -((A:ℕ):ℤ) := by omega
    unfold real; rw [this]; push_cast; ring
  have N0 : 0 < 2^149 := Nat.pow_pos (by decide)
  obtain ⟨a, h, na⟩ := poleG_models hL N0 R0 h
  obtain ⟨b, h, nb⟩ := ringG_models hL hP _ _ N0 R0 h
  obtain ⟨c, h, nc⟩ := leftG_models hL hP _ _ N0 A0 h
  rw [addF_eq, addF_eq] at h
  have n := ((na 0 (by norm_num)).add (nb 0 (by norm_num))).add (nc 0 (by norm_num))
  rw [mul_zero, add_zero, add_zero, c149] at n
  have r1 : ((A % 2^149 : ℕ):ℝ)/2^149 < 1 := by
    rw [div_lt_one T]; have := Nat.mod_lt A N0
    calc ((A % 2^149 : ℕ):ℝ) < ((2^149 : ℕ):ℝ) := by exact_mod_cast this
      _ = _ := c149
  have e2 : (A:ℝ)/2^149 = (A/2^149 : ℕ) + ((A % 2^149 : ℕ):ℝ)/2^149 := by
    have d := congrArg (Nat.cast (R := ℝ)) (Nat.div_add_mod A (2^149))
    rw [Nat.cast_add, Nat.cast_mul, c149] at d
    rw [div_eq_iff T.ne', add_mul, div_mul_cancel₀ _ T.ne', mul_comm]; exact d.symm
  rw [← left_parts (A/2^149) (div_pos (by exact_mod_cast R0) T) r1 e2, ← rx] at n
  exact lands_val h n hp

theorem run_pos (l : Lands y t.2.1) (h : upK x (codeIs t.2.1) = true) : Rounds y (sum (asif_lgamma_pos_df ⟨x, 0#32⟩)) := by
  obtain ⟨p, hp, g⟩ := upK_sound h
  exact code_right l g hp

/-- The code for negative numbers. -/
def down (x : AsIf.MathCore.W) : AsIf.MathCore.W :=
  cond (Nat.blt (x.toNat - 2^31) 0x3f000000) (sum (small ⟨x, 0#32⟩ ⟨fneg x, 0#32⟩)) (sum (AsIf.Lgamma.left x))

theorem downK_sound {k : ℤ → Bool} (h : downK x k = true) : ∃ p, Is (down x) p ∧ k p = true := by
  unfold downK at h
  unfold down
  cases c : Nat.blt (x.toNat - 2^31) 0x3f000000 <;> rw [c] at h
  · exact leftK_sound h
  · exact nearK_sound h

theorem codes_pos (h : codes false b o cuts = true) (he : ex ∈ cuts) (ht : t ∈ ex.2) (hx : x = word false b (t.1 - o))
    (l : Lands y t.2.1) : Rounds y (sum (asif_lgamma_pos_df ⟨x, 0#32⟩)) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h ex he) t ht
  rw [forceWord_eq, Bool.cond_false, ← hx] at g
  obtain ⟨p, hp, g⟩ := upK_sound g
  exact code_right l g hp

theorem codes_neg (h : codes true b o cuts = true) (he : ex ∈ cuts) (ht : t ∈ ex.2) (hx : x = word true b (t.1 - o))
    (l : Lands y t.2.1) : Rounds y (down x) := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp h ex he) t ht
  rw [forceWord_eq, Bool.cond_true, ← hx] at g
  obtain ⟨p, hp, g⟩ := downK_sound g
  exact code_right l g hp

theorem two_log : Two P (ratio (2^P) 2 1) := fun t ht => log_two t ht

theorem hardAll_pos {l : List ℕ} (h : hardAll n false b o l = true) {i : ℕ} (hi : i ∈ l) (hx : x = word false b (i - o)) :
    x ∈ hardWords ∨ isRoot x = true ∨ Rounds (lgam (real x)) (sum (asif_lgamma_pos_df ⟨x, 0#32⟩)) := by
  unfold hardAll withLog at h
  rw [ratioF_eq, List.all_eq_true] at h
  have h := h i hi
  rw [forceWord_eq, Bool.cond_false, ← hx, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at h
  refine h.imp isHard_mem (.imp id fun h => ?_)
  obtain ⟨p, hp, h⟩ := upK_sound h
  exact posTest_sound two_log (by decide) h hp.eq

theorem hardAll_neg {l : List ℕ} (h : hardAll n true b o l = true) {i : ℕ} (hi : i ∈ l) (hx : x = word true b (i - o)) :
    x ∈ hardWords ∨ isRoot x = true ∨ Rounds (lgam (real x)) (down x) := by
  unfold hardAll withLog at h
  rw [ratioF_eq, List.all_eq_true] at h
  have h := h i hi
  rw [forceWord_eq, Bool.cond_true, ← hx, Bool.or_eq_true, Bool.or_eq_true, or_assoc] at h
  refine h.imp isHard_mem (.imp id fun h => ?_)
  obtain ⟨p, hp, h⟩ := downK_sound h
  exact negTest_sound two_log (by decide) h hp.eq

end AsIfReal.Lgamma
