import AsIfReal.TrigClass

/-!
# Four observations are necessary and sufficient for the trig reducer

The first and last windows together miss a change that propagates through
the middle. Both of the last window's immediate failures also need tests.
The lower bound applies even to a test that can choose its next observation
using all earlier answers.
-/

namespace AsIfReal.TrigClass

open AsIf.Observation
open AsIfReal.WindowProbes (slice)
open AsIfReal.WindowSlack (window trig_pair trig_overlap)

set_option exponentiation.threshold 600

def left : Probe := ⟨0, 14318497, by decide, by decide⟩
def right : Probe := ⟨0, 9857633, by decide, by decide⟩
def middle : Probe := ⟨56, 8388609, by decide, by decide⟩
def top : Probe := ⟨112, 8388609, by decide, by decide⟩
def suite := [left, right, middle, top]

private theorem same {v : ℕ} {p : Probe} (eq : read v p = read target p) :
    window (2^62) (2^66) (slice v p.k 128) p.m =
    window (2^62) (2^66) (slice target p.k 128) p.m := by
  have h := congrArg (Nat.cast : ℕ → ℤ) eq
  unfold read at h
  push_cast at h
  exact h

private theorem recover {v k : ℕ} (overlap : v / 2^k % 2^72 = target / 2^k % 2^72)
    (h : window (2^62) (2^66) (slice v k 128) 8388609 =
      window (2^62) (2^66) (slice target k 128) 8388609) :
    v / 2^k % 2^128 = target / 2^k % 2^128 := by
  apply Int.ofNat_inj.mp
  apply trig_overlap (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))) _ h
  norm_cast
  rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 72 ≤ 128 by decide)),
       Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show 72 ≤ 128 by decide))]

private theorem ending {v : ℕ} (ok : Verification.agrees read suite v target) :
    102638407977903040512062132207889214199 - 17729 ≤ ((v % 2^128 : ℕ) : ℤ) ∧
      ((v % 2^128 : ℕ) : ℤ) ≤ 102638407977903040512062132207889214199 + 14943 := by
    apply trig_pair (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
    · have h := same (ok left (by simp [suite]))
      simp only [left, slice, pow_zero, Nat.div_one] at h
      exact h
    · have h := same (ok right (by simp [suite]))
      simp only [right, slice, pow_zero, Nat.div_one] at h
      exact h

private theorem join {v : ℕ} (bound : v < 2^240)
    (endBits : 102638407977903040512062132207889214199 - 17729 ≤ ((v % 2^128 : ℕ) : ℤ) ∧
      ((v % 2^128 : ℕ) : ℤ) ≤ 102638407977903040512062132207889214199 + 14943)
    (start : v / 2^112 % 2^128 = target / 2^112 % 2^128) :
    first ≤ v ∧ v ≤ last := by
  have topBound : v / 2^112 < 2^128 := by omega
  rw [Nat.mod_eq_of_lt topBound, Nat.mod_eq_of_lt (show target / 2^112 < 2^128 by decide +kernel)] at start
  have topEq : v / 2^128 = target / 2^128 := by
    rw [show 128 = 112 + 16 by decide, Nat.pow_add, ← Nat.div_div_eq_div_mul, start, Nat.div_div_eq_div_mul]
  clear start topBound bound
  unfold first last
  have val : target % 2^128 = 102638407977903040512062132207889214199 := by decide +kernel
  omega

theorem sufficient {v : ℕ} (bound : v < 2^240) (ok : Verification.agrees read suite v target) :
    first ≤ v ∧ v ≤ last := by
  have endBits := ending ok
  have mid := recover (v := v) (k := 56) (by unfold target view AsIf.BesselJ.Run.TT; omega)
    (same (ok middle (by simp [suite])))
  have start := recover (v := v) (k := 112) (by omega) (same (ok top (by simp [suite])))
  exact join bound endBits start

theorem equivalent {v : ℕ} (bound : v < 2^240) :
    read v = read target ↔ first ≤ v ∧ v ≤ last :=
  ⟨fun h => sufficient bound (fun p _ => congrFun h p), fun h => inside h.1 h.2⟩

theorem suite_iff {v : ℕ} (bound : v < 2^240) :
    Verification.agrees read suite v target ↔ read v = read target :=
  ⟨fun h => (equivalent bound).mpr (sufficient bound h), fun h p _ => congrFun h p⟩

theorem size : last + 1 - first = 32673 := by decide +kernel

/-- Two edits that each pass *every* probe can fail in combination. -/
theorem separate :
    read (target ^^^ 2^13) = read target ∧ read (target ^^^ 2^14) = read target ∧
    read (target ^^^ 2^13 ^^^ 2^14) left ≠ read target left := by
  refine ⟨inside ?_ ?_, inside ?_ ?_, ?_⟩ <;> decide +kernel

/-- Fourteen suffix bits can be supplied arbitrarily. The next bit makes
even the all-zero choice fail. -/
theorem suffix :
    (∀ s < 2^14, read (target/2^14*2^14+s) = read target) ∧
      read (target/2^15*2^15) left ≠ read target left := by
  refine ⟨?_, by decide +kernel⟩
  have lo : first ≤ target/2^14*2^14 := by decide +kernel
  have hi : target/2^14*2^14+2^14 ≤ last+1 := by decide +kernel
  intro s hs
  refine inside (le_trans lo (Nat.le_add_right _ s)) ?_
  exact Nat.le_of_succ_le_succ (le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt hs) _) hi)

/-- One probe always accepts at least one of these two neighbors. -/
private theorem adjacent (p : Probe) :
    read (first - 1) p = read target p ∨ read (last + 1) p = read target p := by
  by_cases h : p.k = 0
  · obtain ⟨lo, hi⟩ := p.normal
    have a : slice (first - 1) 0 128 = 102638407977903040512062132207889196469 := by decide +kernel
    have b : slice target 0 128 = 102638407977903040512062132207889214199 := by decide +kernel
    have c : slice (last + 1) 0 128 = 102638407977903040512062132207889229143 := by decide +kernel
    simp only [read, h, a, b, c]
    suffices p.m * 102638407977903040512062132207889196469 / 2^62 =
            p.m * 102638407977903040512062132207889214199 / 2^62 ∨
        p.m * 102638407977903040512062132207889229143 / 2^62 =
            p.m * 102638407977903040512062132207889214199 / 2^62 by
      rcases this with eq | eq
      · left; rw [eq]
      · right; rw [eq]
    omega
  · exact Or.inl (neighbors _ h).1

private theorem misses_top (p : Probe) (h : p.k < 112) :
    read (target + 2^239) p = read target p := by
  have mul := Nat.pow_dvd_pow 2 (show p.k + 128 ≤ 239 by omega)
  have eq : (target + 2^239) % 2^(p.k+128) = target % 2^(p.k+128) := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd mul, Nat.add_zero, Nat.mod_mod]
  have fix : slice (target+2^239) p.k 128 = slice target p.k 128 := by
    unfold slice
    rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, eq, Nat.pow_add, Nat.mod_mul_right_div_self]
  unfold read
  rw [fix]

private theorem misses_middle (p : Probe) (h : p.k = 0 ∨ p.k = 112) :
    read (target + 2^128) p = read target p := by
  rcases h with lo | hi
  · have eq : slice (target + 2^128) 0 128 = slice target 0 128 := by decide +kernel
    simp only [read,lo,eq]
  · exact check_sound (a := target) (b := target + 2^128) p (by rw [hi]; exact end_check)
      (by omega) le_rfl le_rfl (by omega)

theorem necessary (qs : List Probe)
    (cert : Forces (fun v => v < 2^240 ∧ Verification.agrees read qs v target) read (read target)) :
    4 ≤ qs.length := by
  classical
  have excluded (v : ℕ) (h : v < 2^240) (out : ¬ (first ≤ v ∧ v ≤ last)) :
      ∃ p ∈ qs, read v p ≠ read target p := by
    by_contra! all
    exact out ((equivalent h).mp (cert v ⟨h, all⟩))
  obtain ⟨a, ha, leftFail⟩ := excluded (first-1) (by decide +kernel) (by decide +kernel)
  obtain ⟨b, hb, rightFail⟩ := excluded (last+1) (by decide +kernel) (by decide +kernel)
  obtain ⟨c, hc, midFail⟩ := excluded (target+2^128) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, hd, topFail⟩ := excluded (target+2^239) (by decide +kernel) (by decide +kernel)
  have ka : a.k = 0 := by by_contra h; exact leftFail (neighbors a h).1
  have kb : b.k = 0 := by by_contra h; exact rightFail (neighbors b h).2
  have kc : ¬ (c.k = 0 ∨ c.k = 112) := fun h => midFail (misses_middle c h)
  have kd : d.k = 112 := by
    by_contra h
    exact topFail (misses_top d (by have := d.pos; omega))
  have ab : a ≠ b := by
    rintro rfl
    exact (adjacent a).elim leftFail rightFail
  have ac : a ≠ c := by rintro rfl; omega
  have ad : a ≠ d := by rintro rfl; omega
  have bc : b ≠ c := by rintro rfl; omega
  have bd : b ≠ d := by rintro rfl; omega
  have cd : c ≠ d := by rintro rfl; omega
  have sub : ({a,b,c,d} : Finset Probe) ⊆ qs.toFinset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    apply List.mem_toFinset.mpr
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have length := le_trans (Finset.card_le_card sub) (List.toFinset_card_le qs)
  simpa [Finset.card_insert_of_notMem, ab, ac, ad, bc, bd, cd] using length

theorem minimum (d : ℕ) :
    (∃ t, Verification.Checks read (· < 2^240) read target t ∧
      ∀ v, v < 2^240 → (Verification.path read t v).length ≤ d) ↔ 4 ≤ d := by
  rw [Verification.checks_iff read _ _ (by decide +kernel) (fun _ _ h => h)]
  constructor
  · rintro ⟨qs, length, cert⟩
    exact le_trans (necessary qs cert) length
  · intro h
    exact ⟨suite, h, fun _ eq => (suite_iff eq.1).mp eq.2⟩

end AsIfReal.TrigClass
