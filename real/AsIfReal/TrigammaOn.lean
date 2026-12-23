import AsIfReal.TrigammaRange

/-! From the ranges of the sweeps to whole binades below 0. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Trigamma AsIfReal.Stirling
open AsIf.Digamma (Plane Marks word unitS unitN byValue)
open AsIf.Lgamma (strip)
open AsIfReal.Digamma (mag spot)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {c p q r u b top start stop : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}

/-- The significands from `p` to `r` of a binade below 0 give the right result, except for poles. -/
def On (c p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → (∀ n : ℤ, real (word true c i) ≠ n) → Right (word true c i)

theorem On.trans {r' : ℕ} (h : On c p r) (h' : On c r r') : On c p r' := fun i a b np =>
  (Nat.lt_or_ge i r).elim (fun l => h i a l np) fun l => h' i l b np

theorem on_strip {K n Kt : ℕ}
    (H : strip z (below z.P K n) Kt (unitN c) (unitS c) (2^23) u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (hq : (c < 56 ∧ 190 ≤ q) ∨ 362 ≤ q ∨ (59 ≤ c ∧ 160 ≤ q) ∨ (61 ≤ c ∧ 142 ≤ q))
    (T : hardAll true c 0 hard = true) (M : codes true c 0 cuts = true) (c0 : 42 ≤ c) (c1 : c < 63) (hp : start*2^u = p) (hr : stop*2^u = r)
    (r1 : r ≤ 2^23) : On c p r := fun _ i0 i1 _ =>
  strip_range H mg hq T M c0 c1 (by omega) (by omega) (by omega)

/-- The significands from `p` to `r` whose fraction is from `f0/2^g` to `f1/2^g`, for the input `-(m + y/2^g)` with `y = i + o`. -/
def Zone (c o g f0 f1 p r : ℕ) : Prop := ∀ i, p ≤ i → i < r → f0 ≤ (i+o) % 2^g → (i+o) % 2^g < f1 → Right (word true c i)

variable {o g f0 f1 f2 : ℕ}

theorem Zone.trans {r' : ℕ} (h : Zone c o g f0 f1 p r) (h' : Zone c o g f0 f1 r r') : Zone c o g f0 f1 p r' := fun i a b s t =>
  (Nat.lt_or_ge i r).elim (fun l => h i a l s t) fun l => h' i l b s t

theorem Zone.side (h : Zone c o g f0 f1 p r) (h' : Zone c o g f1 f2 p r) : Zone c o g f0 f2 p r := fun i a b s t =>
  (Nat.lt_or_ge ((i+o) % 2^g) f1).elim (fun l => h i a b s l) fun l => h' i a b l t

/-- The binade at `-1/2`. -/
theorem zone_half {dX k K K0 K1 K2 n0 n Kt Y a L : ℕ} {cs : List (ℕ × ℕ)}
    (H : slices z (poles z.P K1) (bulk z.P K0 n0) (slow z.P K2 n) dX k K Kt Y a 0 f0 L f1 sizes cs hard cuts start stop = true)
    (mg : z.margin = byLoss q) (hq : q ≤ 160) (hq' : 142 ≤ q) (g : z.g = 24) (T : hardAll true 63 (2^23) hard = true) (M : codes true 63 (2^23) cuts = true)
    (f : 0 < f0) (hp : start*2^a*2^24 ≤ p + 2^23) (hr : r + 2^23 = stop*2^a*2^24) (r1 : r ≤ 2^23) : Zone 63 (2^23) 24 f0 f1 p r := fun i i0 i1 s t => by
  refine lane_range H mg hq (.inl hq') T M (by omega) (by omega) (by omega) ?_ f (by rwa [g]) (by rwa [g]) ?_ ?_
  · rw [mag_form]; unfold spot; rw [g]; push_cast; norm_num; ring
  · rw [g]; omega
  · rw [g]; omega

theorem Zone.half (h : Zone 63 (2^23) 24 (2^23) (2^24) 0 (2^23)) : On 63 0 (2^23) := fun i i0 i1 _ =>
  h i i0 i1 (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (Nat.mod_lt _ (by decide))

theorem mag_lane {m E : ℕ} (g : z.g + E = 23) (hm : m = 2^E) (i : ℕ) : mag (64+E) i = m + spot z (i+0) := by
  have s : (2:ℝ)^23 = 2^z.g*2^E := by rw [← pow_add, g]
  rw [mag_form, pow_add]
  unfold spot
  rw [hm, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, s]
  field_simp

/-- A binade from `-1` to `-2^23`. -/
theorem zone_lane {dX k K K0 K1 K2 n0 n Kt Y a m E L : ℕ} {cs : List (ℕ × ℕ)}
    (H : slices z (poles z.P K1) (bulk z.P K0 n0) (slow z.P K2 n) dX k K Kt Y a m f0 L f1 sizes cs hard cuts start stop = true)
    (mg : z.margin = byLoss q) (hq : q ≤ 160) (hq' : 142 ≤ q ∨ (3 ≤ E ∧ 113 ≤ q)) (e : z.g + E = 23) (e1 : E < 23) (hg : z.g = g) (hm : m = 2^E)
    (T : hardAll true (64+E) 0 hard = true) (M : codes true (64+E) 0 cuts = true) (f : 0 < f0) (hp : start*2^a*2^z.g = p) (hr : stop*2^a*2^z.g = r)
    (r1 : r ≤ 2^23) : Zone (64+E) 0 g f0 f1 p r := fun i i0 i1 s t =>
  lane_range H mg hq (hq'.imp_right fun h => ⟨by omega, h.2⟩) T M (by omega) (by omega) (by omega) (mag_lane e hm i) f (by rwa [hg]) (by rwa [hg])
    (hp.le.trans i0) (lt_of_lt_of_eq i1 hr.symm)

/-- Inputs with the fraction 0 are poles. -/
theorem Zone.on {E : ℕ} (h : Zone (64+E) 0 g 1 (2^g) 0 (2^23)) (e : g + E = 23) : On (64+E) 0 (2^23) := fun i i0 hi np => by
  by_cases s : i % 2^g = 0
  · refine absurd ?_ (np (-((2^E + i/2^g : ℕ) : ℤ)))
    have d : (i:ℝ) = 2^g*(i/2^g : ℕ) := by
      have := Nat.div_add_mod i (2^g)
      rw [s, Nat.add_zero] at this
      exact_mod_cast this.symm
    have k : (2:ℝ)^23 = 2^g*2^E := by rw [← pow_add, e]
    rw [word_neg (by omega) hi, mag_form, pow_add, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, d, k]
    field_simp
  · exact h i i0 hi (by rw [Nat.add_zero]; omega) (by rw [Nat.add_zero]; exact Nat.mod_lt _ (Nat.pow_pos (by decide)))

/-- A whole binade in terms of a word. -/
theorem On.word {x : W} (h : On c 0 (2^23)) (s : 2^31 ≤ x.toNat) (hc : x.toNat % 2^31/2^23 = c + 63) (c0 : 1 ≤ c)
    (np : ∀ n : ℤ, real x ≠ n) : Right x := by
  have w := word_form (x := x) (by omega)
  rw [decide_eq_true s, show x.toNat % 2^31/2^23 - 63 = c by omega] at w
  rw [w] at np ⊢
  exact h _ (Nat.zero_le _) (Nat.mod_lt _ (by decide)) np

end AsIfReal.Trigamma
