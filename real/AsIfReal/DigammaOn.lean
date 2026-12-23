import AsIfReal.DigammaRange
import AsIfReal.DigammaEnds

/-! From the ranges of the sweeps to whole binades. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Digamma Real AsIfReal.Softsign AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {k : Kind} {neg : Bool} {K Kt n e c u b top start stop q p r : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}

/-- The significands from `p` to `q` of a binade give the right result, except for poles. -/
def On (neg : Bool) (c p q : ℕ) : Prop := ∀ i, p ≤ i → i < q → (∀ n : ℕ, real (word neg c i) ≠ -n) → Right (word neg c i)

theorem On.trans (h : On neg c p q) (h' : On neg c q r) : On neg c p r := fun i a b np =>
  (Nat.lt_or_ge i q).elim (fun l => h i a l np) fun l => h' i l b np

theorem on_pos (H : z.sweep k K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (T : hardAll false c 0 hard = true) (M : codes false c 0 cuts = true) (kp : k ≠ .left) (c0 : 38 ≤ c) (c1 : c < 112)
    (hq : (c < 60 ∧ 12 ≤ q) ∨ (c < 64 ∧ 34 ≤ q) ∨ (64 ≤ c ∧ 26 ≤ q)) (hp : start*2^u = p) (hr : stop*2^u = r) (r1 : r ≤ 2^23) :
    On false c p r := fun _ i0 i1 _ =>
  pos_range kp H mg T M c0 c1 hq (by omega) (by omega) (by omega)

theorem on_log (H : z.sweep .far K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byConst)
    (T : logAll c hard = true) (none : cuts.all (fun ex => ex.2.isEmpty) = true) (c0 : 112 ≤ c) (c1 : c < 192)
    (hp : start*2^u = p) (hr : stop*2^u = r) (r1 : r ≤ 2^23) : On false c p r := fun _ i0 i1 _ =>
  log_range H mg none T c0 c1 (by omega) (by omega) (by omega)

theorem on_tiny (H : z.sweep k K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byValue 12)
    (T : tinyAll neg c hard = true) (none : cuts.all (fun ex => ex.2.isEmpty) = true) (c0 : 1 ≤ c) (c1 : c < 38)
    (kn : (k = .low ∧ neg = false) ∨ (k = .left ∧ neg = true)) (hp : start*2^u = p) (hr : stop*2^u = r) (r1 : r ≤ 2^23) :
    On neg c p r := fun _ i0 i1 _ =>
  tiny_range H mg none T c0 c1 kn (by omega) (by omega) (by omega)

theorem on_neg (H : z.sweep .left K Kt n e c u b top sizes hard cuts start stop = true)
    (mg : (z.margin = nearZero ∧ c < 56) ∨ (z.margin = fromSum ∧ (Nat.ble 14 (z.P+z.J)) = true))
    (T : hardAll true c 0 hard = true) (M : codes true c 0 cuts = true) (c0 : 38 ≤ c) (c1 : c < 63)
    (hp : start*2^u = p) (hr : stop*2^u = r) (r1 : r ≤ 2^23) : On true c p r := fun _ i0 i1 _ =>
  neg_range H mg T M c0 c1 (by omega) (by omega) (by omega)

/-- A part of the binade at `-1/2`. -/
theorem on_half {k dX K0 K1 K2 Y c' c2 : ℕ} {cs : List (ℕ × ℕ)}
    (H : z.slim dX k K0 K1 K2 Kt Y n e 0 0 c' c2 sizes cs hard cuts 0 1 = true) (mg : z.margin = byParts) (g : z.g = 24)
    (T : hardAll true 63 (2^23) hard = true) (M : codes true 63 (2^23) cuts = true)
    (hp : c' = p + 2^23) (hr : c2 = r + 2^23) (r1 : r ≤ 2^23) : On true 63 p r := fun i i0 i1 np => by
  have md : (i + 2^23) % 2^z.g = i + 2^23 := Nat.mod_eq_of_lt (by rw [g]; omega)
  refine run_range H mg T M (by omega) (by omega) (by omega) ?_ np ?_ ?_ ?_ ?_
  · rw [mag_form]; unfold spot; rw [g]; push_cast; norm_num; ring
  · rw [md]; omega
  · rw [md]; omega
  · rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.zero_le _
  · rw [g]; omega

theorem run_place {E m i : ℕ} (g : z.g + E = 23) (hm : m = 2^E) : mag (64+E) i = m + spot z (i+0) := by
  have s : (2:ℝ)^23 = 2^z.g*2^E := by rw [← pow_add, g]
  rw [mag_form, hm]
  unfold spot
  rw [pow_add, Nat.add_zero, Nat.cast_pow, Nat.cast_ofNat, s]
  field_simp

theorem pole_int {E m i : ℕ} (g : z.g + E = 23) (hm : m = 2^E) (hi : i < 2^23) (c1 : 64 + E < 87) (h : i % 2^z.g = 0) :
    real (word true (64+E) i) = -(m + i/2^z.g : ℕ) := by
  have d : (i:ℝ) = 2^z.g*(i/2^z.g : ℕ) := by
    have := Nat.div_add_mod i (2^z.g)
    rw [h, Nat.add_zero] at this
    exact_mod_cast this.symm
  rw [word_neg (by omega) hi, run_place g hm, Nat.cast_add]
  unfold spot
  rw [Nat.add_zero, d, mul_div_cancel_left₀ _ (by positivity)]

/-- The significands from `p` to `q` with a last part of `g` bits between `l` and `h` give the right result. -/
def Box (g c p q l h : ℕ) : Prop := ∀ i, p ≤ i → i < q → l ≤ i % 2^g → i % 2^g < h → (∀ n : ℕ, real (word true c i) ≠ -n) → Right (word true c i)

theorem Box.trans {g c p q l h r : ℕ} (H : Box g c p q l h) (H' : Box g c p q h r) : Box g c p q l r := fun i a b l0 l1 np =>
  (Nat.lt_or_ge (i % 2^g) h).elim (fun k => H i a b l0 k np) fun k => H' i a b k l1 np

theorem Box.stack {g c p q r l h : ℕ} (H : Box g c p q l h) (H' : Box g c q r l h) : Box g c p r l h := fun i a b l0 l1 np =>
  (Nat.lt_or_ge i q).elim (fun k => H i a k l0 l1 np) fun k => H' i k b l0 l1 np

theorem Box.all {g c p q h : ℕ} (H : Box g c p q 0 h) (e : 2^g = h) : On true c p q := fun i a b np =>
  H i a b (Nat.zero_le _) (e ▸ Nat.mod_lt _ (by positivity)) np

/-- Blocks of integers with a part of the fractions, in a binade from `-1` to `-2^23`. -/
theorem on_box {k dX K0 K1 K2 Y a c' c2 m E l : ℕ} {cs : List (ℕ × ℕ)}
    (H : z.slim dX k K0 K1 K2 Kt Y n e a m c' c2 sizes cs hard cuts start stop = true) (mg : z.margin = byParts) (hm : m = 2^E) (g : z.g + E = 23) (e1 : E < 23)
    (T : hardAll true (64+E) 0 hard = true) (M : codes true (64+E) 0 cuts = true)
    (hl : l = c' ∨ (c' = 1 ∧ l = 0)) (hp : start*2^a*2^z.g = p) (hr : stop*2^a*2^z.g = r) (r1 : r ≤ 2^23) :
    Box z.g (64+E) p r l c2 := fun i i0 i1 l0 l1 np => by
  have hi : i < 2^23 := by omega
  refine run_range H mg T M (by omega) (by omega) hi (run_place g hm) np ?_ l1 (by omega) (by omega)
  rw [Nat.add_zero]
  by_contra h
  exact np _ (pole_int g hm hi (by omega) (by omega))

/-- From `-2^23` on every number is a pole. -/
theorem on_ints (c0 : 87 ≤ c) (c1 : c ≤ 191) : On true c 0 (2^23) := fun i _ hi np => by
  refine absurd ?_ (np ((2^23+i)*2^(c-87)))
  rw [word_neg c1 hi, mag_form]
  have s : (2:ℝ)^c = 2^(c-87)*(2^23*2^64) := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [s, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- A whole binade in terms of a word. -/
theorem On.word {x : W} (h : On neg c 0 (2^23)) (s : neg = decide (2^31 ≤ x.toNat)) (hc : x.toNat % 2^31/2^23 = c + 63) (c0 : 1 ≤ c)
    (np : ∀ n : ℕ, real x ≠ -n) : Right x := by
  have w := word_form (x := x) (by omega)
  rw [← s, show x.toNat % 2^31/2^23 - 63 = c by omega] at w
  rw [w] at np ⊢
  exact h _ (Nat.zero_le _) (Nat.mod_lt _ (by decide)) np

end AsIfReal.Digamma
