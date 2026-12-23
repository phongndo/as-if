import AsIfReal.DigammaWord
import AsIfReal.DigammaSlim
import AsIfReal.Logf

/-! From a sweep over a binade to the results of the code. -/

namespace AsIfReal.Digamma
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Digamma Real AsIfReal.Softsign AsIfReal.Stirling

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {z : Plane} {neg : Bool} {k : Kind} {K Kt n e c u b top start stop i q : ℕ} {sizes : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks} {x : W}
  {y δ E C ψ : ℝ}

/-- The code is correct. -/
def Right (x : W) : Prop := Rounds (digamma (real x)) (as_if_digammaf_cr x)

theorem Clear.pair {r : DF} (a : Clear δ y) (h : Is r y E) (e : E ≤ δ) : Rounds y (fadd r.hi r.lo) :=
  rounds_pair h a.1 e (le_trans (by norm_num) a.2.2) a.2.1

theorem Clear.sum {r : DF} (a : Clear δ y) (f1 : finite r.hi) (f2 : finite r.lo) (h : |dv r - y| ≤ δ) : Rounds y (fadd r.hi r.lo) :=
  rounds_sum f1 f2 h a.1 (le_trans (by norm_num) a.2.2) a.2.1

theorem regular_word (h0 : 1 ≤ c) (h1 : c ≤ 191) (h2 : neg = true → c < 87) (hi : i < 2^23) : AsIf.Digamma.Regular (word neg c i) := by
  have m := word_mod (neg := neg) h1 hi
  refine ⟨by omega, by omega, fun s => ?_⟩
  cases neg
  · rw [word_nat h1 hi, Bool.cond_false] at s; omega
  · have := h2 rfl; omega

/-! ### From `2^-26` to `2^48` -/

theorem pos_near (c0 : 38 ≤ c) (c1 : c < 112) (hi : i < 2^23) (hq : (c < 60 ∧ 12 ≤ q) ∨ (c < 64 ∧ 34 ≤ q) ∨ (64 ≤ c ∧ 26 ≤ q)) :
    Is (asif_digamma_pos_df ⟨word false c i, 0#32⟩) (digamma (mag c i)) (q/2^48 * |digamma (mag c i)|) := by
  have f := word_fin (neg := false) (b := c) (by omega) hi
  have v := word_pos (b := c) (by omega) hi
  have up {p : ℕ} (h : p ≤ q) : (p:ℝ)/2^48 * |digamma (mag c i)| ≤ q/2^48 * |digamma (mag c i)| := by
    have : (p:ℝ) ≤ q := by exact_mod_cast h
    gcongr
  have l0 : 1/2^26 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 38) c0)
  rcases hq with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · have s : mag c i < 1/16 := lt_of_lt_of_le (mag_lt (n := 60) hi h) (by norm_num)
    have := (below_one f (by rw [v]; exact l0) (by rw [v]; linarith)).2 (by rw [v]; exact s.le)
    rw [v] at this; exact this.mono (by exact_mod_cast up h')
  · have s : mag c i < 1 := lt_of_lt_of_le (mag_lt (n := 64) hi h) (by norm_num)
    have := (below_one f (by rw [v]; exact l0) (by rw [v]; exact s)).1
    rw [v] at this; exact this.mono (by exact_mod_cast up h')
  · have s : 1 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 64) h)
    have t : mag c i < 2^48 := lt_of_lt_of_le (mag_lt (n := 112) hi c1) (by norm_num)
    have w : val (word false c i) < 2^48*2^149 := by
      have T : (0:ℝ) < 2^149 := by positivity
      rw [← v] at t; unfold real at t; rw [div_lt_iff₀ T] at t; exact_mod_cast t
    have := from_one f (by rw [v]; exact s) w
    rw [v] at this; exact this.mono (by exact_mod_cast up h')

/-- **A binade between `2^-26` and `2^48`.** -/
theorem pos_range (kp : k ≠ .left) (H : z.sweep k K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byValue q)
    (T : hardAll false c 0 hard = true) (M : codes false c 0 cuts = true) (c0 : 38 ≤ c) (c1 : c < 112)
    (hq : (c < 60 ∧ 12 ≤ q) ∨ (c < 64 ∧ 34 ≤ q) ∨ (64 ≤ c ∧ 26 ≤ q)) (hi : i < 2^23) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) :
    Right (word false c i) := by
  obtain ⟨S1, S2⟩ := sweep_sound (weighs_value mg) H
  have va : ∀ x, valueOf k x = digamma x := fun x => by cases k <;> first | rfl | exact absurd rfl kp
  have v := word_pos (b := c) (by omega) hi
  unfold Right
  by_cases h : word false c i ∈ hardWords
  · exact hard_right h
  have t := word_nat (neg := false) (b := c) (by omega) hi
  rw [Bool.cond_false] at t
  rw [next_eq (regular_word (by omega) (by omega) (by simp) hi) h, next_pos (by omega) (by omega)]
  by_cases l : i ∈ listed hard cuts
  · rcases listed_cases l with l | ⟨ex, he, h', ht, rfl⟩
    · exact (hardAll_pos T l (by rw [Nat.sub_zero])).resolve_left h
    · have a := S2 ex he h' ht
      rw [va, ← v] at a
      exact codes_pos M he ht (by rw [Nat.sub_zero]) a
  · have a := S1 i i0 i1 l
    rw [va, zero_add] at a
    rw [v]; exact a.pair (pos_near c0 c1 hi hq) le_rfl

/-! ### From `2^48` on -/

theorem log_near {X : ℝ} (h : 2^48 ≤ X) : |log X - digamma X| ≤ 1/2^48 := by
  have Xp : (0:ℝ) < X := lt_of_lt_of_le (by positivity) h
  have b := digamma_bounds Xp
  have : 1/X ≤ 1/2^48 := one_div_le_one_div_of_le (by positivity) h
  rw [abs_le]; constructor <;> linarith [show (0:ℝ) < 1/2^48 by positivity]

/-- **A binade from `2^48` on.** -/
theorem log_range (H : z.sweep .far K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byConst)
    (none : cuts.all (fun ex => ex.2.isEmpty) = true) (T : logAll c hard = true) (c0 : 112 ≤ c) (c1 : c < 192) (hi : i < 2^23)
    (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) : Right (word false c i) := by
  obtain ⟨S1, -⟩ := sweep_sound (weighs_one mg) H
  have v := word_pos (b := c) (by omega) hi
  have f := word_fin (neg := false) (b := c) (by omega) hi
  unfold Right
  by_cases h : word false c i ∈ hardWords
  · exact hard_right h
  have t := word_nat (neg := false) (b := c) (by omega) hi
  rw [Bool.cond_false] at t
  rw [next_eq (regular_word (by omega) (by omega) (by simp) hi) h, next_log (by omega) (by omega)]
  by_cases l : i ∈ listed hard cuts
  · rcases listed_cases l with l | ⟨ex, he, h', ht, rfl⟩
    · exact (logAll_sound T l rfl).resolve_left h
    · have := List.all_eq_true.mp none ex he
      rw [List.isEmpty_iff] at this; rw [this] at ht; cases ht
  · have a := S1 i i0 i1 l
    have a : Clear (1/2^48) (digamma (mag c i)) := a
    have big : 2^48 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 112) c0)
    have L := logf_correct f (by rw [v]; linarith [show (0:ℝ) < 2^48 by positivity]) (by rw [v]; intro h; rw [h] at big; norm_num at big)
    rw [v] at L ⊢
    have n := log_near big
    refine rounds_same L (n.trans_lt ?_) fun i => n.trans_lt (a.1.cut (le_trans (by norm_num) a.2.2) a.2.1 i)
    have := a.2.1; norm_num [-abs_nonneg] at *; linarith

/-! ### Between `-1/2` and `-2^-26` -/

theorem no_int {x : ℝ} (h : ∀ n : ℕ, x ≠ -n) (neg : x ≤ 0) (n : ℤ) : -x ≠ n := by
  intro e
  have : (0:ℝ) ≤ n := by rw [← e]; linarith
  have : 0 ≤ n := by exact_mod_cast this
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le this
  exact h m (by push_cast at e; linarith)

theorem soft_neg (c0 : 38 ≤ c) (c1 : c < 87) (hi : i < 2^23) (np : ∀ n : ℕ, real (word true c i) ≠ -n) (h : word true c i ∉ hardWords) :
    as_if_digammaf_cr (word true c i) = fadd (AsIf.Digamma.left (word true c i)).hi (AsIf.Digamma.left (word true c i)).lo := by
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have v := word_neg (b := c) (by omega) hi
  have m := word_mod (neg := true) (b := c) (by omega) hi
  have t := word_nat (neg := true) (b := c) (by omega) hi
  rw [Bool.cond_true] at t
  have R := rest_word f (by rw [v, _root_.neg_neg]; exact le_trans (by norm_num) (mag_ge (n := 38) c0))
    (by rw [v, _root_.neg_neg]; exact lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num))
    (no_int np (by rw [v]; linarith [mag_pos c i]))
  rw [next_eq (regular_word (by omega) (by omega) (fun _ => c1) hi) h]
  refine next_neg (by omega) (by omega) ?_
  rw [LogTools.feq_zero R.fin, decide_eq_false_iff_not]
  intro z
  have := R.low
  unfold real at this; rw [z, Int.cast_zero, zero_div, abs_zero] at this
  exact absurd this (by norm_num)

theorem listed_neg {o : ℕ} (T : hardAll true c o hard = true) (M : codes true c o cuts = true) (l : i + o ∈ listed hard cuts)
    (S2 : ∀ ex ∈ cuts, ∀ h ∈ ex.2, h.1 = i + o → Lands (digamma (real (word true c i))) h.2.1) (h : word true c i ∉ hardWords) :
    Rounds (digamma (real (word true c i))) (fadd (AsIf.Digamma.left (word true c i)).hi (AsIf.Digamma.left (word true c i)).lo) := by
  rcases listed_cases l with l | ⟨ex, he, t, ht, e⟩
  · exact (hardAll_neg T l (by rw [Nat.add_sub_cancel])).resolve_left h
  · exact codes_neg M he ht (by rw [e, Nat.add_sub_cancel]) (S2 ex he t ht e)

/-- **A binade between `-1/2` and `-2^-26`.** -/
theorem neg_range (H : z.sweep .left K Kt n e c u b top sizes hard cuts start stop = true)
    (mg : (z.margin = nearZero ∧ c < 56) ∨ (z.margin = fromSum ∧ (Nat.ble 14 (z.P+z.J)) = true))
    (T : hardAll true c 0 hard = true) (M : codes true c 0 cuts = true) (c0 : 38 ≤ c) (c1 : c < 63) (hi : i < 2^23)
    (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) : Right (word true c i) := by
  have v := word_neg (b := c) (by omega) hi
  have f := word_fin (neg := true) (b := c) (by omega) hi
  have l0 : 1/2^26 ≤ mag c i := le_trans (by norm_num) (mag_ge (n := 38) c0)
  have l1 : mag c i < 1/2 := lt_of_lt_of_le (mag_lt (n := 63) hi c1) (by norm_num)
  have np : ∀ n : ℕ, real (word true c i) ≠ -n := by
    intro n h
    rw [v, neg_inj] at h
    rcases Nat.eq_zero_or_pos n with rfl | p
    · rw [h] at l0; norm_num at l0
    · have : (1:ℝ) ≤ n := by exact_mod_cast p
      linarith
  unfold Right
  by_cases h : word true c i ∈ hardWords
  · exact hard_right h
  rw [soft_neg c0 (by omega) hi np h]
  obtain ⟨n1, n2, n3, n4⟩ := left_near f (by rw [v, _root_.neg_neg]; exact l0) (by rw [v, _root_.neg_neg]; linarith)
    (no_int np (by rw [v]; linarith))
  have st := digamma_left (a := -real (word true c i)) (no_int np (by rw [v]; linarith))
  rw [_root_.neg_neg] at st
  rw [v, _root_.neg_neg] at n3 n4 st
  -- The part from the right of 1.
  obtain ⟨d1, d2⟩ := two_values
  have m1 := digamma_mono (x := 1) (y := 1 + mag c i) (by norm_num) (by linarith)
  have m2 := digamma_mono (x := 1 + mag c i) (y := 2) (by linarith) (by linarith)
  have ap : |digamma (1 + mag c i)| ≤ 58/100 := by rw [abs_le]; constructor <;> linarith
  have part := abs_part (turn (mag c i)) (digamma (1 + mag c i))
  rw [add_comm (turn _), ← st] at part
  have finish {δ : ℝ → ℝ → ℝ} (w : Weighs z δ) (le : |dv (AsIf.Digamma.left (word true c i)) - digamma (-mag c i)| ≤ δ 0 (digamma (-mag c i))) :
      Rounds (digamma (real (word true c i))) (fadd (AsIf.Digamma.left (word true c i)).hi (AsIf.Digamma.left (word true c i)).lo) := by
    obtain ⟨S1, S2⟩ := sweep_sound w H
    by_cases l : i ∈ listed hard cuts
    · refine listed_neg T M (by rwa [Nat.add_zero]) (fun ex he t ht e => ?_) h
      have a := S2 ex he t ht
      rw [e, Nat.add_zero] at a
      rw [v]; exact a
    · have a : Clear (δ 0 (digamma (-mag c i))) (digamma (-mag c i)) := S1 i i0 i1 l
      rw [v]; exact a.sum n1 n2 le
  rcases mg with ⟨mg, c2⟩ | ⟨mg, big⟩
  · refine finish (weighs_near mg) ?_
    have small := n4 (le_trans (mag_lt (n := 56) hi c2).le (by norm_num))
    rw [zero_add]
    refine small.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [abs_nonneg (digamma (-mag c i))]
  · have big : (10000:ℝ) ≤ 2^(z.P+z.J) := by
      rw [Nat.ble_eq] at big
      exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two big : (2:ℝ)^14 ≤ _)
    refine finish (weighs_sum mg big) ?_
    rw [zero_add]
    refine n3.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have := cost_ge (abs_nonneg (turn (mag c i))) (show _ ≤ |digamma (-mag c i)| + 599/1000 by linarith)
    linarith

/-! ### From `-2^23` to `-1/2` -/

/-- **A binade below `-1/2`.** The input is `-(m + y/2^g)` with `y = i + o`. -/
theorem run_range {k dX K0 K1 K2 Y a m c' c2 o : ℕ} {cs : List (ℕ × ℕ)}
    (H : z.slim dX k K0 K1 K2 Kt Y n e a m c' c2 sizes cs hard cuts start stop = true) (mg : z.margin = byParts)
    (T : hardAll true c o hard = true) (M : codes true c o cuts = true) (c0 : 62 < c) (c1 : c < 87) (hi : i < 2^23)
    (place : mag c i = m + spot z (i+o)) (np : ∀ n : ℕ, real (word true c i) ≠ -n) (frac : c' ≤ (i+o) % 2^z.g) (frac2 : (i+o) % 2^z.g < c2)
    (i0 : start*2^a*2^z.g ≤ i+o) (i1 : i+o < stop*2^a*2^z.g) : Right (word true c i) := by
  have v := word_neg (b := c) (by omega) hi
  have f := word_fin (neg := true) (b := c) (by omega) hi
  unfold Right
  by_cases h : word true c i ∈ hardWords
  · exact hard_right h
  rw [soft_neg (by omega) (by omega) hi np h]
  have ni := no_int np (by rw [v]; linarith [mag_pos c i])
  obtain ⟨n1, n2, n3, -⟩ := left_near f (by rw [v, _root_.neg_neg]; exact le_trans (by norm_num) (mag_ge (n := 38) (by omega)))
    (by rw [v, _root_.neg_neg]; exact lt_of_lt_of_le (mag_lt (n := 87) hi c1) (by norm_num)) ni
  have st := digamma_left ni
  rw [_root_.neg_neg] at st
  rw [v, _root_.neg_neg] at n3 st
  obtain ⟨S1, S2⟩ := plane_slim (weighs_parts mg) H
  rw [add_comm, place] at st
  by_cases l : i + o ∈ listed hard cuts
  · refine listed_neg T M l (fun ex he t ht e => ?_) h
    have a := S2 ex he t ht
    rw [e] at a
    rw [v, place, st]; exact a
  · have a := S1 _ i0 i1 frac frac2 l
    rw [v]
    rw [place, st] at n3 ⊢
    refine a.sum n1 n2 (n3.trans (div_le_div_of_nonneg_right ?_ (by positivity)))
    have := cost_ge (abs_nonneg (turn (m + spot z (i+o)))) le_rfl
    linarith [abs_nonneg (digamma (1 + (m + spot z (i+o))))]

/-! ### Below `2^-26` -/

theorem listed_none (none : cuts.all (fun ex => ex.2.isEmpty) = true) (h : i ∈ listed hard cuts) : i ∈ hard := by
  rcases listed_cases h with l | ⟨ex, he, t, ht, -⟩
  · exact l
  · have := List.all_eq_true.mp none ex he
    rw [List.isEmpty_iff] at this; rw [this] at ht; cases ht

/-- The result is right for the inputs below `2^-45` with significands from `p` to `q`, or the exact value is away from the midpoints. -/
def Low (p q : ℕ) : Prop := ∀ (x : W) (m r : ℕ), Tiny x m r → 46 ≤ r → 0x200000 < x.toNat % 2^31 → p ≤ m → m < q →
  (x ∈ hardWords ∨ tinyOk x = true) ∨ Away (12/2^48 * |digamma (real x)|) (digamma (real x))

theorem Low.trans {p q r : ℕ} (h : Low p q) (h' : Low q r) : Low p r := fun x m e t a b c d =>
  (Nat.lt_or_ge m q).elim (fun l => h x m e t a b c l) fun l => h' x m e t a b l d

/-- **The inputs below `2^-45`**, from the binade at `2^-46`. -/
theorem low_part {p r : ℕ} (H : z.sweep .low K Kt n e 18 u b top sizes hard cuts start stop = true) (mg : z.margin = byValue 22)
    (T : lowAll hard = true) (none : cuts.all (fun ex => ex.2.isEmpty) = true) (hp : start*2^u = p) (hr : stop*2^u = r) : Low p r := by
  obtain ⟨S1, -⟩ := sweep_sound (weighs_value mg) H
  intro x m q h hq h0 m0 m1
  by_cases l : m ∈ listed hard cuts
  · exact .inl (low_points T h hq h0 (listed_none none l))
  · have a := (S1 m (by omega) (by omega) l).1
    dsimp only [valueOf] at a
    rw [zero_add, Nat.cast_ofNat] at a
    exact .inr (low_away h hq a)

theorem Low.right (H : Low 0 (2^23)) (h0 : 0x200000 < x.toNat % 2^31) (h1 : x.toNat % 2^31 < 82*2^23) : Right x := by
  refine tiny_right h0 (by omega) fun m p h => H x m p h ?_ h0 (Nat.zero_le _) h.m1
  by_contra c
  have := h.field (by omega)
  have : 82 ≤ 127 - p := by omega
  omega

/-- **A binade between `2^-45` and `2^-26`**, for one sign. -/
theorem tiny_range (H : z.sweep k K Kt n e c u b top sizes hard cuts start stop = true) (mg : z.margin = byValue 12)
    (none : cuts.all (fun ex => ex.2.isEmpty) = true) (T : tinyAll neg c hard = true) (c0 : 1 ≤ c) (c1 : c < 38)
    (kn : (k = .low ∧ neg = false) ∨ (k = .left ∧ neg = true)) (hi : i < 2^23) (i0 : start*2^u ≤ i) (i1 : i < stop*2^u) :
    Right (word neg c i) := by
  obtain ⟨S1, -⟩ := sweep_sound (weighs_value mg) H
  have w := word_mod (neg := neg) (b := c) (by omega) hi
  have va : valueOf k (mag c i) = digamma (real (word neg c i)) := by
    rcases kn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [word_pos (by omega) hi]; rfl
    · rw [word_neg (by omega) hi]; rfl
  refine tiny_right (by omega) (by omega) fun m p _ => ?_
  by_cases l : i ∈ listed hard cuts
  · have t := List.all_eq_true.mp T i (listed_none none l)
    rw [forceWord_eq] at t
    exact .inl (tiny_or t)
  · have a := (S1 i i0 i1 l).1
    rw [zero_add, Nat.cast_ofNat, va] at a
    exact .inr a

end AsIfReal.Digamma
