import AsIfReal.Invsoftplus
import AsIf.MathCore.LogitWalk

/-! Correct rounding from a walk over the midpoints of the results, for a function that is about `log x` below 1/4 and any inverse of it.
The inverse, its maker and the arithmetic are parameters. The proof is the one of `invsoftplusf`. -/

namespace AsIfReal.Logit
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.Sweep (forceNat_eq)
open AsIf.Sigmoid1 (const Near Make Span coverOk_sound)
open AsIf.Invsoftplus (Walk beside apart codeOf)
open AsIf.Logit (Job backAt floorOf)
open AsIfReal.Invsoftplus (value_next real_value cut_own cut_code near_word power_const head_range beside_real apart_real gap_free
  code_of binadeOf cut_gap edge_low edge_high)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

variable {S L : ℝ → ℝ} {κ : ℝ}

/-- What the walk uses of the function `L < 0` and its inverse `S`. A change `d` of the argument moves `S` by a part of about `κ*d`, and
at least by `d/2`. -/
structure Inverse (S L : ℝ → ℝ) (κ : ℝ) : Prop where
  pos : ∀ {t : ℝ}, t < 0 → 0 < S t
  grow : ∀ {a b : ℝ}, a < b → b < 0 → S a*(1 + (b - a)/2) ≤ S b
  neg : ∀ {x : ℝ}, 0 < x → x ≤ 1/4 → L x < 0
  back : ∀ {x : ℝ}, 0 < x → x ≤ 1/4 → S (L x) = x
  close : ∀ {a b d : ℝ}, a < 0 → b < 0 → S a ≤ 1/4 → |a - b| ≤ d → d ≤ 1/2^20 → |S b - S a| ≤ κ*d*S a

theorem Inverse.lt (I : Inverse S L κ) {a b : ℝ} (h : a < b) (hb : b < 0) : S a < S b := by
  have p := mul_pos (I.pos (h.trans hb)) (sub_pos.mpr h)
  linarith [I.grow h hb]

theorem Inverse.le (I : Inverse S L κ) {a b : ℝ} (h : a ≤ b) (hb : b < 0) : S a ≤ S b := by
  rcases h.lt_or_eq with h | h
  · exact (I.lt h hb).le
  · rw [h]

/-- **The inverse, at the midpoints of the results.** -/
theorem back_makes {inv : ℕ → ℕ → ℕ → Make} (M : ∀ n d l, Makes (inv n d l) (fun t => t < 0) S) {g : ℕ} (hg : g ≤ 79) (u : ℤ) (n d l : ℕ) :
    Makes (backAt inv g u n d l) (fun X => X < 0) (fun X => S (X - 1/2^(g+1)) + 2^u) := by
  intro R z f hR h y hy neg
  unfold backAt at h
  have e : ((z - ((2^(79-g) : ℕ) : ℤ) : ℤ) : ℝ)/2^80 + y = z/2^80 + y - 1/2^(g+1) := by
    have : (2:ℝ)^80 = 2^(79-g)*2^(g+1) := by rw [← pow_add]; congr 1; omega
    rw [Int.cast_sub, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, sub_div, show (2:ℝ)^(79-g)/2^80 = 1/2^(g+1) by
      rw [this]; field_simp]
    ring
  have G : (0:ℝ) < 1/2^(g+1) := by positivity
  obtain ⟨m, k, hm, h⟩ := M n d l R _ _ hR h y hy (by rw [e]; linarith)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k0, h⟩ := h
  rw [e] at hm
  obtain ⟨m', hm', h⟩ := add_is hm (power_const k0 y) h
  exact ⟨m', k, by rw [add_div]; exact hm', h⟩

/-- The inverse at the midpoint after `c`, by one evaluation of the maker. -/
theorem at_real {J : Job} (M : ∀ n d l, Makes (J.inv n d l) (fun t => t < 0) S) {g c : ℕ} {f : Near → ℤ → Bool} (h1 : 2^23 ≤ c)
    (h2 : c/2^23 ≤ 149) (hg : g = 150 - c/2^23) (ok : J.at g (-((2^23 + c%2^23 : ℕ) : ℤ)) f = true) :
    ∃ m k, Is 0 m (S (-cut c)/2^k) ∧ f m k = true := by
  unfold Job.at at ok
  rw [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at ok
  obtain ⟨g79, ok⟩ := ok
  have e1 : (2:ℝ)^80 = 2^(80-g)*2^g := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℝ)^80 = 2^(79-g)*2^(g+1) := by rw [← pow_add]; congr 1; omega
  have e : ((-((2^23 + c%2^23 : ℕ) : ℤ)*((2^(80-g) : ℕ) : ℤ) - ((2^(79-g) : ℕ) : ℤ) : ℤ) : ℝ)/2^80 + 0 = -cut c := by
    rw [cut_code h1 h2 hg, Int.cast_sub, Int.cast_mul, add_zero, sub_div]
    congr 1
    · rw [Int.cast_natCast (2^(80-g)), Nat.cast_pow, Nat.cast_ofNat, e1]; field_simp
    · rw [Int.cast_natCast (2^(79-g)), Nat.cast_pow, Nat.cast_ofNat, e2]; field_simp
  obtain ⟨m, k, hm, ok⟩ := M 1 12 14 0 _ _ (Nat.zero_le _) ok 0 (by simp) (by rw [e]; exact neg_neg_of_pos (Asin.cut_pos c))
  exact ⟨m, k, by rwa [e] at hm, ok⟩

theorem edge_real {J : Job} (M : ∀ n d l, Makes (J.inv n d l) (fun t => t < 0) S) {q c v : ℕ} {over : Bool}
    (ok : J.edgeAt q c v over = true) :
    (over = true → (v:ℝ)/2^149*(q+1) ≤ S (-cut c)*q) ∧ (over = false → S (-cut c)*(q+1) ≤ (v:ℝ)/2^149*q) := by
  unfold Job.edgeAt at ok
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨⟨h1, h2⟩, ok⟩ := ok
  obtain ⟨m, k, hm, ok⟩ := at_real M h1 h2 rfl ok
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨-, k0⟩, ok⟩ := ok
  obtain ⟨lo, hi⟩ := head_range hm k0
  generalize S (-cut c) = S at *
  have T : (0:ℝ) < 2^349 := by positivity
  have V : (((v*2^200 : ℕ) : ℤ) : ℝ) = (v:ℝ)/2^149*2^349 := by push_cast; rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]; ring
  have q0 : (0:ℝ) ≤ q := by positivity
  constructor <;> intro o <;> subst o
  · rw [cond_t, decide_eq_true_eq] at ok
    have ok := (Int.cast_le (R := ℝ)).mpr ok
    rw [Int.cast_mul, V, Int.cast_mul, Int.cast_mul, Int.cast_sub] at ok
    have b := mul_le_mul_of_nonneg_right lo q0
    refine le_of_mul_le_mul_right ?_ T
    push_cast at ok b ⊢
    linarith
  · rw [cond_f, decide_eq_true_eq] at ok
    have ok := (Int.cast_le (R := ℝ)).mpr ok
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, V, Int.cast_add] at ok
    have b := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ q + 1)
    refine le_of_mul_le_mul_right ?_ T
    push_cast at ok b ⊢
    linarith

theorem beside_of {J : Job} {w : Walk} (h : J.settled w 0 w.r.skip.length = true) (len : w.r.skip.length ≤ w.words.length)
    {s : ℤ} (hs : (s - w.r.lo).toNat ∈ w.r.skip) (h1 : w.r.lo ≤ s) (h2 : s < w.r.hi) :
    ∃ z, J.besideOk w.r.g s z = true ∨ J.gapOk w.r.g s z = true := by
  unfold Job.settled at h
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_zip]; omega)] at h
  obtain ⟨n, hn, e⟩ := List.mem_iff_getElem.mp hs
  have mem : ((s - w.r.lo).toNat, w.words[n]'(by omega)) ∈ w.r.skip.zip w.words := by
    rw [← e]
    exact List.mem_iff_getElem.mpr ⟨n, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
  have ok := List.all_eq_true.mp h _ mem
  dsimp only at ok
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, show w.r.lo + ((s - w.r.lo).toNat : ℤ) = s by omega] at ok
  exact ⟨_, ok.resolve_left (by omega)⟩

/-- The midpoints on both sides of the result, seen from the inputs. -/
theorem between (I : Inverse S L κ) {X : ℝ} {y : W} {c : ℕ} (x0 : 0 < X) (x1 : X ≤ 1/4) (c0 : 0 < c) (c1 : c ≤ 0x7f800000)
    (hy : y.toNat = c) (lo : X < S (-cut (c-1))) (hi : S (-cut c) < X) : Nearest (-L X) y := by
  have n := I.neg x0 x1
  have b := I.back x0 x1
  refine AsIfReal.nearest_between (by omega) (by omega) ?_ ?_ <;> rw [hy] <;> by_contra h
  · have := I.le (show -cut (c-1) ≤ L X by linarith) n
    rw [b] at this; linarith
  · have := I.le (show L X ≤ -cut c by linarith) (neg_neg_of_pos (Asin.cut_pos c))
    rw [b] at this; linarith

/-- The binade of an input below 1/4. -/
theorem binade_bounds {x : W} (x0 : 0 < real x) (x1 : x.toNat < 0x3e800000) : binadeOf x < 124 ∧
    (floorOf (binadeOf x) : ℝ)/2^149 ≤ real x ∧ real x ≤ (floorOf (binadeOf x + 1) : ℝ)/2^149 := Invsoftplus.binade_bounds x0 x1

theorem quarter {x : W} (x1 : x.toNat < 0x3e800000) : real x < 1/4 := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [real_value (by omega), div_lt_iff₀ T]
  have a : value F.n x.toNat < value F.n 0x3e800000 := by
    refine Nat.lt_of_le_of_ne (value_le.mpr (by omega)) fun z => ?_
    have := value_le |>.mp (le_of_eq z.symm)
    omega
  rw [show value F.n 0x3e800000 = 2^147 by decide +kernel] at a
  have : (value F.n x.toNat : ℝ) < ((2^147 : ℕ) : ℝ) := by exact_mod_cast a
  exact this.trans_le (le_of_eq (by norm_num))

set_option maxHeartbeats 1000000 in
/-- **Correct rounding below 1/4**, from an absolute error bound of the unrounded result `V`, for a finished walk. `o` is the result of
the arithmetic. -/
theorem walk_rounds {J : Job} {edges : List ℕ} {walks : List (Walk × ℕ × ℕ)} (D : J.Done edges walks) (I : Inverse S L κ)
    (M : ∀ n d l, Makes (J.inv n d l) (fun t => t < 0) S) {o : W → W} (out : ∀ {x f}, J.out x f = true → f (o x) = true) (κ1 : 1 ≤ κ)
    {x : W} (x0 : 0 < real x) (x1 : x.toNat < 0x3e800000) (ordinary : x ∉ J.hard) {V E : ℝ}
    (N : Nearest V (o x &&& 0x7fffffff#32)) (near : |V - -L (real x)| ≤ E) (small : κ*E ≤ 1.0005*((J.loss (binadeOf x) : ℝ)/2^48)) :
    Nearest (-L (real x)) (o x &&& 0x7fffffff#32) := by
  by_cases far : ∀ i, E < |-L (real x) - cut i|
  · exact nearest_of_far N near far
  simp only [not_forall, not_lt] at far
  obtain ⟨c, hc⟩ := far
  have x4 := (quarter x1).le
  have Ln := I.neg x0 x4
  have Sx := I.back x0 x4
  obtain ⟨i124, b1, b2⟩ := binade_bounds x0 x1
  obtain ⟨i, hi⟩ : ∃ i, i = binadeOf x := ⟨_, rfl⟩
  rw [← hi] at i124 b1 b2 small
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (J.loss i : ℝ)/2^48 := ⟨_, rfl⟩
  rw [← hH] at small
  obtain ⟨l0, l1⟩ := D.loss i i124
  have H0 : 0 < H := by rw [hH]; have : (0:ℝ) < J.loss i := by exact_mod_cast l0
                        positivity
  have H1 : H ≤ 1/2^35 := by
    have : (J.loss i : ℝ) ≤ ((2^13 : ℕ) : ℝ) := by exact_mod_cast l1
    rw [hH, div_le_iff₀ (by positivity)]
    exact this.trans (le_of_eq (by norm_num))
  have E0 : 0 ≤ E := (abs_nonneg _).trans near
  have E1 : E ≤ 1/2^20 := by
    have : 1*E ≤ κ*E := mul_le_mul_of_nonneg_right κ1 E0
    norm_num at H1 small ⊢; linarith
  -- The input next to the midpoint.
  have cneg (i : ℕ) : -cut i < 0 := neg_neg_of_pos (Asin.cut_pos i)
  have cl := I.close (a := L (real x)) (b := -cut c) (d := E) Ln (cneg c) (by rw [Sx]; exact x4) (by
    rwa [show L (real x) - -cut c = -(-L (real x) - cut c) by ring, abs_neg]) E1
  rw [Sx] at cl
  have Hx : H*real x ≤ 1/2^35*real x := by gcongr
  have Kx : κ*E*real x ≤ 1.0005*H*real x := by gcongr
  have cl' := abs_le.mp (cl.trans (show κ*E*real x ≤ 1/2^34*real x by norm_num at Hx Kx ⊢; linarith))
  have mono {a b : ℕ} (h : a ≤ b) : S (-cut b) ≤ S (-cut a) := I.le (neg_le_neg (Asin.cut_mono h)) (cneg a)
  -- The code of the midpoint.
  obtain ⟨e1, e2⟩ := D.codes i (by omega)
  obtain ⟨e3, e4⟩ := D.codes (i+1) (by omega)
  have c2 : c < edges.getD i 0 := by
    by_contra n
    have a := (edge_real M (List.all_eq_true.mp D.below i (List.mem_range.mpr (by omega)))).2 rfl
    exact edge_low x0 a (mono (not_lt.mp n)) cl'.1 b1
  have c1 : edges.getD (i+1) 0 ≤ c := by
    by_contra n
    have a := (edge_real M (List.all_eq_true.mp D.above (i+1) (List.mem_range.mpr (by omega)))).1 rfl
    exact edge_high x0 a (mono (show c ≤ edges.getD (i+1) 0 - 1 by omega)) cl'.2 b2
  have h1 : 2^23 ≤ c := by omega
  have h2 : c/2^23 ≤ 149 := by omega
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (List.all_eq_true.mp D.cover i (List.mem_range.mpr i124)) c1 c2 rfl rfl
  rw [cond_t] at rlo rhi
  obtain ⟨w, mw, rfl⟩ := List.mem_map.mp mem
  obtain ⟨mw, hu⟩ := List.mem_filter.mp mw
  have hu : w.1.u = (i:ℤ) - 150 := eq_of_beq hu
  obtain ⟨swept, points⟩ := D.swept w mw
  have fit := List.all_eq_true.mp D.fit w mw
  obtain ⟨w, d, l⟩ := w
  dsimp only at *
  simp only [Job.fits, Bool.and_eq_true, Nat.ble_eq] at fit
  obtain ⟨⟨⟨sound, g79⟩, rel⟩, len⟩ := fit
  rw [hu, show ((i:ℤ) - 150 + 150).toNat = i by omega] at rel
  have rg' : w.r.g = 150 - c/2^23 := rg
  have code := code_of h1 h2 rg'
  by_cases sk : (-((2^23 + c%2^23 : ℕ) : ℤ) - w.r.lo).toNat ∈ w.r.skip
  · -- One evaluation.
    obtain ⟨z, ok⟩ := beside_of points len sk rlo rhi
    rcases ok with ok | ok
    swap
    · obtain ⟨m, k, hm, ok⟩ := at_real M h1 h2 rg' ok
      have close : |S (-cut c) - real x| ≤ 1/2^30*real x := by
        rw [abs_le]; constructor <;> norm_num at cl' ⊢ <;> linarith [cl'.1, cl'.2]
      rw [Bool.or_eq_true] at ok
      rcases ok with ok | ok <;> exact (gap_free hm ok (by omega) x0 close).elim
    unfold Job.besideOk at ok
    rw [forceNat_eq, code] at ok
    obtain ⟨m, k, hm, ok⟩ := at_real M h1 h2 rg' ok
    obtain ⟨T, hT⟩ : ∃ T, T = S (-cut c) := ⟨_, rfl⟩
    rw [← hT] at hm cl'
    have T0 : 0 < T := by rw [hT]; exact I.pos (cneg c)
    have nz : |T - real z| ≤ 1/2^28*real z := by
      cases t : J.hard.contains z
      · rw [t, cond_f] at ok
        have ok := out ok
        rw [Bool.and_eq_true] at ok
        exact (beside_real hm ok.2).1
      · rw [t, cond_t, Bool.or_eq_true] at ok
        rcases ok with ok | ok <;> exact (beside_real hm ok).1
    have nz' := abs_le.mp nz
    have z0 : 0 < real z := by
      by_contra n
      have := (abs_nonneg _).trans nz
      have : real z = 0 := by linarith
      rw [this] at nz'; linarith [nz'.2]
    have xz : x = z := by
      refine near_word (by omega) ((AsIfReal.Softsign.real_sign z).1 z0) ?_
      rw [abs_le]
      constructor <;> norm_num at nz' cl' ⊢ <;> linarith [nz'.1, nz'.2, cl'.1, cl'.2]
    subst xz
    rw [show J.hard.contains x = false by rw [Bool.eq_false_iff]; intro t; exact ordinary (List.contains_iff_mem.mp t), cond_f] at ok
    have ok := out ok
    rw [Bool.and_eq_true] at ok
    have hy : (o x &&& 0x7fffffff#32).toNat = (o x).toNat % 2^31 := AsIf.MathCore.mag_eq _
    -- One midpoint further, the inverse differs by a part of `2^-25`.
    have step {i : ℕ} (h : 0x3f800000 ≤ i) : S (-cut (i+1))*(1 + 1/2^25) ≤ S (-cut i) := by
      have g := cut_gap h
      have a := I.grow (a := -cut (i+1)) (b := -cut i) (by norm_num at g; linarith) (cneg i)
      have p := I.pos (cneg (i+1))
      refine le_trans (mul_le_mul_of_nonneg_left ?_ p.le) a
      norm_num at g ⊢; linarith
    rcases (beside_real hm ok.2).2 with ⟨a, b⟩ | ⟨a, b⟩
    · refine between I x0 x4 (Nat.succ_pos c) (by omega) (hy.trans b) (by rw [Nat.succ_sub_one, ← hT]; exact a) ?_
      by_contra n
      have st := step (i := c) (by omega)
      rw [← hT] at st
      have n := not_lt.mp n
      norm_num at st nz'; linarith [nz'.2]
    · refine between I x0 x4 (by omega) (by omega) (hy.trans b) ?_ (by rw [← hT]; exact a)
      by_contra n
      have st := step (i := c-1) (by omega)
      rw [Nat.sub_add_cancel (by omega), ← hT] at st
      have n := not_lt.mp n
      norm_num at st nz'; linarith [nz'.1]
  · -- The sweep.
    exfalso
    have G : (0:ℝ) < 2^w.r.g := by positivity
    obtain ⟨-, far⟩ := span_far (X := ((-((2^23 + c%2^23 : ℕ) : ℤ) : ℤ) : ℝ)/2^w.r.g) (back_makes M g79 w.u w.r.n d l) sound swept rlo rhi sk
      (by field_simp) (div_neg_of_neg_of_pos (by have : (0:ℝ) < ((2^23 + c%2^23 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                                                 rw [Int.cast_neg, Int.cast_natCast]; linarith) G)
    have far := far x.toNat
    rw [← cut_code h1 h2 rg', cut_own (by omega), show ((max (x.toNat/2^23) 1 : ℕ) - 151 : ℤ) = w.u by
      rw [hu, hi]; unfold binadeOf; omega, add_sub_add_right_eq_sub] at far
    have U : (0:ℝ) < 2^w.u := by positivity
    have S0 := I.pos (cneg c)
    generalize S (-cut c) = T at *
    have rl : H*1.001 ≤ w.r.rel/2^80 := by
      have : (J.loss i : ℝ)*2^32*1001 ≤ w.r.rel*1000 := by exact_mod_cast rel
      rw [hH, le_div_iff₀ (by positivity)]
      calc (J.loss i : ℝ)/2^48*1.001*2^80 = J.loss i*2^32*1001/1000 := by norm_num; ring
        _ ≤ _ := by linarith
    have a : H*1.001*T ≤ w.r.rel/2^80*(T + 2^w.u) := mul_le_mul rl (by linarith) S0.le (by positivity)
    have b : H*((1 - 1/2^34)*real x) ≤ H*T := by gcongr; linarith [cl'.1]
    have P := mul_pos H0 x0
    norm_num at a b Kx cl far; linarith

/-! ### The conditions, for functions whose inverse is known -/

/-- The upper bound of `Inverse`, for an inverse that grows at most like the exponential. -/
theorem of_step {S : ℝ → ℝ} (pos : ∀ t, 0 < S t) (step : ∀ {a b d}, 0 ≤ d → b ≤ a + d → S b ≤ exp d*S a) {a b d : ℝ}
    (h : |a - b| ≤ d) (d1 : d ≤ 1/2^20) : |S b - S a| ≤ 1.0001*d*S a := by
  have d0 := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have e := Invsoftplus.exp_near d0 d1
  have A := pos a
  have B := pos b
  have s1 := (step d0 (show b ≤ a + d by linarith)).trans (mul_le_mul_of_nonneg_right e A.le)
  have s2 := (step d0 (show a ≤ b + d by linarith)).trans (mul_le_mul_of_nonneg_right e B.le)
  have m1 : d*S b ≤ d*((1 + 1.00001*d)*S a) := by gcongr
  have m2 : d*(1.00001*d*S a) ≤ d*(1.00001*(1/2^20)*S a) := by gcongr
  have P := mul_nonneg d0 A.le
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- The bounds of `Inverse`, from the logarithmic derivative `r` of the inverse. -/
theorem of_rate {S r : ℝ → ℝ} (pos : ∀ {t}, t < 0 → 0 < S t) (deriv : ∀ {t}, t < 0 → HasDerivAt S (r t*S t) t)
    (low : ∀ {t}, t < 0 → 1/2 ≤ r t) {a b : ℝ} (h : a < b) (hb : b < 0) : S a*(1 + (b - a)/2) ≤ S b := by
  have p := pos (h.trans hb)
  -- `S t*exp(-(t - a)/2)` does not decrease.
  have mono : MonotoneOn (fun t => S t*exp (-((t - a)/2))) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · intro t ht
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (deriv (by linarith [ht.2])).continuousAt (by fun_prop))
    · intro t ht
      rw [interior_Icc] at ht
      exact ((deriv (by linarith [ht.2])).differentiableAt.mul (by fun_prop)).differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have t0 : t < 0 := by linarith [ht.2]
      have d1 : HasDerivAt (fun t => exp (-((t - a)/2))) (exp (-((t - a)/2))*(-(1/2))) t := by
        have : HasDerivAt (fun t => -((t - a)/2)) (-(1/2)) t := (((hasDerivAt_id t).sub_const a).div_const 2).neg
        exact this.exp
      have d2 : HasDerivAt (fun t => S t*exp (-((t - a)/2))) _ t := (deriv t0).mul d1
      rw [d2.deriv]
      have e : r t*S t*exp (-((t - a)/2)) + S t*(exp (-((t - a)/2))*(-(1/2))) = (r t - 1/2)*(S t*exp (-((t - a)/2))) := by ring
      rw [e]
      exact mul_nonneg (by linarith [low t0]) (mul_pos (pos t0) (exp_pos _)).le
  have m := mono (Set.left_mem_Icc.mpr h.le) (Set.right_mem_Icc.mpr h.le) h.le
  dsimp only at m
  rw [show -((a - a)/2) = 0 by ring, exp_zero, mul_one] at m
  have q := add_one_le_exp ((b - a)/2)
  calc S a*(1 + (b - a)/2) ≤ S a*exp ((b - a)/2) := by gcongr; linarith
    _ ≤ S b*exp (-((b - a)/2))*exp ((b - a)/2) := by gcongr
    _ = S b := by rw [mul_assoc, ← exp_add]; simp

end AsIfReal.Logit
