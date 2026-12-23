import AsIfReal.LambertWStart
import AsIfReal.LambertWGrid
import AsIfReal.LambertWLibrary
import AsIfReal.Expm1
import AsIf.MathCore.LambertWCover

/-!
From the runs to correct rounding. If a midpoint `m` separated `W(x)` from the last iterate, then
`x = W e^W` would be close to `m e^m`. The runs exclude that, or say on which side the iterate lies.
-/

namespace AsIfReal.LambertW
open AsIf AsIf.Lam AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIfReal.Softsign Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The relative error of the last iterate. -/
noncomputable def slack (V : ℝ) (e : ℕ) : ℝ := (1.0001*(23.1 + 5*2^e)/(1+V) + 3.21)/2^48

theorem final_near {x : W} (fx : finite x) (h1 : 0x32800000 ≤ x.toNat % 2^31) (h2 : x.toNat < 0xbebc5ab2)
    {e : ℕ} (he : e ≤ 7) (top : |lambertW (real x)| ≤ (1 - 1/2^20)*2^e) (side : e = 0 ∨ 0 ≤ lambertW (real x)) :
    finite (final x).hi ∧ finite (final x).lo ∧
    |real (final x).hi + real (final x).lo - lambertW (real x)| ≤ slack (lambertW (real x)) e*|lambertW (real x)| := by
  obtain ⟨dom, it⟩ := start fx h1 h2
  have hV := (lambertW_spec ((domain_iff fx).mpr h2)).2
  generalize lambertW (real x) = V at *
  have t := Iter.twice fx hV dom it
  rcases count_cases x with c | c
  · have r : final x = stepW x (stepW x (stepW x (stepW x ⟨guess x, 0x00000000#32⟩))) := by
      unfold final; rw [c]; rfl
    obtain ⟨o, b⟩ := Late.last fx hV dom (Late.next fx hV dom t) he top side
    rw [r]; exact ⟨o.hi, o.lo, b⟩
  · have r : final x = stepW x (stepW x (stepW x ⟨guess x, 0x00000000#32⟩)) := by
      unfold final; rw [c]; rfl
    obtain ⟨o, b⟩ := Late.last fx hV dom t he top side
    rw [r]; exact ⟨o.hi, o.lo, b⟩

/-- The size of the results. -/
theorem result_size {X V : ℝ} (hV : -1 ≤ V) (e : V*exp V = X) (hi : X ≤ 2^128) (small : 1/2^26 ≤ |X|) :
    0.99999998/2^26 ≤ |V| ∧ V ≤ 84.4 := by
  constructor
  · rcases le_total V 0 with n | p
    · have a : |X| ≤ |V| := by
        rw [← e, abs_mul, abs_of_pos (exp_pos V)]
        exact mul_le_of_le_one_right (abs_nonneg V) (exp_le_one_iff.mpr n)
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
    · rw [abs_of_nonneg p]
      by_contra c
      push Not at c
      have c1 : V < 1/2^26 := c.trans (by norm_num)
      have X0 : 0 ≤ X := by rw [← e]; positivity
      rw [abs_of_nonneg X0] at small
      have b := exp_bound_div_one_sub_of_interval p (c1.trans (by norm_num))
      have d : 1/(1 - V) ≤ 1.000000015 := by
        rw [div_le_iff₀ (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
      have : X ≤ 0.99999998/2^26*1.000000015 := by
        rw [← e]; exact mul_le_mul c.le (b.trans d) (exp_pos V).le (by norm_num)
      norm_num [-abs_nonneg, -abs_pos] at *; linarith
  · refine le_of_back (by norm_num) ?_ hV
    change V*exp V ≤ 84.4*exp 84.4
    rw [e]
    refine hi.trans ?_
    have a : (2:ℝ)^128 ≤ 84.4*(2.7182818^84*1.4) := by norm_num
    have b : (2.7182818:ℝ)^84 ≤ exp 84 := by
      rw [show (84:ℝ) = ((84:ℕ):ℝ) by norm_num, ← exp_one_pow]
      have := exp_one_gt_d9
      gcongr
      linarith
    have c : (1.4:ℝ) ≤ exp 0.4 := by have := add_one_le_exp (0.4:ℝ); linarith
    have d : exp 84.4 = exp 84*exp 0.4 := by rw [← exp_add]; norm_num
    rw [d]
    refine a.trans ?_
    gcongr

/-- `w * e^w` at two close points. -/
theorem close_back {V m κ : ℝ} (V1 : 1.2/2^12 ≤ 1+V) (side : |V| ≤ 1 ∨ 0 ≤ V) (V97 : V ≤ 97) (hm : -1 ≤ m)
    (κ0 : 0 ≤ κ) (small : (κ/(1+V) + 3.21)/2^48 ≤ 1/10^9) (near : |V - m| ≤ (κ/(1+V) + 3.21)/2^48*|V|) :
    2^48*|back V - back m| ≤ (κ + 3.21*(1+V))*(1 + 2/10^5)*|back m| := by
  have u0 : 0 < 1+V := lt_of_lt_of_le (by positivity) V1
  have v0 := abs_nonneg V
  have d0 := abs_nonneg (V - m)
  have m0 := abs_nonneg m
  have rough : |V - m| ≤ 1/10^9*|V| := near.trans (by gcongr)
  have V98 : |V| ≤ 97 := by
    rcases side with s | s
    · linarith
    · rwa [abs_of_nonneg s]
  have a : |V| ≤ (1 + 2/10^9)*|m| := by
    have := abs_sub_abs_le_abs_sub V m
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have b : |V - m| ≤ 1/10^7 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have c : |V - m| ≤ 1/10^5*(1+V) := by
    rcases side with s | s
    · norm_num [-abs_nonneg, -abs_pos] at *; linarith
    · rw [abs_of_nonneg s] at rough; norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have d := abs_le.mp c
  have E := exp_pos m
  have key : |back V - back m| ≤ (1+V)*(1 + 1/10^5)*(exp m*(1 + 2/10^7))*|V - m| := by
    rcases le_total V m with h | h
    · obtain ⟨p, q⟩ := back_slope (a := V) (b := m) (by linarith) h
      rw [abs_sub_comm, abs_of_nonneg p, abs_sub_comm V m, abs_of_nonneg (sub_nonneg.mpr h)]
      refine q.trans ?_
      have h' : 0 ≤ m - V := sub_nonneg.mpr h
      gcongr
      · linarith [d.1]
      · exact le_mul_of_one_le_right E.le (by norm_num)
    · obtain ⟨p, q⟩ := back_slope (a := m) (b := V) hm h
      rw [abs_of_nonneg p]
      have h' : 0 ≤ V - m := sub_nonneg.mpr h
      rw [abs_of_nonneg h'] at b ⊢
      refine q.trans ?_
      have ev : exp V ≤ exp m*(1 + 2/10^7) := by
        have r := exp_bound_div_one_sub_of_interval h' (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)
        have r' : 1/(1 - (V-m)) ≤ 1 + 2/10^7 := by
          rw [div_le_iff₀ (by norm_num [-abs_nonneg, -abs_pos] at *; linarith)]
          have : (V-m)*(V-m) ≤ 1/10^7*(V-m) := by gcongr
          norm_num [-abs_nonneg, -abs_pos] at *; linarith
        calc exp V = exp m*exp (V-m) := by rw [← exp_add]; congr 1; ring
          _ ≤ _ := by gcongr; exact r.trans r'
      have : 1 + V ≤ (1+V)*(1 + 1/10^5) := le_mul_of_one_le_right u0.le (by norm_num)
      gcongr
  have bm : |back m| = |m| * exp m := by unfold back; rw [abs_mul, abs_of_pos E]
  have F0 : 0 ≤ (κ/(1+V) + 3.21)/2^48 := by positivity
  have G0 : 0 ≤ κ + 3.21*(1+V) := by positivity
  rw [bm]
  calc 2^48*|back V - back m|
      ≤ 2^48*((1+V)*(1 + 1/10^5)*(exp m*(1 + 2/10^7))*((κ/(1+V) + 3.21)/2^48*((1 + 2/10^9)*|m|))) := by
        gcongr
        refine key.trans ?_
        gcongr
        exact near.trans (by gcongr)
    _ = (κ + 3.21*(1+V))*((1 + 1/10^5)*(1 + 2/10^7)*(1 + 2/10^9))*(|m| * exp m) := by field_simp
    _ ≤ (κ + 3.21*(1+V))*(1 + 2/10^5)*(|m| * exp m) := by
        gcongr
        norm_num

/-- A settled midpoint close to `W(x)` has the iterate on its right side. -/
theorem settled_side {x : W} {V m κ T : ℝ} (fx : finite x) (soft : x ∉ exempt) (e : back V = real x)
    (V1 : 1.2/2^12 ≤ 1+V) (side : |V| ≤ 1 ∨ 0 ≤ V) (V97 : V ≤ 97) (hm : -1 ≤ m) (ne : m ≠ 0) (κ0 : 0 ≤ κ)
    (small : (κ/(1+V) + 3.21)/2^48 ≤ 1/10^9) (near : |V - m| ≤ (κ/(1+V) + 3.21)/2^48*|V|)
    (hT : (κ + 3.21*(1+V))*(1 + 2/10^5) < T) (st : Settled exempt T m) :
    (m < V ∧ m < real (final x).hi + real (final x).lo) ∨
    (V < m ∧ real (final x).hi + real (final x).lo < m) := by
  have hV : -1 ≤ V := by
    have : (0:ℝ) < 1.2/2^12 := by positivity
    linarith
  rcases st x fx with a | a | a | a
  · exfalso
    have b := close_back V1 side V97 hm κ0 small near
    rw [e] at b
    have p : 0 < |back m| := by
      unfold back; rw [abs_pos]; exact mul_ne_zero ne (exp_pos m).ne'
    have := mul_lt_mul_of_pos_right hT p
    linarith
  · exact absurd a soft
  · exact .inl ⟨lt_of_back hV (by rw [e]; exact a.1) hm, a.2⟩
  · exact .inr ⟨lt_of_back hm (by rw [e]; exact a.1) hV, a.2⟩

/-! ### The facts of a run -/

theorem run_facts {u : Run} (ok : u.ok = true) {s : ℤ} (lo : u.w.lo ≤ s) (hi : s < u.w.hi) :
    u.e ≤ 7 ∧ ((u.w.point s : ℤ) : ℝ)/2^80 = (2*s+1)/2^(u.g+1) ∧
    (1.0112*((u.tol:ℝ)/10^5) ≤ (u.w.rel:ℝ)/4 - 0.813) ∧
    ((u.tol:ℝ)/10^5 = 1.0002*(23.1 + 5*2^u.e) + 1.60505*(2 + (u.top2:ℝ))) ∧
    ((0 < ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ∧ ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ≤ (1 - 1/2^19)*2^u.e ∧
        2*(((2*s+1 : ℤ) : ℝ)/2^(u.g+1)) ≤ u.top2 ∧ ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ≤ 84.5) ∨
      (((2*s+1 : ℤ) : ℝ)/2^(u.g+1) < 0 ∧ -1 ≤ ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ∧ u.e = 0 ∧ u.top2 = 0)) := by
  simp only [Run.ok, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨so, g1⟩, hh⟩, he⟩, hrel⟩, side⟩ := ok
  simp only [Walk.sound, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at so
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, -⟩, sg⟩ := so
  have P : (0:ℝ) < 2^(u.g+1) := by positivity
  refine ⟨he, ?_, ?_, ?_, ?_⟩
  · unfold Walk.point
    rw [hh, div_eq_div_iff (by positivity) P.ne']
    push_cast
    rw [show (2:ℝ)^80 = 2^(79-u.g)*2^(u.g+1) by rw [← pow_add]; congr 1; omega]
    ring
  · have : ((4*(10112*u.tol + 813*10^6) : ℕ) : ℝ) ≤ ((u.w.rel*10^9 : ℕ) : ℝ) := by exact_mod_cast hrel
    push_cast at this
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  · unfold Run.tol; push_cast; ring
  · rcases sg with p | n
    · rw [decide_eq_true p, cond_t, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at side
      obtain ⟨b1, b2⟩ := side
      have t2 : u.top2 = min (2^(u.e+1)) 169 := by unfold Run.top2; rw [decide_eq_true p, cond_t]
      have s1 : ((2*s+1 : ℤ) : ℝ) ≤ ((2*u.w.hi-1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
      have b1 : ((2*u.w.hi-1 : ℤ) : ℝ)*2^19 ≤ (2^19-1)*2^(u.g+1+u.e) := by exact_mod_cast b1
      have b2 : ((2*u.w.hi : ℤ) : ℝ) ≤ 169*2^u.g := by exact_mod_cast b2
      have s2 : ((2*u.w.hi-1 : ℤ) : ℝ) ≤ ((2*u.w.hi : ℤ) : ℝ) := by exact_mod_cast (by omega)
      left
      have m1 : ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ≤ (1 - 1/2^19)*2^u.e := by
        rw [div_le_iff₀ P]
        rw [pow_add] at b1
        have pp : (0:ℝ) < 2^(u.g+1)*2^u.e := by positivity
        have : ((1:ℝ) - 1/2^19)*2^u.e*2^(u.g+1) = (2^19-1)*(2^(u.g+1)*2^u.e)/2^19 := by ring
        rw [this, le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_right s1 (by positivity)).trans b1
      have m2 : ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) ≤ 84.5 := by
        rw [div_le_iff₀ P, pow_succ]; linarith
      refine ⟨div_pos (by exact_mod_cast (by omega)) P, m1, ?_, m2⟩
      rw [t2, Nat.cast_min, le_min_iff]
      generalize ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) = X at m1 m2 ⊢
      constructor
      · push_cast
        rw [pow_succ]
        have : (0:ℝ) < 2^u.e := by positivity
        norm_num at m1 ⊢; linarith
      · push_cast; linarith
    · rw [decide_eq_false (show ¬ 0 < u.w.lo by omega), cond_f, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        decide_eq_true_eq, decide_eq_true_eq] at side
      obtain ⟨⟨e0, l1⟩, g2⟩ := side
      right
      refine ⟨div_neg_of_neg_of_pos (by exact_mod_cast (by omega)) P, ?_, e0, ?_⟩
      · rw [le_div_iff₀ P]
        have a : ((-2^25 : ℤ) : ℝ) ≤ ((2*s+1 : ℤ) : ℝ) := by exact_mod_cast (by omega)
        have b : (2:ℝ)^25 ≤ 2^(u.g+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        push_cast at a ⊢
        linarith
      · unfold Run.top2; rw [decide_eq_false (show ¬ 0 < u.w.lo by omega), cond_f]

theorem run_settled {u : Run} (p : u.Proved) {s : ℤ} (lo : u.w.lo ≤ s) (hi : s < u.w.hi) :
    Settled exempt ((u.tol:ℝ)/10^5) (((u.w.point s : ℤ) : ℝ)/2^80) := by
  obtain ⟨he, pt, hrel, ht, side⟩ := run_facts p.ok lo hi
  have small : |((u.w.point s : ℤ) : ℝ)/2^80| ≤ 128 := by
    rw [pt, show (2*(s:ℝ)+1) = ((2*s+1 : ℤ) : ℝ) by push_cast; ring, abs_le]
    rcases side with ⟨a, -, -, b⟩ | ⟨a, b, -, -⟩ <;> constructor <;> linarith
  have T0 : 0 ≤ (u.tol:ℝ)/10^5 := by positivity
  have T1 : (u.tol:ℝ)/10^5 ≤ 2^12 := by
    rw [ht]
    have a : (2:ℝ)^u.e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
    have b : (u.top2:ℝ) ≤ 169 := by
      have : u.top2 ≤ 169 := by
        unfold Run.top2; cases decide (0 < u.w.lo)
        · rw [cond_f]; omega
        · rw [cond_t]; exact Nat.min_le_right _ _
      exact_mod_cast this
    norm_num at a ⊢; linarith
  by_cases soft : (s - u.w.lo).toNat ∈ u.w.skip
  · obtain ⟨l, names, items⟩ := p.items
    obtain ⟨c, i, cell, k⟩ := Walk.of_items names items lo hi soft
    refine of_item T1 small ?_ cell (fun x fx => library fx _ _) k
    intro z
    rw [z] at pt
    rcases side with ⟨a, -⟩ | ⟨a, -⟩
    · push_cast at a pt; rw [← pt] at a; simp at a
    · push_cast at a pt; rw [← pt] at a; simp at a
  · have so : u.w.sound = true := by
      have := p.ok
      simp only [Run.ok, Bool.and_eq_true] at this
      exact this.1.1.1.1.1
    obtain ⟨c, q, c1, c2, low, sep⟩ := Walk.clear so p.sweep lo hi soft
    intro x fx
    exact .inl (of_sweep small c1 c2 low sep hrel T0 (T1.trans (by norm_num)) fx)

/-- The run of a midpoint between the least and the greatest result. -/
theorem locate {l : List Run} (all : coverAll l = true) {i : ℕ} (lo : 0.999999979/2^26 ≤ cut i) (hi : cut i ≤ 84.41) :
    (∃ u ∈ l, ∃ s : ℤ, u.w.lo ≤ s ∧ s < u.w.hi ∧ ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) = cut i) ∧
    (cut i < 1 → ∃ u ∈ l, ∃ s : ℤ, u.w.lo ≤ s ∧ s < u.w.hi ∧ ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) = -cut i) := by
  obtain ⟨M, E, h, M1, -, M2⟩ := mid_spec i
  have c : cut i = (2*M+1)*2^E/2^150 := by unfold cut; rw [h]; push_cast; ring
  have E1 : 100 ≤ E := by
    by_contra n
    have a : (2:ℝ)^E ≤ 2^99 := pow_le_pow_right₀ (by norm_num) (by omega)
    have b : (M:ℝ) ≤ 2^24-1 := by
      have : M ≤ 2^24-1 := by omega
      have : (M:ℝ) ≤ ((2^24-1 : ℕ) : ℝ) := by exact_mod_cast this
      norm_num at this ⊢; linarith
    have : cut i ≤ (2*(2^24-1)+1)*2^99/2^150 := by rw [c]; gcongr
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have M2 : 2^23 ≤ M := M2.resolve_left (by omega)
  have Mr : (2:ℝ)^23 ≤ M := by exact_mod_cast M2
  have least {k : ℕ} (hk : k ≤ E) : (2^24+1)*2^k/2^150 ≤ cut i := by
    have a : (2:ℝ)^k ≤ 2^E := pow_le_pow_right₀ (by norm_num) hk
    rw [c]; gcongr; linarith
  have E2 : E ≤ 132 := by
    by_contra n
    have := least (show 133 ≤ E by omega)
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have eq : (2*(M:ℝ)+1)/2^(149-E+1) = cut i := by
    rw [c, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2; omega
  obtain ⟨p, n⟩ := coverAll_sound all (g := 149-E) (by omega) (by omega) M2 M1
  constructor
  · obtain ⟨u, hu, g, a, b⟩ := p (by
      intro g17
      have : E = 132 := by omega
      subst this
      have t : (2*(M:ℝ)+1)*2^132/2^150 ≤ 84.41 := by rw [← c]; exact hi
      have k : (2*(M:ℝ)+1)*2^132/2^150 = (2*(M:ℝ)+1)/2^18 := by ring
      rw [k, div_le_iff₀ (by positivity)] at t
      have k : (84.41:ℝ)*2^18 < 2*11075584 + 1 := by norm_num
      have t : (M:ℝ) < 11075584 := by linarith
      exact_mod_cast t)
    refine ⟨u, hu, M, a, b, ?_⟩
    rw [g, ← eq]; push_cast; rfl
  · intro one
    obtain ⟨u, hu, g, a, b⟩ := n (by
      by_contra k
      have := least (show 126 ≤ E by omega)
      norm_num [-abs_nonneg, -abs_pos] at *; linarith)
    refine ⟨u, hu, -(M:ℤ)-1, a, b, ?_⟩
    rw [g, ← eq]; push_cast; ring

/-- No midpoint separates the iterate from `W(x)`. -/
theorem same_side {l : List Run} (cover : coverAll l = true) (all : ∀ u ∈ l, u.Proved) {x : W} (fx : finite x)
    (h1 : 0x32800000 ≤ x.toNat % 2^31) (h2 : x.toNat < 0xbebc5ab2) (soft : x ∉ exempt) :
    finite (final x).hi ∧ finite (final x).lo ∧ lambertW (real x) ≠ 0 ∧
    |real (final x).hi + real (final x).lo - lambertW (real x)| ≤ 1/10^9*|lambertW (real x)| ∧ ∀ i,
    (cut i < |lambertW (real x)| ∧ cut i < |real (final x).hi + real (final x).lo|) ∨
    (|lambertW (real x)| < cut i ∧ |real (final x).hi + real (final x).lo| < cut i) := by
  obtain ⟨dom, -⟩ := start fx h1 h2
  obtain ⟨hV, e⟩ := lambertW_spec ((domain_iff fx).mpr h2)
  have low : 1/2^26 ≤ |real x| := by
    rw [Hypot1.abs_code, le_div_iff₀ (by positivity)]
    have : value F.n 0x32800000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr h1
    have : 2^123 ≤ value F.n (x.toNat % 2^31) := le_trans (by decide +kernel) this
    have : (2:ℝ)^123 ≤ value F.n (x.toNat % 2^31) := by exact_mod_cast this
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  obtain ⟨S1, S2⟩ := result_size hV e ((le_abs_self _).trans (real_top x fx)) low
  have fine := fun e he top side => final_near fx h1 h2 (e := e) he top side
  generalize lambertW (real x) = V at *
  have V0 : V ≠ 0 := by
    intro z; rw [z, abs_zero] at S1; norm_num at S1
  have avp : 0 < |V| := abs_pos.mpr V0
  have V1 := dom.low
  have u0 : 0 < 1+V := lt_of_lt_of_le (by positivity) V1
  -- The error for every admissible exponent.
  have tiny (k : ℕ) (hk : k ≤ 7) (side : k = 0 ∨ 0 ≤ V) : slack V k ≤ 1/10^9 := by
    unfold slack
    have p : (2:ℝ)^k ≤ 2^7 := pow_le_pow_right₀ (by norm_num) hk
    have : 1.0001*(23.1 + 5*2^k)/(1+V) ≤ 100000 := by
      rw [div_le_iff₀ u0]
      rcases side with z | z
      · subst z; norm_num [-abs_nonneg, -abs_pos] at *; linarith
      · norm_num [-abs_nonneg, -abs_pos] at *; linarith
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have big : (V < 0 → |V| ≤ (1 - 1/2^20)*2^0) ∧ (0 ≤ V → |V| ≤ (1 - 1/2^20)*2^7) := by
    constructor
    · intro n; rw [abs_of_neg n]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
    · intro n; rw [abs_of_nonneg n]; norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have rough : finite (final x).hi ∧ finite (final x).lo ∧
      |real (final x).hi + real (final x).lo - V| ≤ 1/10^9*|V| := by
    rcases lt_or_ge V 0 with n | n
    · obtain ⟨a, b, c⟩ := fine 0 (by norm_num) (big.1 n) (.inl rfl)
      exact ⟨a, b, c.trans (by gcongr; exact tiny 0 (by norm_num) (.inl rfl))⟩
    · obtain ⟨a, b, c⟩ := fine 7 le_rfl (big.2 n) (.inr n)
      exact ⟨a, b, c.trans (by gcongr; exact tiny 7 le_rfl (.inr n))⟩
  obtain ⟨f1, f2, rough⟩ := rough
  refine ⟨f1, f2, V0, rough, fun i => ?_⟩
  -- The sum has the sign of `V`.
  obtain ⟨w, hw⟩ : ∃ w, w = real (final x).hi + real (final x).lo := ⟨_, rfl⟩
  rw [← hw] at rough ⊢
  by_contra bad
  have between : |(|V|) - cut i| ≤ |w - V| := by
    have t := abs_abs_sub_abs_le w V
    have t := abs_le.mp t
    push Not at bad
    rw [abs_le]
    constructor
    · by_contra c
      push Not at c
      have := bad.2 (by linarith [abs_nonneg (w - V)])
      linarith [t.2]
    · by_contra c
      push Not at c
      have := bad.1 (by linarith [abs_nonneg (w - V)])
      linarith [t.1]
  have b1 := abs_le.mp (between.trans rough)
  have av : |V| ≤ 84.4 := by
    rcases lt_or_ge V 0 with n | n
    · rw [abs_of_neg n]; linarith
    · rwa [abs_of_nonneg n]
  obtain ⟨pos, neg⟩ := locate cover (i := i) (by norm_num [-abs_nonneg, -abs_pos] at *; linarith [b1.2]) (by norm_num [-abs_nonneg, -abs_pos] at *; linarith [b1.1])
  -- One run, for a midpoint of either sign.
  have run (m : ℝ) (hm : |V - m| ≤ |w - V|) (h : ∃ u ∈ l, ∃ s : ℤ, u.w.lo ≤ s ∧ s < u.w.hi ∧
      ((2*s+1 : ℤ) : ℝ)/2^(u.g+1) = m) (sign : (0 < V ∧ 0 < m) ∨ (V < 0 ∧ m < 0)) : (m < V ∧ m < w) ∨ (V < m ∧ w < m) := by
    obtain ⟨u, hu, s, lo, hi, hs⟩ := h
    have st := run_settled (all u hu) lo hi
    obtain ⟨he, pt, -, ht, facts⟩ := run_facts (all u hu).ok lo hi
    rw [pt, show (2*(s:ℝ)+1) = ((2*s+1 : ℤ) : ℝ) by push_cast; ring, hs] at st
    rw [hs] at facts
    have mv := abs_le.mp (hm.trans rough)
    have E1 : (1:ℝ) ≤ 2^u.e := one_le_pow₀ (by norm_num)
    have side : u.e = 0 ∨ 0 ≤ V := by
      rcases sign with s | s
      · exact .inr s.1.le
      · rcases facts with f | f
        · linarith [f.1]
        · exact .inl f.2.2.1
    have top : |V| ≤ (1 - 1/2^20)*2^u.e := by
      rcases sign with s | s
      · rcases facts with f | f
        · rw [abs_of_pos s.1] at mv ⊢
          have := f.2.1
          norm_num [-abs_nonneg, -abs_pos] at *; linarith [mv.1, mv.2]
        · linarith [f.1]
      · have := big.1 s.1
        rcases facts with f | f
        · linarith [f.1]
        · rw [f.2.2.1]; exact this
    have close := (fine u.e he top side).2.2
    rw [← hw] at close
    have close := hm.trans close
    have sl := tiny u.e he side
    unfold slack at close sl
    rw [hw]
    refine settled_side (T := (u.tol:ℝ)/10^5) fx soft e V1 ?_ (by linarith) ?_ ?_ (by positivity) sl close ?_ st
    · rcases sign with s | s
      · exact .inr s.1.le
      · left; have := big.1 s.1; norm_num [-abs_nonneg, -abs_pos] at *; linarith
    · rcases facts with f | f
      · linarith [f.1]
      · exact f.2.1
    · rcases sign with s | s
      · exact s.2.ne'
      · exact s.2.ne
    · rw [ht]
      rcases sign with s | s
      · rcases facts with f | f
        · have := f.2.2.1
          have := f.2.2.2
          rw [abs_of_pos s.1] at mv
          norm_num [-abs_nonneg, -abs_pos] at *; linarith [mv.1, mv.2]
        · linarith [f.1]
      · rcases facts with f | f
        · linarith [f.1]
        · rw [f.2.2.2]
          have := s.1
          norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have c0 : 0 < cut i := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [b1.2]
  have ww := abs_le.mp rough
  apply bad
  rcases lt_or_gt_of_ne V0 with n | p
  · rw [abs_of_neg n] at ww b1 between av ⊢
    have w0 : w < 0 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [ww.2]
    rw [abs_of_neg w0]
    have one : cut i < 1 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [b1.1]
    rcases run (-cut i) (by rw [show V - -cut i = -(-V - cut i) by ring, abs_neg]; exact between) (neg one)
      (.inr ⟨n, by linarith⟩) with ⟨a, b⟩ | ⟨a, b⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · rw [abs_of_pos p] at ww b1 between av ⊢
    have w0 : 0 < w := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [ww.1]
    rw [abs_of_pos w0]
    exact run (cut i) between pos (.inl ⟨p, c0⟩)

theorem nearest_move {v w : ℝ} {y : W} (h : Nearest v y) (same : ∀ i, (cut i < w ∧ cut i < v) ∨ (w < cut i ∧ v < cut i)) :
    Nearest w y := by
  refine ⟨h.1, fun i hi => ?_⟩
  rw [h.2 i hi]
  rcases same i with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl a, fun _ => .inl b⟩
  · constructor <;> rintro (c | c) <;> linarith

/-- **Correct rounding in the loop**, from the runs. -/
theorem ordinary_rounds {l : List Run} (cover : coverAll l = true) (all : ∀ u ∈ l, u.Proved) {x : W} (fx : finite x)
    (h1 : 0x32800000 ≤ x.toNat % 2^31) (h2 : x.toNat < 0xbebc5ab2) (soft : x ∉ exempt) :
    Rounds (lambertW (real x)) (outcome x) := by
  obtain ⟨f1, f2, V0, rough, same⟩ := same_side cover all fx h1 h2 soft
  generalize lambertW (real x) = V at *
  have r := abs_le.mp rough
  have avp : 0 < |V| := abs_pos.mpr V0
  have ne : real (final x).hi + real (final x).lo ≠ 0 := by
    intro z
    rw [z, zero_sub, abs_neg] at rough
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have R := nearest_sum f1 f2 ne
  change Rounds _ (outcome x) at R
  generalize real (final x).hi + real (final x).lo = w at *
  rcases lt_or_gt_of_ne V0 with n | p
  · rw [abs_of_neg n] at r same
    have w0 : w < 0 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [r.2]
    rw [abs_of_neg w0] at same
    rcases R with ⟨c, -⟩ | ⟨-, s, N⟩
    · linarith
    · exact .inr ⟨n, s, nearest_move N same⟩
  · rw [abs_of_pos p] at r same
    have w0 : 0 < w := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [r.1]
    rw [abs_of_pos w0] at same
    rcases R with ⟨-, N⟩ | ⟨c, -⟩
    · exact .inl ⟨p, nearest_move N same⟩
    · linarith

/-! ### The table -/

theorem cut_image {k : ℕ} (h : mid k % 2^70 = 0) : (((mid k/2^70 : ℕ) : ℤ) : ℝ)/2^80 = cut k := by
  have e : mid k = mid k/2^70*2^70 := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)).symm
  have e : (mid k : ℝ) = ((mid k/2^70 : ℕ) : ℝ)*2^70 := by exact_mod_cast e
  unfold cut
  rw [e, show (2:ℝ)^150 = 2^70*2^80 by rw [← pow_add], Int.cast_natCast]
  field_simp

theorem table_rounds {p : W × W} (ok : entryOk p = true) (one : p.2.toNat < 2^31 + 0x3f800000) (dom : -exp (-1) ≤ real p.1) :
    Rounds (lambertW (real p.1)) p.2 := by
  obtain ⟨hV, e⟩ := lambertW_spec dom
  change back _ = _ at e
  generalize lambertW (real p.1) = V at *
  simp only [entryOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨n0, n1⟩, d1⟩, d2⟩, fx⟩, big⟩, side⟩ := ok
  obtain ⟨n, hn⟩ : ∃ n, n = p.2.toNat % 2^31 := ⟨_, rfl⟩
  rw [← hn] at n0 n1 d1 d2 big side
  have big' : mid (n-1)/2^70 ≤ 2^87 := (Nat.div_le_div_right (mid_mono (by omega))).trans big
  have small {k : ℕ} (h : mid k/2^70 ≤ 2^87) : |(((mid k/2^70 : ℕ) : ℤ) : ℝ)/2^80| ≤ 128 := by
    have h : ((mid k/2^70 : ℕ) : ℝ) ≤ 2^87 := by exact_mod_cast h
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have small' {k : ℕ} (h : mid k/2^70 ≤ 2^87) : |((-(mid k/2^70 : ℕ) : ℤ) : ℝ)/2^80| ≤ 128 := by
    rw [Int.cast_neg, neg_div, abs_neg]; exact small h
  have below {Z v : ℤ} (hZ : |(Z:ℝ)/2^80| ≤ 128) (hv : v = val p.1) (h : imageBelow Z v = true) : back (Z/2^80) < real p.1 := by
    subst hv
    simp only [imageBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (image_side hZ h.1.1 h.1.2).1 h.2
  have above {Z v : ℤ} (hZ : |(Z:ℝ)/2^80| ≤ 128) (hv : v = val p.1) (h : imageAbove Z v = true) : real p.1 < back (Z/2^80) := by
    subst hv
    simp only [imageAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (image_side hZ h.1.1 h.1.2).2 h.2
  have T : (0:ℝ) < 2^149 := by positivity
  have c0 (k : ℕ) : 0 ≤ cut k := by unfold cut; positivity
  by_cases s : 2^31 ≤ p.2.toNat
  · rw [decide_eq_true s, cond_t] at side
    simp only [Bool.and_eq_true, decide_eq_true_eq] at side
    obtain ⟨⟨neg, a⟩, b⟩ := side
    have a := below (small' big) rfl a
    have b := above (small' big') rfl b
    rw [Int.cast_neg, neg_div, cut_image d2] at a
    rw [Int.cast_neg, neg_div, cut_image d1] at b
    have c1 : cut (n-1) ≤ 1 := by
      have : mid (n-1) ≤ mid 0x3f7fffff := mid_mono (by omega)
      have : mid (n-1) ≤ 2^150 := this.trans (by decide +kernel)
      unfold cut
      rw [div_le_one (by positivity)]
      exact_mod_cast this
    have hi : V < -cut (n-1) := lt_of_back (by linarith) (by rw [e]; exact b) hV
    have lo : -cut n < V := by
      by_cases k : cut n ≤ 1
      · exact lt_of_back hV (by rw [e]; exact a) (by linarith)
      · linarith
    refine .inr ⟨by linarith [c0 (n-1)], s, ?_⟩
    have m : (p.2 &&& 0x7fffffff#32).toNat = n := by rw [mag_eq, hn]
    exact nearest_between (by rw [m]; omega) (by rw [m]; exact n0) (by rw [m]; linarith) (by rw [m]; linarith)
  · rw [decide_eq_false s, cond_f] at side
    simp only [Bool.and_eq_true, decide_eq_true_eq] at side
    obtain ⟨⟨pos, a⟩, b⟩ := side
    have a := below (small big') rfl a
    have b := above (small big) rfl b
    rw [cut_image d1] at a
    rw [cut_image d2] at b
    have lo : cut (n-1) < V := lt_of_back hV (by rw [e]; exact a) (by linarith [c0 (n-1)])
    have hi : V < cut n := lt_of_back (by linarith [c0 n]) (by rw [e]; exact b) hV
    have m : p.2.toNat = n := by rw [hn]; omega
    exact .inl ⟨by linarith [c0 (n-1)], nearest_between (by rw [m]; omega) (by rw [m]; exact n0) (by rw [m]; exact lo)
      (by rw [m]; exact hi)⟩

/-! ### Tiny inputs -/

theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x32800000) (dom : -exp (-1) ≤ real x) :
    Rounds (lambertW (real x)) x := by
  obtain ⟨hV, e⟩ := lambertW_spec dom
  have small : |real x| < 1/2^26 := by
    rw [Hypot1.abs_code, div_lt_iff₀ (by positivity)]
    have : value F.n (x.toNat % 2^31) < value F.n 0x32800000 := value_strict h
    have : value F.n (x.toNat % 2^31) < 2^123 := this.trans_le (by decide +kernel)
    have : (value F.n (x.toNat % 2^31) : ℝ) < 2^123 := by exact_mod_cast this
    norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have pos : 0 < |real x| := by
    rw [Hypot1.abs_code]
    have : value F.n 0 < value F.n (x.toNat % 2^31) := value_strict (by omega)
    have : (0:ℝ) < value F.n (x.toNat % 2^31) := by exact_mod_cast (Nat.zero_le _).trans_lt this
    positivity
  refine AsIfReal.Expm1.rounds_self (by omega) (by omega) ?_
  generalize lambertW (real x) = V at *
  generalize real x = X at *
  have sx := abs_lt.mp small
  -- `V` is at most a tenth larger than `x`.
  have size : |V| ≤ 1.1*|X| := by
    rcases le_total 0 X with p | p
    · have V0 : 0 ≤ V := by
        by_contra c
        have := mul_neg_of_neg_of_pos (not_le.mp c) (exp_pos V)
        linarith
      rw [abs_of_nonneg p, abs_of_nonneg V0]
      have := mul_le_mul_of_nonneg_left (one_le_exp V0) V0
      linarith
    · have V0 : V ≤ 0 := by
        by_contra c
        have := mul_pos (not_le.mp c) (exp_pos V)
        linarith
      rw [abs_of_nonpos p, abs_of_nonpos V0]
      have a : 1.1*X ≤ V := by
        refine le_of_back hV ?_ (by norm_num [-abs_nonneg, -abs_pos] at *; linarith [sx.1])
        change _ ≤ V*exp V
        rw [e]; unfold back
        have x1 := add_one_le_exp (1.1*X)
        have x2 : 1/1.1 ≤ exp (1.1*X) := by norm_num [-abs_nonneg, -abs_pos] at *; linarith [sx.1]
        have := mul_le_mul_of_nonpos_left x2 (show 1.1*X ≤ 0 by linarith)
        calc 1.1*X*exp (1.1*X) ≤ 1.1*X*(1/1.1) := this
          _ = X := by ring
      linarith
  have v1 : |V| ≤ 1.1/2^26 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith
  have b := exp_bound (x := V) (v1.trans (by norm_num)) (show 0 < 2 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
  have b : |exp V - 1| ≤ 1.01*|V| := by
    have t := abs_add_le (exp V - (1 + V)) V
    rw [show exp V - (1 + V) + V = exp V - 1 by ring] at t
    have q : |V|^2 ≤ 1.1/2^26*|V| := by rw [pow_two]; gcongr
    have b : |exp V - (1 + V)| ≤ |V|^2 := by
      refine le_trans (le_of_eq ?_) (b.trans ?_)
      · congr 1; push_cast; ring
      · push_cast; norm_num; nlinarith [sq_nonneg |V|]
    norm_num [-abs_nonneg, -abs_pos] at *; linarith [abs_nonneg V]
  have d : V - X = -(V*(exp V - 1)) := by rw [← e]; ring
  rw [d, abs_neg, abs_mul]
  calc |V| * |exp V - 1| ≤ (1.1*|X|)*(1.01*(1.1/2^26)) := by
        gcongr
        exact b.trans (by gcongr)
    _ < |X|/2^25 := by norm_num [-abs_nonneg, -abs_pos] at *; linarith

end AsIfReal.LambertW
