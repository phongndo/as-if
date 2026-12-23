import AsIfReal.BesselITiny
import AsIfReal.E1Log
import AsIf.MathCore.BesselKTrail

/-!
Horner's scheme on an interval: the errors follow the values of the partial sums instead of the sums of the absolute values.
-/

namespace AsIfReal.BesselK
open Real AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Erf AsIf.BesselK Softsign AsIfReal.Erf
open AsIf.BesselI (evalT)
open AsIfReal.BesselI (fit_ok fit_mono fit_dv fit_words)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Sums of pairs -/

set_option maxHeartbeats 1000000 in
theorem add_core {S T : DF} (o1 : Ok S) (o2 : Ok T) {C D : ℝ} (T1 : |dv S| ≤ C) (T2 : |dv T| ≤ (1+1/2^9)/2^24*C) (hi : C ≤ 2^60)
    (d : D ≤ |dv S + dv T|) (big : C ≤ 2^12*D) :
    Ok (asif_df_fast2sum (asif_df_fast2sum S.hi (fadd S.lo T.hi)).hi (fadd (asif_df_fast2sum S.hi (fadd S.lo T.hi)).lo T.lo)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans T1
  have D0 : 0 ≤ D := by linarith
  have t0 := abs_add_le (dv S) (dv T)
  have D1 : D ≤ 2^62 := by norm_num [-abs_nonneg] at *; linarith
  have S0 : 0.999*D ≤ |dv S| := by norm_num [-abs_nonneg] at *; linarith
  obtain ⟨a1, a2⟩ := parts_of o1
  obtain ⟨b1, b2⟩ := parts_of o2
  have t1 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl] at t1
  have s1 : 0.99*D ≤ |real S.hi| := by norm_num [-abs_nonneg] at *; linarith
  have s2 : |real S.hi| ≤ 5000*D := by norm_num [-abs_nonneg] at *; linarith
  have s3 : |real S.lo| ≤ D/2^10 := by norm_num [-abs_nonneg] at *; linarith
  have b3 : |real T.hi| ≤ D/2^10 := by norm_num [-abs_nonneg] at *; linarith
  have b4 : |real T.lo| ≤ D/2^10 := by norm_num [-abs_nonneg] at *; linarith
  clear a1 a2 b1 b2 t0 t1 T1 T2 S0 d big hi C0
  have t2 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have u1 : |real U| ≤ D/2^8 := by norm_num [-abs_nonneg] at *; linarith
  have t3 := abs_add_le (real S.hi) (real U)
  have t4 := abs_add_le (real S.hi + real U) (-real U)
  rw [add_neg_cancel_right, abs_neg] at t4
  obtain ⟨o3, e3⟩ := fast_real o1.hi f1 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)
  generalize asif_df_fast2sum S.hi U = V at *
  rw [← e3] at t3 t4
  obtain ⟨c1, c2⟩ := parts_of o3
  have t5 := abs_add_le (real V.hi) (real V.lo)
  rw [show real V.hi + real V.lo = dv V from rfl] at t5
  have v1 : 0.9*D ≤ |real V.hi| := by norm_num [-abs_nonneg] at *; linarith
  have v2 : |real V.hi| ≤ 6000*D := by norm_num [-abs_nonneg] at *; linarith
  have v3 : |real V.lo| ≤ D/2^8 := by norm_num [-abs_nonneg] at *; linarith
  clear c1 c2 t2 t3 t4 t5 d1 n1 e3 s1 s2 s3 b3 u1
  have t6 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o3.lo o2.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = W at *
  have t7 := abs_add_le (real V.hi) (real W)
  exact (fast_real o3.hi f2 (by norm_num [-abs_nonneg] at *; linarith) (by norm_num [-abs_nonneg] at *; linarith)).1

/-- A sum of two pairs is normalized unless it is much smaller than both. -/
theorem add_ok {r s : DF} {A B D : ℝ} (h : Fit A r) (g : Fit B s) (hi : A+B ≤ 2^60) (d : D ≤ |dv r + dv s|) (big : A+B ≤ 2^12*D) :
    Ok (asif_df_add r s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  have T1 := abs_add_le (real r.hi) (real s.hi)
  have T2 := abs_add_le (real r.lo) (real s.lo)
  have q0 := abs_nonneg (real r.hi)
  have q1 := abs_nonneg (real s.hi)
  obtain ⟨o1, e1⟩ := two_real h1 g1 (by norm_num [-abs_nonneg] at *; linarith)
  obtain ⟨o2, e2⟩ := two_real h2 g2 (by norm_num [-abs_nonneg] at *; linarith)
  have X : dv r + dv s = dv (asif_df_2sum r.hi s.hi) + dv (asif_df_2sum r.lo s.lo) := by rw [e1, e2]; unfold dv; ring
  rw [X] at d
  have k := add_core o1 o2 (C := A+B) (by rw [e1]; linarith) (by rw [e2]; linarith) hi d big
  clear T1 T2 q0 q1 o1 e1 o2 e2 X d
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum r.hi s.hi = p at *
  generalize asif_df_2sum r.lo s.lo = t at *
  exact k

/-- **The size of a sum** is close to its value, also when the high words cancel. -/
theorem add_size {r s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (lo : 1/2^60 ≤ A+B) (hi : A+B ≤ 2^60) :
    Fit (|dv r + dv s| *(1+1/2^20) + (A+B)/2^10) (asif_df_add r s) := by
  have e := (add_fit h g lo hi).2
  have n := abs_near e
  have x0 := abs_nonneg (dv r + dv s)
  obtain ⟨C, hC⟩ : ∃ C, C = A+B := ⟨_, rfl⟩
  rw [← hC] at lo hi e ⊢
  have C0 : 0 < C := lt_of_lt_of_le (by positivity) lo
  rcases le_total C (2^12*|dv r + dv s|) with c | c
  · have o := add_ok h g (by rw [← hC]; exact hi) le_rfl (by rw [← hC]; exact c)
    refine fit_mono (fit_ok o) ?_
    have p := (parts_of o).1
    generalize |dv r + dv s| = X at *
    generalize |dv (asif_df_add r s)| = Z at *
    norm_num [-abs_nonneg] at *; linarith
  · have t1 : |real r.hi + real s.hi| ≤ |dv r + dv s| + (1+1/2^9)/2^24*C := by
      have a := abs_add_le (dv r + dv s) (-(real r.lo + real s.lo))
      have b := abs_add_le (real r.lo) (real s.lo)
      rw [abs_neg, show dv r + dv s + -(real r.lo + real s.lo) = real r.hi + real s.hi by unfold dv; ring] at a
      have h4 := h.small
      have g4 := g.small
      rw [hC]; linarith
    obtain ⟨f1, f2, -, l⟩ := E1.add_any (L := (1+1/2^9)/2^24*C) h.hi h.lo g.hi g.lo (by
      have h4 := h.small
      have g4 := g.small
      rw [hC]; linarith) (by have := h.big; have := g.big; linarith) (by norm_num at *; linarith)
    have t2 := abs_add_le (dv (asif_df_add r s)) (-real (asif_df_add r s).lo)
    rw [abs_neg, show dv (asif_df_add r s) + -real (asif_df_add r s).lo = real (asif_df_add r s).hi by unfold dv; ring] at t2
    clear e h g
    generalize |dv r + dv s| = X at *
    generalize |real r.hi + real s.hi| = H at *
    exact ⟨f1, f2, by norm_num [-abs_nonneg] at *; linarith, by norm_num [-abs_nonneg] at *; linarith⟩

/-! ### Intervals -/

theorem larger_near {lo hi : ℚ} {x : ℝ} (a : (lo:ℝ) ≤ x) (b : x ≤ hi) : |x| ≤ ((larger lo hi : ℚ) : ℝ) := by
  unfold larger
  by_cases h : 0 ≤ lo+hi
  · rw [decide_eq_true h, Bool.cond_true, abs_le]
    have h : (0:ℝ) ≤ lo+hi := by exact_mod_cast h
    constructor <;> linarith
  · rw [decide_eq_false h, Bool.cond_false, abs_le]
    have h : (lo:ℝ)+hi < 0 := by exact_mod_cast not_le.mp h
    push_cast
    constructor <;> linarith

theorem least2_le (a b : ℚ) : least2 a b ≤ a ∧ least2 a b ≤ b := by
  unfold least2
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Bool.cond_true]; exact ⟨le_rfl, h⟩
  · rw [decide_eq_false h, Bool.cond_false]; exact ⟨(not_le.mp h).le, le_rfl⟩

theorem le_most2 (a b : ℚ) : a ≤ most2 a b ∧ b ≤ most2 a b := by
  unfold most2
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Bool.cond_true]; exact ⟨h, le_rfl⟩
  · rw [decide_eq_false h, Bool.cond_false]; exact ⟨le_rfl, (not_le.mp h).le⟩

/-- A product is between its values at the corners. -/
theorem corner {P Q lo hi : ℚ} {u r : ℝ} (p : (P:ℝ) ≤ u) (q : u ≤ Q) (a : (lo:ℝ) ≤ r) (b : r ≤ hi) :
    ((least2 (least2 (P*lo) (P*hi)) (least2 (Q*lo) (Q*hi)) : ℚ) : ℝ) ≤ u*r ∧
    u*r ≤ ((most2 (most2 (P*lo) (P*hi)) (most2 (Q*lo) (Q*hi)) : ℚ) : ℝ) := by
  constructor
  · obtain ⟨m1, m2⟩ := least2_le (least2 (P*lo) (P*hi)) (least2 (Q*lo) (Q*hi))
    obtain ⟨n1, n2⟩ := least2_le (P*lo) (P*hi)
    obtain ⟨n3, n4⟩ := least2_le (Q*lo) (Q*hi)
    generalize least2 (least2 (P*lo) (P*hi)) (least2 (Q*lo) (Q*hi)) = c at *
    have k1 : (c:ℝ) ≤ P*lo := by exact_mod_cast m1.trans n1
    have k2 : (c:ℝ) ≤ P*hi := by exact_mod_cast m1.trans n2
    have k3 : (c:ℝ) ≤ Q*lo := by exact_mod_cast m2.trans n3
    have k4 : (c:ℝ) ≤ Q*hi := by exact_mod_cast m2.trans n4
    have side {w : ℝ} (h1 : (c:ℝ) ≤ w*lo) (h2 : (c:ℝ) ≤ w*hi) : (c:ℝ) ≤ w*r := by
      rcases le_total 0 w with h | h
      · exact h1.trans (mul_le_mul_of_nonneg_left a h)
      · exact h2.trans (mul_le_mul_of_nonpos_left b h)
    rcases le_total 0 r with h | h
    · exact (side k1 k2).trans (mul_le_mul_of_nonneg_right p h)
    · exact (side k3 k4).trans (mul_le_mul_of_nonpos_right q h)
  · obtain ⟨m1, m2⟩ := le_most2 (most2 (P*lo) (P*hi)) (most2 (Q*lo) (Q*hi))
    obtain ⟨n1, n2⟩ := le_most2 (P*lo) (P*hi)
    obtain ⟨n3, n4⟩ := le_most2 (Q*lo) (Q*hi)
    generalize most2 (most2 (P*lo) (P*hi)) (most2 (Q*lo) (Q*hi)) = c at *
    have k1 : (P:ℝ)*lo ≤ c := by exact_mod_cast n1.trans m1
    have k2 : (P:ℝ)*hi ≤ c := by exact_mod_cast n2.trans m1
    have k3 : (Q:ℝ)*lo ≤ c := by exact_mod_cast n3.trans m2
    have k4 : (Q:ℝ)*hi ≤ c := by exact_mod_cast n4.trans m2
    have side {w : ℝ} (h1 : w*lo ≤ (c:ℝ)) (h2 : w*hi ≤ (c:ℝ)) : w*r ≤ (c:ℝ) := by
      rcases le_total 0 w with h | h
      · exact (mul_le_mul_of_nonneg_left b h).trans h2
      · exact (mul_le_mul_of_nonpos_left a h).trans h1
    rcases le_total 0 r with h | h
    · exact (mul_le_mul_of_nonneg_right q h).trans (side k3 k4)
    · exact (mul_le_mul_of_nonpos_right p h).trans (side k1 k2)

/-! ### Horner's scheme -/

theorem coef_real (c : DF) : ((coef c : ℚ) : ℝ) = dv c := by unfold AsIf.BesselK.coef dv real; push_cast; ring

theorem size_real (c : DF) : ((size c : ℚ) : ℝ) = |real c.hi| := by
  unfold size real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl

theorem trail_step (P Q : ℚ) (c d : DF) (l : List DF) : trail P Q (c::d::l) = (trail P Q (d::l)).step P Q c := rfl

theorem poly_one (c : DF) (u : ℝ) : Erf.poly [c] u = dv c := by
  change dv c + u*0 = _; rw [mul_zero, add_zero]

/-- The exact values. -/
theorem trail_range {P Q : ℚ} {u : ℝ} (p : (P:ℝ) ≤ u) (q : u ≤ Q) : ∀ {l : List DF}, l ≠ [] →
    ((trail P Q l).lo : ℝ) ≤ Erf.poly l u ∧ Erf.poly l u ≤ ((trail P Q l).hi : ℝ)
  | [], h => absurd rfl h
  | [c], _ => by
    rw [poly_one, ← coef_real]; exact ⟨le_rfl, le_rfl⟩
  | c::d::l, _ => by
    obtain ⟨a, b⟩ := trail_range p q (l := d::l) (List.cons_ne_nil _ _)
    obtain ⟨x, y⟩ := corner p q a b
    rw [trail_step]
    generalize trail P Q (d::l) = r at *
    change ((coef c + least2 (least2 (P*r.lo) (P*r.hi)) (least2 (Q*r.lo) (Q*r.hi)) : ℚ) : ℝ) ≤ dv c + u*Erf.poly (d::l) u ∧
      dv c + u*Erf.poly (d::l) u ≤ ((coef c + most2 (most2 (P*r.lo) (P*r.hi)) (most2 (Q*r.lo) (Q*r.hi)) : ℚ) : ℝ)
    rw [Rat.cast_add, Rat.cast_add, coef_real]
    exact ⟨by linarith, by linarith⟩

/-- The Lipschitz bound. -/
theorem trail_dev {P Q : ℚ} {u v : ℝ} (p : (P:ℝ) ≤ u) (q : u ≤ Q) (p' : (P:ℝ) ≤ v) (q' : v ≤ Q) : ∀ {l : List DF}, l ≠ [] →
    |Erf.poly l u - Erf.poly l v| ≤ ((trail P Q l).dev : ℝ)*|u-v|
  | [], h => absurd rfl h
  | [c], _ => by
    rw [poly_one, poly_one, _root_.sub_self, abs_zero]
    change 0 ≤ ((0:ℚ):ℝ)*_
    rw [Rat.cast_zero, zero_mul]
  | c::d::l, _ => by
    have ih := trail_dev p q p' q' (l := d::l) (List.cons_ne_nil _ _)
    obtain ⟨a, b⟩ := trail_range p' q' (l := d::l) (List.cons_ne_nil _ _)
    have L := larger_near a b
    have M := larger_near p q
    rw [trail_step]
    generalize trail P Q (d::l) = r at *
    change |dv c + u*Erf.poly (d::l) u - (dv c + v*Erf.poly (d::l) v)| ≤ ((larger r.lo r.hi + larger P Q*r.dev : ℚ) : ℝ)*_
    rw [show dv c + u*Erf.poly (d::l) u - (dv c + v*Erf.poly (d::l) v) =
      u*(Erf.poly (d::l) u - Erf.poly (d::l) v) + (u-v)*Erf.poly (d::l) v by ring]
    refine (abs_add_le _ _).trans ?_
    have h1 := mul_le_abs M ih
    have h2 := mul_le_abs (le_refl |u-v|) L
    push_cast
    linarith

/-- **The computed pair.** -/
theorem trail_near {P Q : ℚ} {w : DF} (F : Fit (1+1/2^17) w) (p : (P:ℝ) ≤ dv w) (q : dv w ≤ Q) : ∀ {l : List DF}, l ≠ [] →
    (trail P Q l).ok = true → Fit ((trail P Q l).fit : ℝ) (evalT l w) ∧ (1:ℝ)/2^50 ≤ ((trail P Q l).fit : ℝ) ∧
      |dv (evalT l w) - Erf.poly l (dv w)| ≤ ((trail P Q l).err : ℝ)
  | [], h, _ => absurd rfl h
  | [c], _, ok => by
    change (wordsOk c && decide (size c ≤ 2^20)) = true at ok
    rw [Bool.and_eq_true] at ok
    have G := fit_words ok.1
    have n := abs_nonneg (real c.hi)
    rw [poly_one]
    change Fit ((size c + 1/2^50 : ℚ) : ℝ) c ∧ 1/2^50 ≤ ((size c + 1/2^50 : ℚ) : ℝ) ∧ |dv c - dv c| ≤ ((0:ℚ):ℝ)
    rw [Rat.cast_add, size_real, _root_.sub_self, abs_zero, Rat.cast_zero]
    push_cast
    exact ⟨fit_mono G (by linarith [show (0:ℝ) < 1/2^50 by positivity]), by linarith, le_rfl⟩
  | c::d::l, _, ok => by
    have R := trail_range p q (l := c::d::l) (List.cons_ne_nil _ _)
    have M := larger_near p q
    have N := larger_near R.1 R.2
    rw [trail_step] at ok N ⊢
    have ih := trail_near F p q (l := d::l) (List.cons_ne_nil _ _)
    generalize trail P Q (d::l) = r at *
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = r.fit*(1+1/2^17) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |real c.hi| + m*(1+1/2^19) := ⟨_, rfl⟩
    have tq : ((size c + r.fit*(1+1/2^17)*(1+1/2^19) : ℚ) : ℝ) = t := by rw [ht, hm, ← size_real]; push_cast; ring
    change (r.ok && wordsOk c && decide (size c + r.fit*(1+1/2^17)*(1+1/2^19) ≤ 2^20)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨ok1, ok2⟩, ok3⟩ := ok
    have t1 : t ≤ 2^20 := by rw [← tq]; exact_mod_cast ok3
    obtain ⟨G, g0, e⟩ := ih ok1
    have W := fit_words ok2
    have n := abs_nonneg (real c.hi)
    have m0 : 1/2^50 ≤ m := by rw [hm]; norm_num at *; linarith
    have mt : m ≤ t := by rw [ht]; linarith [le_trans (show (0:ℝ) ≤ 1/2^50 by positivity) m0]
    obtain ⟨H, h⟩ := mul_fit G F (by rw [← hm]; norm_num at *; linarith) (by rw [← hm]; norm_num at *; linarith)
    rw [← hm] at H h
    have at0 : 1/2^60 ≤ |real c.hi| + m*(1+1/2^19) := by rw [← ht]; norm_num at *; linarith
    have at1 : |real c.hi| + m*(1+1/2^19) ≤ 2^60 := by rw [← ht]; norm_num at *; linarith
    have s := (add_fit W H at0 at1).2
    have z := add_size W H at0 at1
    rw [← ht] at s z
    have ev : evalT (c::d::l) w = asif_df_add c (asif_df_mul (evalT (d::l) w) w) := rfl
    have po : Erf.poly (c::d::l) (dv w) = dv c + dv w*Erf.poly (d::l) (dv w) := rfl
    rw [ev]
    rw [po] at N ⊢
    generalize evalT (d::l) w = v at *
    generalize Erf.poly (d::l) (dv w) = Z at *
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = r.err*larger P Q + (97/16*m + 193/64*t)/2^48 := ⟨_, rfl⟩
    have eq : (((r.step P Q c).err : ℚ) : ℝ) = E := by
      change ((r.err*larger P Q + (97/16*(r.fit*(1+1/2^17)) + 193/64*(size c + r.fit*(1+1/2^17)*(1+1/2^19)))/2^48 : ℚ) : ℝ) = E
      rw [hE, ht, hm, ← size_real]; push_cast; ring
    have k := mul_le_abs e M
    have both : |dv (asif_df_mul v w) - dv w*Z| ≤ r.err*larger P Q + 97/16*m/2^48 := by
      have := abs_add_le (dv (asif_df_mul v w) - dv v*dv w) ((dv v - Z)*dv w)
      rw [show dv (asif_df_mul v w) - dv v*dv w + (dv v - Z)*dv w = dv (asif_df_mul v w) - dv w*Z by ring] at this
      norm_num [-abs_nonneg] at *; linarith
    have fq : (((r.step P Q c).fit : ℚ) : ℝ) = ((larger (r.step P Q c).lo (r.step P Q c).hi : ℚ) + E)*(1+1/2^20) + t/2^10 + 1/2^50 := by
      rw [← eq, ← tq]
      change (((larger (r.step P Q c).lo (r.step P Q c).hi + (r.step P Q c).err)*(1+1/2^20) +
        (size c + r.fit*(1+1/2^17)*(1+1/2^19))/2^10 + 1/2^50 : ℚ) : ℝ) = _
      push_cast; ring
    rw [eq, fq]
    generalize ((larger (r.step P Q c).lo (r.step P Q c).hi : ℚ) : ℝ) = Λ at *
    have E0 : 0 ≤ E := by
      have := (abs_nonneg _).trans both
      rw [hE]; norm_num at *; linarith
    have x0 := (abs_nonneg _).trans N
    have X : |dv c + dv (asif_df_mul v w)| ≤ Λ + E := by
      have := abs_add_le (dv c + dv w*Z) (dv (asif_df_mul v w) - dv w*Z)
      rw [show dv c + dv w*Z + (dv (asif_df_mul v w) - dv w*Z) = dv c + dv (asif_df_mul v w) by ring] at this
      rw [hE]; norm_num [-abs_nonneg] at *; linarith
    refine ⟨fit_mono z ?_, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right X (show (0:ℝ) ≤ 1+1/2^20 by norm_num)
      linarith [show (0:ℝ) < 1/2^50 by positivity]
    · have : 0 ≤ (Λ+E)*(1+1/2^20) := by positivity
      have : 0 ≤ t/2^10 := div_nonneg (by linarith [show (0:ℝ) < 1/2^50 by positivity]) (by positivity)
      linarith
    · have := abs_add_le (dv (asif_df_add c (asif_df_mul v w)) - (dv c + dv (asif_df_mul v w))) (dv (asif_df_mul v w) - dv w*Z)
      rw [show dv (asif_df_add c (asif_df_mul v w)) - (dv c + dv (asif_df_mul v w)) + (dv (asif_df_mul v w) - dv w*Z) =
        dv (asif_df_add c (asif_df_mul v w)) - (dv c + dv w*Z) by ring] at this
      rw [hE]; norm_num [-abs_nonneg] at *; linarith

end AsIfReal.BesselK
