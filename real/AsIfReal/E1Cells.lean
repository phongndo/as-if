import AsIfReal.E1Fun
import AsIfReal.ErfTools
import AsIfReal.Asin
import AsIf.MathCore.E1Cells

/-!
What the cells of `AsIf/MathCore/E1Cells.lean` prove about `E_1` and `G(x) = e^x*E_1(x)`: at an input that is not
listed, the function stays away from every rounding midpoint, and a listed input has the listed result.
-/

namespace AsIfReal.E1
open AsIf AsIf.MathCore AsIf.EFT.Lane Real Set
set_option maxRecDepth 10000
open AsIf.Erf (total)
open AsIf.Arc (lineFrom)
open AsIf.E1 (plus scaled times rise der Par Band Link residF residY residG nearOk nearOk_spec)
open AsIfReal.Erf (ev ev_int ev_line ev_total)

/-! ### Polynomials -/

theorem ev_plus (l r : List ℤ) (x : ℝ) : ev (plus l r) x = ev l x + ev r x := by
  induction l generalizing r with
  | nil => simp [plus, ev]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, ev]
    | cons b r => simp only [plus, ev, ih]; push_cast; ring

theorem ev_scaled (c : ℤ) (l : List ℤ) (x : ℝ) : ev (scaled c l) x = c*ev l x := by
  induction l with
  | nil => simp [scaled, ev]
  | cons a l ih => simp only [scaled, ev, ih]; push_cast; ring

theorem ev_times (l q : List ℤ) (x : ℝ) : ev (times l q) x = ev l x*ev q x := by
  induction l with
  | nil => simp [times, ev]
  | cons a l ih => simp only [times, ev_plus, ev_scaled, ev, ih]; push_cast; ring

theorem ev_rise (n : ℕ) (l : List ℤ) (x : ℝ) : ev (rise (n+1) l) x = ev (rise n l) x + ev l x := by
  induction l generalizing n with
  | nil => simp [rise, ev]
  | cons a l ih => simp only [rise, ev, ih (n+1)]; push_cast; ring

theorem ev_der (l : List ℤ) (x : ℝ) : ev (rise 0 l) x = x*ev (der l) x := by
  cases l with
  | nil => simp [rise, der, ev]
  | cons a l => simp only [rise, der, ev]; push_cast; ring

theorem hasDerivAt_ev (l : List ℤ) (x : ℝ) : HasDerivAt (ev l) (ev (der l) x) x := by
  induction l with
  | nil => simpa [ev, der] using hasDerivAt_const x (0:ℝ)
  | cons a l ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    have e : ev (der (a::l)) x = 1*ev l x + id x*ev (der l) x := by
      rw [show der (a::l) = rise (0+1) l from rfl, ev_rise, ev_der]; simp only [id]; ring
    rw [e]
    exact h

theorem ev_one (a : ℤ) (x : ℝ) : ev [a] x = a := by simp [ev]
theorem ev_two (a b : ℤ) (x : ℝ) : ev [a, b] x = a + x*b := by simp [ev]

/-! ### Differential inequalities -/

theorem down {f f' : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → HasDerivAt f (f' t) t)
    (h' : ∀ t, a ≤ t → t ≤ b → f' t ≤ 0) : f b ≤ f a := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht => (h t ht.1 ht.2).continuousAt.continuousWithinAt)
    (fun t ht => ?_) (fun t ht => ?_) (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab) ab
  · have := interior_subset ht
    exact (h t this.1 this.2).differentiableAt.differentiableWithinAt
  · have := interior_subset ht
    rw [(h t this.1 this.2).deriv]; exact h' t this.1 this.2

theorem change {f f' : ℝ → ℝ} {a b C : ℝ} (ab : a ≤ b) (h : ∀ t, a ≤ t → t ≤ b → HasDerivAt f (f' t) t)
    (h' : ∀ t, a ≤ t → t ≤ b → |f' t| ≤ C) : |f a - f b| ≤ C*(b-a) := by
  have one := down (f := fun t => f t - C*t) (f' := fun t => f' t - C) ab
    (fun t h1 h2 => ((h t h1 h2).sub ((hasDerivAt_id t).const_mul C)).congr_deriv (by ring))
    (fun t h1 h2 => by linarith [(abs_le.mp (h' t h1 h2)).2])
  have two := down (f := fun t => -f t - C*t) (f' := fun t => -f' t - C) ab
    (fun t h1 h2 => ((h t h1 h2).neg.sub ((hasDerivAt_id t).const_mul C)).congr_deriv (by ring))
    (fun t h1 h2 => by linarith [(abs_le.mp (h' t h1 h2)).1])
  rw [abs_le]; constructor <;> linarith

/-! ### Midpoints -/

/-- A midpoint is an odd multiple of half a spacing, or it lies outside the binade. -/
theorem cut_cases {e : ℕ} (i : ℕ) : (∃ z : ℤ, z % 2 = 1 ∧ cut i = z/2^AsIf.E1.half e) ∨
    cut i ≤ (1 - 1/2^25)/2^e ∨ 2*(1 + 1/2^25)/2^e ≤ cut i := by
  obtain ⟨M, E, eq, M1, -, h⟩ := mid_spec i
  have c : cut i = (2*M+1)*2^E/2^150 := by unfold cut; rw [eq]; push_cast; rfl
  have M1 : (M:ℝ) + 1 ≤ 2^24 := by exact_mod_cast M1
  have E0 : (0:ℝ) < 2^e := by positivity
  by_cases big : 126 ≤ e
  · have he : AsIf.E1.half e = 150 := by unfold AsIf.E1.half; omega
    rcases Nat.eq_zero_or_pos E with z | z
    · exact .inl ⟨2*M+1, by omega, by rw [c, z, he]; push_cast; ring⟩
    · have M2 : (2:ℝ)^23 ≤ M := by exact_mod_cast h.resolve_left (by omega)
      have E2 : (2:ℝ)^1 ≤ 2^E := pow_le_pow_right₀ (by norm_num) z
      have e2 : (2:ℝ)^126 ≤ 2^e := pow_le_pow_right₀ (by norm_num) big
      refine .inr (.inr ?_)
      calc (2:ℝ)*(1 + 1/2^25)/2^e ≤ 2*(1 + 1/2^25)/2^126 := by gcongr
        _ ≤ (2*(2:ℝ)^23+1)*2^1/2^150 := by norm_num
        _ ≤ (2*(M:ℝ)+1)*2^E/2^150 := by gcongr
        _ = cut i := c.symm
  · have he : AsIf.E1.half e = e+24 := by unfold AsIf.E1.half; omega
    rcases Nat.lt_trichotomy E (126-e) with l | l | l
    · refine .inr (.inl ?_)
      have E2 : (2:ℝ)^E ≤ 2^(125-e) := pow_le_pow_right₀ (by norm_num) (by omega)
      have s : (2:ℝ)^150 = 2^(125-e)*(2^25*2^e) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc cut i ≤ (2^25-1)*2^(125-e)/2^150 := by rw [c]; gcongr; linarith
        _ = (1 - 1/2^25)/2^e := by rw [s]; field_simp
    · refine .inl ⟨2*M+1, by omega, ?_⟩
      have s : (2:ℝ)^150 = 2^(126-e)*2^(e+24) := by rw [← pow_add]; congr 1; omega
      rw [c, l, he, s]; push_cast; field_simp
    · have M2 : (2:ℝ)^23 ≤ M := by exact_mod_cast h.resolve_left (by omega)
      have E2 : (2:ℝ)^(127-e) ≤ 2^E := pow_le_pow_right₀ (by norm_num) (by omega)
      have s : (2:ℝ)^150 = 2^(127-e)*(2^23*2^e) := by rw [← pow_add, ← pow_add]; congr 1; omega
      refine .inr (.inr ?_)
      calc (2:ℝ)*(1 + 1/2^25)/2^e ≤ (2*2^23+1)/(2^23*2^e) := by
            rw [div_le_div_iff₀ E0 (by positivity)]; nlinarith
        _ = (2*(2:ℝ)^23+1)*2^(127-e)/2^150 := by rw [s]; field_simp
        _ ≤ (2*(M:ℝ)+1)*2^E/2^150 := by gcongr
        _ = cut i := c.symm

/-- Every midpoint is further than `T/2^52*v` from `v`. -/
def Far (T v : ℝ) : Prop := ∀ i, T/2^52*v < |v - cut i|

theorem far_of {e : ℕ} {v T : ℝ} (_T0 : 0 ≤ T) (T1 : T ≤ 2^24) (lo : (1 - 1/2^36)/2^e ≤ v)
    (hi : v ≤ 2*(1 + 1/2^36)/2^e) (h : ∀ z : ℤ, z % 2 = 1 → T/2^52*v < |v - z/2^AsIf.E1.half e|) : Far T v := by
  intro i
  have p0 : (0:ℝ) < 1/2^e := by positivity
  rw [div_eq_mul_one_div] at lo hi
  have v0 : 0 < v := lt_of_lt_of_le (mul_pos (by norm_num) p0) lo
  have t : T/2^52*v ≤ 1/2^28*v := mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀] <;> norm_num; linarith) v0.le
  rcases cut_cases (e := e) i with ⟨z, hz, c⟩ | c | c
  · rw [c]; exact h z hz
  · rw [div_eq_mul_one_div] at c
    have := le_abs_self (v - cut i)
    generalize (1:ℝ)/2^e = p at *
    linarith
  · rw [div_eq_mul_one_div] at c
    have := neg_abs_le (v - cut i)
    generalize (1:ℝ)/2^e = p at *
    linarith

/-! ### One cell -/

theorem line_val {P : Par} {y : List ℤ} (len : y.length ≤ P.K+1) (m : ℤ) :
    ((Poly.eval (lineFrom P.r P.K y) m : ℤ) : ℝ) = 2^(P.r*P.K)*ev y (m/2^P.r) := by
  rw [← ev_int, ev_line _ _ _ _ len]

theorem low_bound {S W y β v : ℝ} (S0 : 0 < S) (W0 : 0 < W) (low : S*1099511627775 ≤ (y+β)*(W*2^40))
    (small : β*2^40 ≤ S*v+β) (near : y - β ≤ S*v) : (1 - 1/2^36)/W ≤ v := by
  rw [div_le_iff₀ W0]
  refine le_of_mul_le_mul_left ?_ S0
  have a := mul_le_mul_of_nonneg_right small W0.le
  have b := mul_le_mul_of_nonneg_right near W0.le
  linarith

theorem high_bound {S W y β v : ℝ} (S0 : 0 < S) (W0 : 0 < W) (high : (y-β)*(W*2^40) ≤ 2*(S*1099511627777))
    (small : β*2^40 ≤ S*v+β) (near : S*v ≤ y + β) : v ≤ 2*(1 + 1/2^36)/W := by
  rw [le_div_iff₀ W0]
  refine le_of_mul_le_mul_left ?_ S0
  have a := mul_le_mul_of_nonneg_right small W0.le
  have b := mul_le_mul_of_nonneg_right near W0.le
  linarith

theorem sep {E z : ℤ} {k U h t : ℕ} (le : h ≤ k+U) (H : 2^k*t ≤ (E - z*2^(k+U-h)).natAbs) {q : ℝ}
    (hE : (E:ℝ) = 2^k*q) : (t:ℝ) ≤ |q - 2^U*(z/2^h)| := by
  have a : ((2^k*t : ℕ) : ℝ) ≤ (((E - z*2^(k+U-h)).natAbs : ℕ) : ℝ) := by exact_mod_cast H
  rw [Nat.cast_natAbs, Int.cast_abs] at a
  push_cast at a
  have e : (2:ℝ)^(k+U-h) = 2^k*2^U/2^h := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_add, Nat.sub_add_cancel le]
  rw [hE, e, show 2^k*q - z*(2^k*2^U/2^h) = 2^k*(q - 2^U*(z/2^h)) by ring, abs_mul,
    abs_of_pos (show (0:ℝ) < 2^k by positivity)] at a
  exact le_of_mul_le_mul_left a (by positivity)

theorem apart {q S v β T k t : ℝ} (S0 : 0 < S) (h : t ≤ |q - S*k|) (n : |q - S*v| ≤ β)
    (ht : T/2^52*(S*v) + β < t) : T/2^52*v < |v - k| := by
  have : |q - S*k| ≤ |q - S*v| + S*|v-k| := by
    calc _ = |(q - S*v) + S*(v-k)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos S0]
  refine lt_of_mul_lt_mul_left ?_ S0.le
  linarith [show S*(T/2^52*v) = T/2^52*(S*v) by ring]

theorem floor_gt (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ)/b < ((a/b : ℕ) : ℝ) + 1 := by
  rw [div_lt_iff₀ (by exact_mod_cast hb)]
  have e := Nat.div_add_mod a b
  have l := Nat.mod_lt a hb
  have : a < (a/b+1)*b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  exact_mod_cast this

theorem floor_pow (a k : ℕ) : (a:ℝ)/2^k < ((a/2^k : ℕ) : ℝ) + 1 := by
  have := floor_gt a (b := 2^k) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at this

theorem tol_gt (P : Par) (y1 β : ℕ) {w : ℝ} (h : w ≤ y1+β) : (P.T:ℝ)/2^52*w + β < (P.tol y1 β : ℕ) := by
  have f := floor_pow (P.T*(y1+β)) 52
  rw [Nat.cast_mul, Nat.cast_add] at f
  have T0 : (0:ℝ) ≤ P.T/2^52 := by positivity
  have := mul_le_mul_of_nonneg_left h T0
  unfold Par.tol
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [show (P.T:ℝ)*(y1+β)/2^52 = P.T/2^52*(y1+β) by ring] at f
  linarith

/-- The listed word is the rounded value. -/
theorem listed_near {Z d w : ℕ} {E : ℤ} (h : nearOk Z E d w = true) {v : ℝ} (n : |(E:ℝ) - 2^Z*v| ≤ d) :
    Nearest v (BitVec.ofNat 32 w) := by
  obtain ⟨hZ, w0, w1, lo, hi⟩ := nearOk_spec h
  have tw : (BitVec.ofNat 32 w).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have scale (i : ℕ) : ((mid i*2^(Z-150) : ℕ) : ℝ) = 2^Z*cut i := by
    have : (2:ℝ)^Z = 2^(Z-150)*2^150 := by rw [← pow_add]; congr 1; omega
    unfold cut; rw [this]; push_cast; field_simp
  have lo : ((mid (w-1)*2^(Z-150) : ℕ) : ℝ) + d < E := by exact_mod_cast lo
  have hi : (E:ℝ) + d < ((mid w*2^(Z-150) : ℕ) : ℝ) := by exact_mod_cast hi
  rw [scale] at lo hi
  have n := abs_le.mp n
  have Z0 : (0:ℝ) ≤ 2^Z := by positivity
  refine nearest_between (by omega) (by omega) ?_ ?_ <;> rw [tw]
  · exact lt_of_mul_lt_mul_left (by linarith) Z0
  · exact lt_of_mul_lt_mul_left (by linarith) Z0

/-- **A cell of inputs.** `V` is the function in the variable of the cell. -/
theorem band_far {P : Par} {list : List (ℕ × ℕ)} {skip : List ℕ} {y : List ℤ} {X e c y0 y1 β : ℕ}
    (B : Band P list skip y X e c y0 y1 β) (T1 : P.T ≤ 2^24) (X1 : 1 ≤ X) (sk : ∀ n ∈ skip, ∃ w, (n, w) ∈ list)
    {V : ℝ → ℝ} (anti : ∀ s t : ℝ, -1 ≤ s → s ≤ t → t ≤ 0 → V t ≤ V s)
    (near : ∀ t : ℝ, -1 ≤ t → t ≤ 0 → |ev y t - 2^P.U*V t| ≤ β) (h0 : ev y 0 = y0) (h1 : ev y (-1) = y1)
    {j : ℕ} (hj : j < 2^P.r) :
    (∃ w, (X*2^P.r - 2^P.r + j, w) ∈ list ∧ Nearest (V (((j:ℝ) - 2^P.r)/2^P.r)) (BitVec.ofNat 32 w)) ∨
    (X*2^P.r - 2^P.r + j ∉ skip ∧ Far P.T (V (((j:ℝ) - 2^P.r)/2^P.r))) := by
  have N0 : (0:ℝ) < 2^P.r := by positivity
  have place {i : ℕ} (hi : i ≤ 2^P.r) : -1 ≤ ((i:ℝ) - 2^P.r)/2^P.r ∧ ((i:ℝ) - 2^P.r)/2^P.r ≤ 0 := by
    have : (i:ℝ) ≤ 2^P.r := by exact_mod_cast hi
    have i0 := Nat.cast_nonneg (α := ℝ) i
    exact ⟨by rw [le_div_iff₀ N0]; linarith, div_nonpos_of_nonpos_of_nonneg (by linarith) N0.le⟩
  have cast (i : ℕ) : (((i:ℤ) - ((2^P.r : ℕ) : ℤ) : ℤ) : ℝ) = (i:ℝ) - 2^P.r := by push_cast; rfl
  have t := place hj.le
  have nt := near _ t.1 t.2
  have large : 2^P.r ≤ X*2^P.r := Nat.le_mul_of_pos_left _ X1
  by_cases hs : X*2^P.r - 2^P.r + j ∈ skip
  · obtain ⟨w, hw⟩ := sk _ hs
    refine .inl ⟨w, hw, ?_⟩
    have ok := B.listed _ w hw (by omega) (by omega)
    rw [show ((X*2^P.r - 2^P.r + j : ℕ) : ℤ) - ((X*2^P.r : ℕ) : ℤ) = (j:ℤ) - ((2^P.r : ℕ) : ℤ) by omega] at ok
    refine listed_near ok ?_
    rw [line_val B.len, cast, pow_add, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    push_cast
    exact mul_le_mul_of_nonneg_left nt (by positivity)
  · refine .inr ⟨hs, ?_⟩
    have S0 : (0:ℝ) < 2^P.U := by positivity
    have W0 : (0:ℝ) < 2^e := by positivity
    have v0 := abs_le.mp (near 0 (by norm_num) le_rfl)
    have v1 := abs_le.mp (near (-1) le_rfl (by norm_num))
    rw [h0] at v0
    rw [h1] at v1
    have T1 : (P.T:ℝ) ≤ 2^24 := by exact_mod_cast T1
    have top := mul_le_mul_of_nonneg_left (anti (-1) _ le_rfl t.1 t.2) S0.le
    have bot := mul_le_mul_of_nonneg_left (anti _ 0 t.1 t.2 le_rfl) S0.le
    have small : (β:ℝ)*2^40 ≤ y0 := by exact_mod_cast B.small
    have β0 := Nat.cast_nonneg (α := ℝ) β
    have two : (2:ℝ)^(e+40) = 2^e*2^40 := pow_add _ _ _
    have dist {h : ℕ} {z : ℤ} (q : h ≤ P.r*P.K + P.U ∧ 2^(P.r*P.K)*P.tol y1 β ≤
        (Poly.eval (lineFrom P.r P.K y) ((j:ℤ) - ((2^P.r : ℕ) : ℤ)) - z*2^(P.r*P.K + P.U - h)).natAbs) :
        (P.T:ℝ)/2^52*V (((j:ℝ) - 2^P.r)/2^P.r) < |V (((j:ℝ) - 2^P.r)/2^P.r) - z/2^h| := by
      have := sep q.1 q.2 (line_val B.len _)
      rw [cast] at this
      exact apart S0 this nt (tol_gt P y1 β (by linarith))
    by_cases hc : j < c
    · -- the upper binade
      have ne : c ≠ 0 := by omega
      have half2 : (2:ℝ)^e = 2*2^(e-1) := by rw [← pow_succ']; congr 1; have := B.e1; omega
      obtain ⟨cl, -⟩ := B.cut ne
      have cl : (((2*(2^(P.r*P.K)*(2^P.U*1099511627775)) : ℕ) : ℤ) : ℝ) ≤
          (((Poly.eval (lineFrom P.r P.K y) ((c:ℤ) - 1 - ((2^P.r : ℕ) : ℤ)) + ((2^(P.r*P.K)*β : ℕ) : ℤ))*
            ((2^(e+40) : ℕ) : ℤ) : ℤ) : ℝ) := by exact_mod_cast cl
      rw [Int.cast_mul, Int.cast_add, line_val B.len,
        show (c:ℤ) - 1 - ((2^P.r : ℕ) : ℤ) = ((c-1 : ℕ) : ℤ) - ((2^P.r : ℕ) : ℤ) by omega, cast] at cl
      have pc := place (i := c-1) (by have := B.le; omega)
      have nc := abs_le.mp (near _ pc.1 pc.2)
      have ord : ((j:ℝ) - 2^P.r)/2^P.r ≤ (((c-1 : ℕ) : ℝ) - 2^P.r)/2^P.r := by
        have : (j:ℝ) ≤ ((c-1 : ℕ) : ℝ) := by exact_mod_cast (show j ≤ c-1 by omega)
        gcongr
      have mc := mul_le_mul_of_nonneg_left (anti _ _ t.1 ord pc.2) S0.le
      have hi : ((((y1+β)*2^(e+40) : ℕ)) : ℝ) ≤ ((4*(2^P.U*1099511627777) : ℕ) : ℝ) := by
        have := B.high
        rw [show Nat.beq c 0 = false from Bool.eq_false_iff.mpr fun h => ne (Nat.eq_of_beq_eq_true h), Bool.cond_false] at this
        exact_mod_cast this
      push_cast at cl hi
      rw [two, half2] at cl hi
      generalize ev y ((((c-1 : ℕ) : ℝ) - 2^P.r)/2^P.r) = q at cl nc
      have cl : 2^P.U*1099511627775 ≤ (q+β)*(2^(e-1)*2^40) := by
        refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2*2^(P.r*P.K) by positivity)
        linarith
      refine far_of (e := e-1) (by positivity) T1 (low_bound S0 (by positivity) cl (by linarith) (by linarith))
        (high_bound (y := y1) (β := β) S0 (by positivity) ?_ (by linarith) (by linarith)) fun z hz => dist (B.up j hc hs z hz)
      have : (0:ℝ) ≤ β*(2^(e-1)*2^40) := by positivity
      linarith
    · -- the lower binade
      have lo : (2:ℝ)^P.U*1099511627775 ≤ (y0+β)*2^(e+40) := by exact_mod_cast B.low
      rw [two] at lo
      refine far_of (e := e) (by positivity) T1 (low_bound (y := y0) S0 W0 lo (by linarith) (by linarith)) ?_
        fun z hz => dist (B.down j (by omega) hj hs z hz)
      by_cases ne : c = 0
      · have hi : ((((y1+β)*2^(e+40) : ℕ)) : ℝ) ≤ ((2*(2^P.U*1099511627777) : ℕ) : ℝ) := by
          have := B.high
          rw [ne, show Nat.beq 0 0 = true from rfl, Bool.cond_true] at this
          exact_mod_cast this
        push_cast at hi
        rw [two] at hi
        refine high_bound (y := y1) (β := β) S0 W0 ?_ (by linarith) (by linarith)
        have : (0:ℝ) ≤ β*(2^e*2^40) := by positivity
        linarith
      · obtain ⟨-, ch⟩ := B.cut ne
        have ch : (((Poly.eval (lineFrom P.r P.K y) ((c:ℤ) - ((2^P.r : ℕ) : ℤ)) - ((2^(P.r*P.K)*β : ℕ) : ℤ))*
            ((2^(e+40) : ℕ) : ℤ) : ℤ) : ℝ) ≤ (((2*(2^(P.r*P.K)*(2^P.U*1099511627777)) : ℕ) : ℤ) : ℝ) := by
          exact_mod_cast ch
        rw [Int.cast_mul, Int.cast_sub, line_val B.len, cast] at ch
        have pc := place (i := c) B.le
        have nc := abs_le.mp (near _ pc.1 pc.2)
        have ord : ((c:ℝ) - 2^P.r)/2^P.r ≤ ((j:ℝ) - 2^P.r)/2^P.r := by
          have : (c:ℝ) ≤ j := by exact_mod_cast (show c ≤ j by omega)
          gcongr
        have mc := mul_le_mul_of_nonneg_left (anti _ _ pc.1 ord t.2) S0.le
        push_cast at ch
        rw [two] at ch
        generalize ev y (((c:ℝ) - 2^P.r)/2^P.r) = q at ch nc
        refine high_bound (y := q) (β := β) S0 W0 ?_ (by linarith) (by linarith)
        refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 2^(P.r*P.K) by positivity)
        linarith

/-! ### The walk for `E_1` -/

theorem inside {X : ℕ} (X2 : 2 ≤ X) {G t : ℝ} (G0 : 0 < G) (h1 : -1 ≤ t) (h2 : t ≤ 0) :
    0 < ((X:ℝ)+t)/G ∧ ((X:ℝ)+t)/G ≤ X/G := by
  have X2 : (2:ℝ) ≤ X := by exact_mod_cast X2
  exact ⟨div_pos (by linarith) G0, by gcongr; linarith⟩

/-- `f` is `e^-x/x` and `y` is `E_1 x`, up to a relative error of `κ/2^66`, in units of `2^-U`. -/
def Holds (U : ℕ) (b : ℝ) (f y κ : ℕ) : Prop :=
  |b*exp b*f - 2^U| ≤ κ/2^66*2^U ∧ |(y:ℝ) - 2^U*E1 b| ≤ κ/2^66*(2^U*E1 b)

theorem alg_up {G : ℝ} (X s q f f' : ℝ) (G0 : G ≠ 0) : (1/G*q + (X+s)/G*(q*(1/G)))*f + (X+s)/G*q*f' =
    q/(G*G)*((X+s)*G*f' + (G+X+s)*f) := by
  field_simp
  ring

theorem up_cell {P : Par} {X f y κ f1 y1 : ℕ} (g1 : 1 ≤ P.g) (L : Link P X f y κ f1 y1) (h : Holds P.U (X/2^P.g) f y κ)
    {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) :
    |((X:ℝ)+t)/2^P.g*exp (((X:ℝ)+t)/2^P.g)*ev (P.polyF X f) t - 2^P.U| ≤ ((κ:ℝ)+2)/2^66*2^P.U ∧
    |ev (P.polyY X f y) t - 2^P.U*E1 (((X:ℝ)+t)/2^P.g)| ≤ ((κ:ℝ)+2)/2^66*(2^P.U*E1 (((X:ℝ)+t)/2^P.g)) := by
  obtain ⟨hf, hy⟩ := h
  have G0 : (0:ℝ) < 2^P.g := by positivity
  have G2 : (2:ℝ) ≤ 2^P.g := by simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) g1
  have S0 : (0:ℝ) < 2^P.U := by positivity
  have F0 : ev (P.polyF X f) 0 = f := by
    unfold Par.polyF; cases P.K-1 <;> simp [AsIf.E1.grow, ev]
  have Y0 : ev (P.polyY X f y) 0 = y := by simp [Par.polyY, ev]
  have rf := L.resF
  have ry := L.resY
  have κ1 : (κ:ℝ) ≤ 2^40 := by exact_mod_cast L.κ1
  have κ0 := Nat.cast_nonneg (α := ℝ) κ
  have f0 : (1:ℝ) ≤ f := by exact_mod_cast L.f0
  generalize P.polyF X f = F at *
  generalize P.polyY X f y = Y at *
  have X2 : (2:ℝ) ≤ X := by exact_mod_cast L.X2
  have in' {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) := inside L.X2 G0 h1 h2
  have b0 : 0 < (X:ℝ)/2^P.g := by positivity
  have dx (t : ℝ) : HasDerivAt (fun t : ℝ => ((X:ℝ)+t)/2^P.g) (1/2^P.g) t :=
    ((hasDerivAt_id t).const_add (X:ℝ)).div_const _
  -- the factor `b*e^b*f`
  have H0 : (X:ℝ)/2^P.g*exp (X/2^P.g)*f ≤ (1 + 1/2^26)*2^P.U := by
    have := (abs_le.mp hf).2
    have : (κ:ℝ)/2^66*2^P.U ≤ 1/2^26*2^P.U := by
      have : (κ:ℝ)/2^66 ≤ 1/2^26 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact mul_le_mul_of_nonneg_right this S0.le
    linarith
  have part {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) :
      |((X:ℝ)+t)/2^P.g*exp (((X:ℝ)+t)/2^P.g)*ev F t - 2^P.U| ≤ ((κ:ℝ)+3/5)/2^66*2^P.U := by
    have key := change (f := fun t => ((X:ℝ)+t)/2^P.g*exp (((X:ℝ)+t)/2^P.g)*ev F t)
      (f' := fun t => exp (((X:ℝ)+t)/2^P.g)/(2^P.g*2^P.g)*ev (residF (2^P.g) X F) t)
      (C := 1/2^67*((1 + 1/2^26)*2^P.U)) h2 (fun s hs1 hs2 => by
        refine (((dx s).mul (dx s).exp).mul (hasDerivAt_ev F s)).congr_deriv ?_
        change (1/2^P.g*exp (((X:ℝ)+s)/2^P.g) + ((X:ℝ)+s)/2^P.g*(exp (((X:ℝ)+s)/2^P.g)*(1/2^P.g)))*ev F s +
          ((X:ℝ)+s)/2^P.g*exp (((X:ℝ)+s)/2^P.g)*ev (der F) s = _
        rw [residF, ev_plus, ev_times, ev_times, ev_two, ev_two]
        push_cast
        linear_combination alg_up (X:ℝ) s (exp (((X:ℝ)+s)/2^P.g)) (ev F s) (ev (der F) s) G0.ne') (fun s hs1 hs2 => by
        have in1 := in' (h1.trans hs1) hs2
        have r : |ev (residF (2^P.g) X F) s| ≤ X*f/2^66 := by
          refine (ev_total _ (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast rf
        rw [abs_mul, abs_of_pos (by positivity)]
        calc _ ≤ exp (X/2^P.g)/(2^P.g*2^P.g)*(X*f/2^66) := by
              gcongr; linarith
          _ = (X:ℝ)/2^P.g*exp (X/2^P.g)*f/(2^P.g*2^66) := by field_simp
          _ ≤ (1 + 1/2^26)*2^P.U/(2*2^66) := by gcongr
          _ = _ := by ring)
    simp only [add_zero, F0] at key
    have a := abs_le.mp key
    have b := abs_le.mp hf
    have c : 1/2^67*((1 + 1/2^26)*2^P.U)*(0-t) ≤ 1/2^67*((1 + 1/2^26)*2^P.U) := by
      refine mul_le_of_le_one_right (by positivity) (by linarith)
    have e : ((κ:ℝ)+3/5)/2^66*2^P.U = κ/2^66*2^P.U + 3/5/2^66*2^P.U := by ring
    rw [abs_le, e]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨(part h1 h2).trans (by gcongr; norm_num), ?_⟩
  -- the function
  have qmono {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 0) :
      (f:ℝ) ≤ (1 + 1/2^26)*(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))) := by
    obtain ⟨i1, i2⟩ := in' hs1 hs2
    have : exp (-((X:ℝ)/2^P.g))/(X/2^P.g) ≤ exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g) := by gcongr
    calc (f:ℝ) = (X:ℝ)/2^P.g*exp (X/2^P.g)*f*(exp (-((X:ℝ)/2^P.g))/(X/2^P.g)) := by
          rw [exp_neg]; field_simp
      _ ≤ (1 + 1/2^26)*2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g)) := by gcongr
      _ = _ := by ring
  have dD {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 0) :
      HasDerivAt (fun s => ev Y s - 2^P.U*E1 (((X:ℝ)+s)/2^P.g))
        (ev (der Y) s + 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g) s := by
    refine ((hasDerivAt_ev Y s).sub (((hasDerivAt (in' hs1 hs2).1).comp s (dx s)).const_mul _)).congr_deriv ?_
    ring
  have dE {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 0) : HasDerivAt (fun s => 2^P.U*E1 (((X:ℝ)+s)/2^P.g))
      (-(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g)) s := by
    refine (((hasDerivAt (in' hs1 hs2).1).comp s (dx s)).const_mul _).congr_deriv ?_
    ring
  have bound {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 0) :
      |ev (der Y) s + 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g| ≤
        ((κ:ℝ)+2)/2^66*(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g) := by
    obtain ⟨i1, i2⟩ := in' hs1 hs2
    have q := qmono hs1 hs2
    have r : |ev (residY (2^P.g) F Y) s| ≤ f/2^66 := by
      refine (ev_total _ (abs_le.mpr ⟨by linarith, by linarith⟩)).trans ?_
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast ry
    rw [residY, ev_plus, ev_scaled] at r
    push_cast at r
    have p := part hs1 hs2
    have w0 : 0 < exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g) := div_pos (exp_pos _) i1
    have p : |ev F s - 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))| ≤
        ((κ:ℝ)+3/5)/2^66*(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))) := by
      have e : ev F s - 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g)) =
          (((X:ℝ)+s)/2^P.g*exp (((X:ℝ)+s)/2^P.g)*ev F s - 2^P.U)*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g)) := by
        have : exp (((X:ℝ)+s)/2^P.g)*exp (-(((X:ℝ)+s)/2^P.g)) = 1 := by rw [← exp_add]; simp
        have ne := i1.ne'
        generalize ((X:ℝ)+s)/2^P.g = x at *
        rw [sub_mul]
        congr 1
        calc ev F s = ev F s*(exp x*exp (-x)) := by rw [this, mul_one]
          _ = _ := by field_simp
      rw [e, abs_mul, abs_of_pos w0]
      calc _ ≤ ((κ:ℝ)+3/5)/2^66*2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g)) := by gcongr
        _ = _ := by ring
    generalize exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g) = w at *
    have key : |2^P.g*ev (der Y) s + 2^P.U*w| ≤ ((κ:ℝ)+2)/2^66*(2^P.U*w) := by
      have a := abs_le.mp r
      have b := abs_le.mp p
      have Sw : 0 < 2^P.U*w := by positivity
      have e1 : ((κ:ℝ)+2)/2^66*(2^P.U*w) = κ/2^66*(2^P.U*w) + 2/2^66*(2^P.U*w) := by ring
      have e2 : ((κ:ℝ)+3/5)/2^66*(2^P.U*w) = κ/2^66*(2^P.U*w) + 3/5/2^66*(2^P.U*w) := by ring
      rw [e2] at b
      rw [abs_le, e1]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    have e : ev (der Y) s + 2^P.U*w/2^P.g = (2^P.g*ev (der Y) s + 2^P.U*w)/2^P.g := by field_simp
    rw [e, abs_div, abs_of_pos G0]
    calc _ ≤ ((κ:ℝ)+2)/2^66*(2^P.U*w)/2^P.g := by gcongr
      _ = _ := by ring
  have E0 : 0 ≤ 2^P.U*E1 ((X:ℝ)/2^P.g) := mul_nonneg S0.le (nonneg b0)
  have start : |(y:ℝ) - 2^P.U*E1 ((X:ℝ)/2^P.g)| ≤ ((κ:ℝ)+2)/2^66*(2^P.U*E1 ((X:ℝ)/2^P.g)) :=
    hy.trans (by gcongr; norm_num)
  have start := abs_le.mp start
  have one := down (f := fun s => ((κ:ℝ)+2)/2^66*(2^P.U*E1 (((X:ℝ)+s)/2^P.g)) + (ev Y s - 2^P.U*E1 (((X:ℝ)+s)/2^P.g)))
    (f' := fun s => ((κ:ℝ)+2)/2^66*(-(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g)) +
      (ev (der Y) s + 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g)) h2
    (fun s hs1 hs2 => ((dE (h1.trans hs1) hs2).const_mul _).add (dD (h1.trans hs1) hs2))
    (fun s hs1 hs2 => by linarith [(abs_le.mp (bound (h1.trans hs1) hs2)).2])
  have two := down (f := fun s => ((κ:ℝ)+2)/2^66*(2^P.U*E1 (((X:ℝ)+s)/2^P.g)) - (ev Y s - 2^P.U*E1 (((X:ℝ)+s)/2^P.g)))
    (f' := fun s => ((κ:ℝ)+2)/2^66*(-(2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g)) -
      (ev (der Y) s + 2^P.U*(exp (-(((X:ℝ)+s)/2^P.g))/(((X:ℝ)+s)/2^P.g))/2^P.g)) h2
    (fun s hs1 hs2 => ((dE (h1.trans hs1) hs2).const_mul _).sub (dD (h1.trans hs1) hs2))
    (fun s hs1 hs2 => by linarith [(abs_le.mp (bound (h1.trans hs1) hs2)).1])
  simp only [add_zero, Y0] at one two
  rw [abs_le]; constructor <;> linarith [start.1, start.2]

/-! ### The walk for `e^x*E_1` -/

theorem alg_lin {G W X s : ℝ} (S y y' g : ℝ) (G0 : G ≠ 0) (W0 : W ≠ 0) (h : X+s ≠ 0) :
    y' - S*((g - 1/((X+s)*W/G))*(W/G)) = W/G*(y - S*g) + ((X+s)*(G*y' - W*y) + G*S)/(G*(X+s)) := by
  field_simp
  ring

theorem lin_cell {P : Par} {X y β : ℕ} {Y : List ℤ} (X2 : 2 ≤ X)
    (h : |(y:ℝ) - 2^P.U*G (X*2^P.w/2^P.g)| ≤ β) {t : ℝ} (h1 : -1 ≤ t) (h2 : t ≤ 0) :
    |ev Y t - 2^P.U*G ((X+t)*2^P.w/2^P.g)| ≤ (P.nextG Y X y β : ℕ) := by
  have G0 : (0:ℝ) < 2^P.g := by positivity
  have W0 : (0:ℝ) < 2^P.w := by positivity
  have X2' : (2:ℝ) ≤ X := by exact_mod_cast X2
  have Y0 : ev Y 0 = (Y.headD 0 : ℤ) := by cases Y <;> simp [ev]
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = P.nextG Y X y β := ⟨_, rfl⟩
  have C1 : ((β + (Y.headD 0 - (y:ℤ)).natAbs : ℕ) : ℝ) ≤ C := by
    rw [hC]; exact_mod_cast Nat.le_max_left _ _
  have C2 : (total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) : ℝ)/((X-1)*2^P.w) ≤ C := by
    have f := floor_gt (total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y)) (b := (X-1)*2^P.w)
      (Nat.mul_pos (by omega) (by positivity))
    have : ((total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y)/((X-1)*2^P.w) + 1 : ℕ) : ℝ) ≤ C := by
      rw [hC]; exact_mod_cast Nat.le_max_right _ _
    rw [show (((X-1)*2^P.w : ℕ) : ℝ) = ((X:ℝ)-1)*2^P.w by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring] at f
    push_cast at this f
    linarith
  rw [← hC]
  push_cast [Nat.cast_natAbs, Int.cast_abs] at C1
  have start : |ev Y 0 - 2^P.U*G (X*2^P.w/2^P.g)| ≤ C := by
    rw [Y0]
    calc _ = |(((Y.headD 0 : ℤ) : ℝ) - y) + (y - 2^P.U*G (X*2^P.w/2^P.g))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have start := abs_le.mp start
  have dx (t : ℝ) : HasDerivAt (fun t : ℝ => ((X:ℝ)+t)*2^P.w/2^P.g) (2^P.w/2^P.g) t :=
    ((((hasDerivAt_id t).const_add (X:ℝ)).mul_const _).div_const _).congr_deriv (by ring)
  have x0 {s : ℝ} (hs : -1 ≤ s) : 0 < ((X:ℝ)+s)*2^P.w/2^P.g := div_pos (mul_pos (by linarith) W0) G0
  -- `D' = c*D + ρ`
  have dD {s : ℝ} (hs1 : -1 ≤ s) : HasDerivAt (fun s => ev Y s - 2^P.U*G (((X:ℝ)+s)*2^P.w/2^P.g))
      (2^P.w/2^P.g*(ev Y s - 2^P.U*G (((X:ℝ)+s)*2^P.w/2^P.g)) +
        ev (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) s/(2^P.g*(X+s))) s := by
    refine ((hasDerivAt_ev Y s).sub (((hasDerivAt_G (x0 hs1)).comp s (dx s)).const_mul _)).congr_deriv ?_
    rw [residG, ev_plus, ev_times, ev_plus, ev_scaled, ev_scaled, ev_two, ev_one]
    push_cast
    have : (X:ℝ)+s ≠ 0 := by linarith
    linear_combination alg_lin (2^P.U) (ev Y s) (ev (der Y) s) (G (((X:ℝ)+s)*2^P.w/2^P.g)) G0.ne' W0.ne' this
  have ρ {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 0) :
      |ev (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) s/(2^P.g*(X+s))| ≤ 2^P.w/2^P.g*C := by
    have r := ev_total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) (abs_le.mpr ⟨hs1, by linarith⟩ : |s| ≤ 1)
    have Xs : (0:ℝ) < X - 1 := by linarith
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^P.g*(X+s) from mul_pos G0 (by linarith))]
    calc _ ≤ (total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) : ℝ)/(2^P.g*(X-1)) := by gcongr; linarith
      _ = 2^P.w/2^P.g*((total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) : ℝ)/((X-1)*2^P.w)) := by field_simp
      _ ≤ _ := by gcongr
  have dexp (s : ℝ) : HasDerivAt (fun s : ℝ => exp (-(2^P.w/2^P.g*s))) (-(2^P.w/2^P.g)*exp (-(2^P.w/2^P.g*s))) s :=
    (((hasDerivAt_id s).const_mul (2^P.w/2^P.g : ℝ)).neg.exp).congr_deriv (by
      change exp (-(2^P.w/2^P.g*s))*-(2^P.w/2^P.g*1) = _; ring)
  have one := down (f := fun s => ((C:ℝ) + (ev Y s - 2^P.U*G (((X:ℝ)+s)*2^P.w/2^P.g)))*exp (-(2^P.w/2^P.g*s)))
    (f' := fun s => (ev (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) s/(2^P.g*(X+s)) - 2^P.w/2^P.g*C)*exp (-(2^P.w/2^P.g*s))) h2
    (fun s hs1 hs2 => (((dD (h1.trans hs1)).const_add (C:ℝ)).mul (dexp s)).congr_deriv (by ring))
    (fun s hs1 hs2 => mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (ρ (h1.trans hs1) hs2)).2]) (exp_pos _).le)
  have two := down (f := fun s => ((C:ℝ) - (ev Y s - 2^P.U*G (((X:ℝ)+s)*2^P.w/2^P.g)))*exp (-(2^P.w/2^P.g*s)))
    (f' := fun s => (-(ev (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y) s/(2^P.g*(X+s))) - 2^P.w/2^P.g*C)*exp (-(2^P.w/2^P.g*s))) h2
    (fun s hs1 hs2 => (((dD (h1.trans hs1)).const_sub (C:ℝ)).mul (dexp s)).congr_deriv (by ring))
    (fun s hs1 hs2 => mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (ρ (h1.trans hs1) hs2)).1]) (exp_pos _).le)
  simp only [add_zero, mul_zero, neg_zero, exp_zero, mul_one] at one two
  have a := nonneg_of_mul_nonneg_left (le_trans (by linarith [start.1]) one) (exp_pos _)
  have b := nonneg_of_mul_nonneg_left (le_trans (by linarith [start.2]) two) (exp_pos _)
  rw [abs_le]; constructor <;> linarith

end AsIfReal.E1
