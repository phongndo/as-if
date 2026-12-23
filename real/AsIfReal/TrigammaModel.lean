import AsIfReal.Stirling
import AsIfReal.StirlingModel
import AsIf.MathCore.TrigammaModel

/-! The Taylor models of the trigamma function hold, and the sweeps keep it away from the midpoints. -/

namespace AsIfReal.Trigamma
open AsIf AsIf.Stirling AsIf.Trigamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling

set_option maxRecDepth 10000

variable {P K : ℕ} {v : ℝ}

/-- `horner` on real numbers. -/
noncomputable def hr (x : ℝ) : List ℝ → ℝ → ℝ
  | [], q => q
  | c::l, q => hr x l (c + q*x)

theorem horner_near {w : Model} {x : ℝ} (hv : |v| ≤ 1) (hw : Near P w v x) {l : List ℤ} {cs : List ℝ}
    (h : List.Forall₂ (fun c r => Near P (Model.const c) v r) l cs) {p : Model} {q : ℝ} (hp : Near P p v q) :
    Near P (horner (2^P) K w l p) v (hr x cs q) := by
  induction h generalizing p q with
  | nil => exact hp
  | cons c _ ih => exact ih (c.add (hp.mul hv hw))

theorem const_near' {n : ℤ} {d : ℕ} (hd : 0 < d) {c : ℤ} (e : c = n*((2^P : ℕ) : ℤ)/(d:ℤ)) {r : ℝ}
    (hr : r = n/d) : Near P (Model.const c) v r := by
  rw [e, hr]; exact const_near hd

theorem bernoulli_near : List.Forall₂ (fun c r => Near P (Model.const c) v r) (AsIf.Trigamma.bernoulli (2^P))
    [-691/2730, 5/66, -1/30, 1/42, -1/30, 1/6] := by
  unfold AsIf.Trigamma.bernoulli
  refine .cons (const_near' (n := -691) (d := 2730) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 5) (d := 66) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 30) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 42) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := -1) (d := 30) (by decide) (by push_cast; ring_nf) (by norm_num))
    (.cons (const_near' (n := 1) (d := 6) (by decide) (by push_cast; ring_nf) (by norm_num)) .nil)))))

/-- The model of the series holds for every number that the series encloses. -/
theorem tail_near {w : Model} {x y : ℝ} (hv : |v| ≤ 1) (hw : Near P w v x) (x0 : 0 ≤ x)
    (h : |y - tail x| ≤ 3617/510*x^17) : Near P (Trigamma.tail (2^P) K w) v y := by
  have u := hw.mul (K := K) hv hw
  have p := horner_near (K := K) hv u bernoulli_near (const_near' (v := v) (c := 7*((2^P : ℕ):ℤ)/6) (n := 7) (d := 6)
    (by decide) (by push_cast; ring_nf) rfl)
  have s := (hw.add (u.div hv (d := 2) (by decide))).add ((hw.mul (K := K) hv u).mul (K := K) hv p)
  have rest : Near P ⟨[], 8*w.hi^17/(2^P)^16 + 1⟩ v (y - tail x) := by
    unfold Near
    have up := hw.upper hv
    have p0 : (0:ℝ) < 2^P := by positivity
    have f := floor_le' (8*w.hi^17) ((2^P)^16) (Nat.pow_pos (Nat.pow_pos (by decide)))
    simp only [ev, _root_.sub_zero]
    rw [abs_mul, abs_of_pos p0]
    push_cast at f ⊢
    refine le_trans ?_ f
    rw [le_div_iff₀ (by positivity)]
    calc |y - tail x| * 2^P*((2^P)^16) ≤ 3617/510*x^17*2^P*(2^P)^16 := by gcongr
      _ = 3617/510*(x*2^P)^17 := by ring
      _ ≤ 8*(w.hi:ℝ)^17 := by gcongr; norm_num
  have := s.add rest
  unfold Trigamma.tail
  convert this using 1
  simp only [hr]
  unfold AsIfReal.Stirling.tail
  push_cast
  ring

theorem shifts_near {N : ℕ} {H : ℤ} (hv : |v| ≤ 1) (n : ℕ) {A : ℕ} (hA : 0 < A) (hH : 2*|H| ≤ A) {r : Model} {q : ℝ}
    (hr : Near P r v q) :
    Near P (shifts (2^P) K N H n A r) v (q + ∑ j ∈ Finset.range n, (N/((A + j*N : ℕ) + H*v))^2) := by
  induction n generalizing A r q with
  | zero => simpa [shifts] using hr
  | succ n ih =>
    have s := (recip_near (P := P) (K := K) (N := N) hA hH hv).2
    have := ih (A := A+N) (by omega) (by push_cast; omega) (hr.add s)
    unfold shifts
    convert this using 1
    rw [Finset.sum_range_succ']
    push_cast
    rw [zero_mul, add_zero, add_assoc, add_comm ((N/(A+H*v))^2 : ℝ)]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; ring

theorem trigamma_shift {y : ℝ} (h : 0 < y) (n : ℕ) :
    trigamma y = trigamma (y+n) + ∑ j ∈ Finset.range n, 1/(y+j)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [ih, Finset.sum_range_succ, trigamma_add_one (x := y+n) (by positivity)]; push_cast; ring_nf

theorem from1_near {N : ℕ} {H : ℤ} (hv : |v| ≤ 1) (hN : 0 < N) (n : ℕ) {A : ℕ} (hA : 0 < A) (hH : 2*|H| ≤ A) {r : Model}
    {q : ℝ} (hr : Near P r v q) :
    Near P (from1 (2^P) K N H n A r) v (q + trigamma ((A + H*v)/N)) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have y0 := line_pos hA hH hv
  have hA' : 0 < A+n*N := by omega
  have hH' : 2*|H| ≤ ((A+n*N : ℕ) : ℤ) := by push_cast; nlinarith
  have w := (recip_near (P := P) (K := K) (N := N) hA' hH' hv).1
  have y1 := line_pos hA' hH' hv
  have e : (1:ℝ)/((A + H*v)/N + n) = N/((A+n*N : ℕ) + H*v) := by
    push_cast at y1 ⊢
    have : (A + H*v)/N + n = (A + n*N + H*v)/N := by field_simp; ring
    rw [this, one_div_div]
  have near := trigamma_near (x := (A + H*v)/N + n) (by positivity)
  rw [e] at near
  have t := tail_near (K := K) hv w (by positivity) near
  have := shifts_near (K := K) (N := N) (H := H) hv n hA hH (hr.add t)
  unfold from1
  convert this using 1
  rw [trigamma_shift (y := (A + H*v)/N) (by positivity) n, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (0:ℝ) < (A + H*v)/N + j := by positivity
  have k : (A + H*v)/N + (j:ℝ) = ((A + j*N : ℕ) + H*v)/N := by push_cast; field_simp; ring
  rw [k] at this ⊢
  rw [← one_div_pow, one_div_div]

theorem model_near {neg : Bool} {N H n A : ℕ} (hv : |v| ≤ 1) (hN : 0 < N) (hA : 0 < A) (hH : 2*H ≤ A)
    (hn : neg = true → A + 2*H < N) :
    Near P (model (2^P) K neg N H n A) v (trigamma ((if neg then -1 else 1)*((A + H*v)/N))) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have hH' : 2*|(H:ℤ)| ≤ A := by rw [abs_of_nonneg (by omega)]; omega
  have y0 := line_pos hA hH' hv
  cases neg with
  | false =>
    have := from1_near (K := K) hv hN n hA hH' (show Near P ⟨[], 0⟩ v 0 by unfold Near; simp [ev])
    simpa [model] using this
  | true =>
    have hn := hn rfl
    have hA2 : 0 < N-A := by omega
    have h2 : 2*|(-(H:ℤ))| ≤ ((N-A : ℕ) : ℤ) := by rw [abs_neg, abs_of_nonneg (by omega)]; omega
    have y1 := line_pos hA2 h2 hv
    have s := (recip_near (P := P) (K := K) (N := N) hA hH' hv).2
    have f := from1_near (K := K) hv hN n hA2 h2 s
    unfold model
    simp only [Bool.cond_true, ite_true]
    convert f using 1
    rw [Nat.cast_sub (by omega)] at y1 ⊢
    push_cast at y0 y1 ⊢
    have a0 : 0 < (A + H*v)/N := by positivity
    have a1 : (A + H*v)/N < 1 := by rw [div_lt_one N0]; linarith
    rw [trigamma_low (x := -1*((A + H*v)/N)) (by linarith) (by linarith)]
    congr 1
    · field_simp
    · congr 1; field_simp; ring

/-- The input `i` of a binade. -/
noncomputable def input (u : Binade) (i : ℕ) : ℝ := (if u.neg then -1 else 1)*(((2^23+i : ℕ)*u.s : ℕ)/u.N)

theorem at_unit {l i : ℕ} (hi : i < 2^l) (l1 : 1 ≤ l) : |(((i:ℤ) - 2^(l-1) : ℤ) : ℝ)/2^(l-1)| ≤ 1 := by
  have p : (0:ℝ) < 2^(l-1) := by positivity
  have e : 2^l = 2*2^(l-1) := by rw [← pow_succ']; congr 1; omega
  rw [abs_div, abs_of_pos p, div_le_one p]
  have : |(i:ℤ) - 2^(l-1)| ≤ 2^(l-1) := by
    rw [abs_le]
    have : (i:ℤ) < 2^l := by exact_mod_cast hi
    have e : (2:ℤ)^l = 2*2^(l-1) := by exact_mod_cast e
    constructor <;> omega
  exact_mod_cast this

theorem walk_sound {u : Binade} {S : Moments} (hS : S.Of (Cell.width u.shape.k u.shape.t) (2^u.shape.k))
    (l1 : 1 ≤ u.shape.l) (hε : u.shape.eps ≤ 2^30) {n j h : ℕ} (H : u.walk (2^u.shape.P) S n j h = true) {i : ℕ}
    (lo : j*2^u.shape.l ≤ i) (hi : i < (j+n)*2^u.shape.l) (hs : i ∉ u.skip) :
    Clear ((u.shape.eps:ℝ)/2^60) (trigamma (input u i)) := by
  induction n generalizing j h with
  | zero => rw [Nat.add_zero] at hi; omega
  | succ n ih =>
    unfold Binade.walk Binade.at at H
    simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, modelF_eq] at H
    obtain ⟨⟨hA, hn⟩, H⟩ := H
    obtain ⟨g, eg⟩ := pick_eq h (model (2^u.shape.P) u.K u.neg u.N (2^(u.shape.l-1)*u.s) u.n
      ((2^23 + j*2^u.shape.l + 2^(u.shape.l-1))*u.s)).hi fun h => u.shape.piece S (model (2^u.shape.P) u.K u.neg u.N
        (2^(u.shape.l-1)*u.s) u.n ((2^23 + j*2^u.shape.l + 2^(u.shape.l-1))*u.s)) (j*2^u.shape.l) h u.skip &&
        u.walk (2^u.shape.P) S n (j+1) h
    rw [eg, Bool.and_eq_true] at H
    by_cases c : i < (j+1)*2^u.shape.l
    · obtain ⟨m, rfl⟩ : ∃ m, i = j*2^u.shape.l + m := ⟨i - j*2^u.shape.l, by omega⟩
      have hm : m < 2^u.shape.l := by rw [Nat.add_mul, Nat.one_mul] at c; omega
      have s0 : 0 < u.s := Nat.pow_pos (by decide)
      have N0 : 0 < u.N := Nat.pow_pos (by decide)
      have at1 := at_unit hm l1
      have near := model_near (P := u.shape.P) (K := u.K) (neg := u.neg) (N := u.N) (n := u.n) at1 N0
        (Nat.mul_pos (by positivity) s0) hA (by
          intro e; rw [e] at hn; exact Nat.blt_eq.mp hn)
      refine piece_sound hS H.1 hm hs hε at1 ?_
      convert near using 3
      unfold input
      congr 2
      have p : (2:ℝ)^(u.shape.l-1) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · exact ih H.2 (by omega) (by rw [show j+1+n = j+(n+1) by omega]; exact hi)

/-- **A checked part of a binade.** -/
theorem part_sound {u : Binade} {j n : ℕ} (H : u.part j n = true) {i : ℕ} (lo : j*2^u.shape.l ≤ i)
    (hi : i < (j+n)*2^u.shape.l) (hs : i ∉ u.skip) : Clear ((u.shape.eps:ℝ)/2^60) (trigamma (input u i)) := by
  unfold Binade.part at H
  simp only [Bool.and_eq_true, Nat.ble_eq, forceNat_eq, forceMoments_eq] at H
  exact walk_sound (moments_of _ _) H.1.1 H.1.2 H.2 lo hi hs

/-- **A whole binade of `2^23` inputs, checked in eight parts.** -/
theorem whole_sound {u : Binade} (l17 : u.shape.l = 17)
    (H : u.part 0 8 = true ∧ u.part 8 8 = true ∧ u.part 16 8 = true ∧ u.part 24 8 = true ∧
      u.part 32 8 = true ∧ u.part 40 8 = true ∧ u.part 48 8 = true ∧ u.part 56 8 = true)
    {i : ℕ} (hi : i < 2^23) (hs : i ∉ u.skip) : Clear ((u.shape.eps:ℝ)/2^60) (trigamma (input u i)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := H
  have e : 2^u.shape.l = 2^17 := by rw [l17]
  by_cases c1 : i < 8*2^17
  · exact part_sound h0 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c2 : i < 16*2^17
  · exact part_sound h1 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c3 : i < 24*2^17
  · exact part_sound h2 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c4 : i < 32*2^17
  · exact part_sound h3 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c5 : i < 40*2^17
  · exact part_sound h4 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c6 : i < 48*2^17
  · exact part_sound h5 (by rw [e]; omega) (by rw [e]; omega) hs
  by_cases c7 : i < 56*2^17
  · exact part_sound h6 (by rw [e]; omega) (by rw [e]; omega) hs
  exact part_sound h7 (by rw [e]; omega) (by rw [e]; omega) hs

end AsIfReal.Trigamma
