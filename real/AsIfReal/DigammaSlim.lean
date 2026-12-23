import AsIfReal.DigammaPlane
import AsIf.MathCore.DigammaSlim

/-! `Plane.slim` proves for a part of the fractions what `Plane.run` proves for all of them. -/

namespace AsIfReal.Digamma
open AsIf AsIf.Stirling AsIf.Digamma AsIf.Sweep AsIf.Packed AsIf.EFT.Lane AsIfReal.Stirling
open AsIf.Cell (forceInts_eq moveI_eq stretchI_eq eval_stretch ones spec)

set_option maxRecDepth 10000

variable {z : Plane} {a b s dX E1 E2 : ℕ} {p q : List ℤ} {hard skip : List ℕ} {δ : ℝ → ℝ → ℝ} {Ψ Γ : ℕ → ℝ}

/-- A table with `dX` powers of the place and `z.d` powers of the fraction. -/
structure SlimOk (dX : ℕ) (z : Plane) (T : Tab) : Prop where
  X : T.X = specOf z.w (at2 (2^z.g) T.b) (2^(T.b+T.a)) 0 dX
  R : T.R = specOf z.w (fun k => k%2^T.b) (2^(T.b+T.a)) 0 z.d
  O : T.O = ones (last (2^z.g) T.a T.b) dX + ones (2^T.b-1) z.d

set_option simprocs false in
theorem leaf_slim {T : Tab} (ok : SlimOk dX z T) (mg : Weighs z δ) (d0 : 0 < dX) (len : p.length ≤ dX) {ph qh : List ℕ} {p0 q0 : ℤ} {v1 v2 : ℕ}
    (hp : Part z (last (2^z.g) T.a T.b) ph p0 v1 E1 p) (hq : Part z (2^T.b-1) qh q0 v2 E2 q)
    (H : z.leaf T skip s ph p0 v1 E1 qh q0 v2 E2 = true) {i j : ℕ} (hi : i < 2^T.a) (hj : j < 2^T.b)
    (ns : s+(i*2^z.g+j) ∉ skip) {C ψ : ℝ} (h1 : |ψ*2^(z.P+z.J) - (Poly.eval p ((i*2^z.g+j : ℕ) : ℤ) : ℤ)| ≤ E1)
    (h2 : |C*2^(z.P+z.J) - (Poly.eval q (j : ℤ) : ℤ)| ≤ E2) : Clear (δ C ψ) (C+ψ) := by
  obtain ⟨k, kl, km, ka⟩ := lane_at (N := 2^z.g) hi hj
  have pb : 0 < 2^T.b := Nat.pow_pos (by decide)
  have b1 := hp.head _ (place_le (N := 2^z.g) hi hj)
  have b2 := hq.head _ (Nat.le_sub_one_of_lt hj)
  unfold Plane.leaf at H
  simp only [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at H
  obtain ⟨c, hc⟩ : ∃ c, c = (p0+q0).natAbs := ⟨_, rfl⟩
  rw [← hc] at H
  obtain ⟨m, hm⟩ : ∃ m, m = z.margin (z.P+z.J) (q0.natAbs+v2) (p0.natAbs+v1) (c+(v1+v2)) := ⟨_, rfl⟩
  rw [← hm] at H
  obtain ⟨D, hD⟩ : ∃ D, D = m/2^48 + 1 + E1 + E2 := ⟨_, rfl⟩
  rw [← hD] at H
  generalize Nat.log2 (c-(v1+v2)) = h at H
  obtain ⟨v, hv⟩ : ∃ v, v = h - 24 - z.t := ⟨_, rfl⟩
  rw [← hv] at H
  obtain ⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, H⟩ := H
  have vt : v + z.t = h - 24 := by omega
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2^(z.P+z.J) := ⟨_, rfl⟩
  have U0 : 0 < U := by rw [hU]; positivity
  have w := mg C ψ (q0.natAbs+v2) (p0.natAbs+v1) (c+(v1+v2))
  rw [← hm, ← hU] at w
  rw [← hU] at h1 h2
  obtain ⟨x, hx⟩ : ∃ x, x = Poly.eval p ((i*2^z.g+j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Poly.eval q (j:ℤ) := ⟨_, rfl⟩
  rw [← hx] at h1 b1
  rw [← hy] at h2 b2
  have b1 : |(x:ℝ) - p0| + E1 ≤ v1 := by exact_mod_cast b1
  have b2 : |(y:ℝ) - q0| + E2 ≤ v2 := by exact_mod_cast b2
  have hc : (c:ℝ) = |(p0:ℝ) + q0| := by rw [hc, Nat.cast_natAbs, Int.cast_abs, Int.cast_add]
  have e1 : |ψ*U| ≤ ((p0.natAbs + v1 : ℕ):ℝ) := by
    have t := abs_add_le (ψ*U - x) ((x - p0) + p0)
    have t2 := abs_add_le ((x:ℝ) - p0) p0
    rw [show ψ*U - x + ((x - p0) + p0) = ψ*U by ring] at t
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; linarith
  have e2 : |C*U| ≤ ((q0.natAbs + v2 : ℕ):ℝ) := by
    have t := abs_add_le (C*U - y) ((y - q0) + q0)
    have t2 := abs_add_le ((y:ℝ) - q0) q0
    rw [show C*U - y + ((y - q0) + q0) = C*U by ring] at t
    rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]; linarith
  have e3 : |(C+ψ)*U - (x+y)| ≤ E1 + E2 := by
    have t := abs_add_le (ψ*U - x) (C*U - y)
    rw [show ψ*U - x + (C*U - y) = (C+ψ)*U - (x+y) by ring] at t; linarith
  have e4 : |(C+ψ)*U - (p0+q0)| ≤ v1 + v2 := by
    have t := abs_add_le ((C+ψ)*U - (x+y)) ((x - p0) + (y - q0))
    have t2 := abs_add_le ((x:ℝ) - p0) (y - q0)
    rw [show (C+ψ)*U - (x+y) + ((x - p0) + (y - q0)) = (C+ψ)*U - (p0+q0) by ring] at t
    linarith
  have up : |(C+ψ)*U| ≤ ((c + (v1+v2) : ℕ):ℝ) := by
    have t := abs_add_le ((C+ψ)*U - (p0+q0)) (p0+q0)
    rw [sub_add_cancel, ← hc] at t; push_cast; linarith
  have low : (2:ℝ)^h ≤ |(C+ψ)*U| := by
    have t := abs_add_le ((p0+q0) - (C+ψ)*U) ((C+ψ)*U)
    rw [sub_add_cancel, ← hc, abs_sub_comm] at t
    have n : 2^h + (v1+v2) ≤ c := by
      have : 0 < 2^h := Nat.pow_pos (by decide)
      omega
    have n : (2:ℝ)^h + (v1+v2) ≤ c := by exact_mod_cast n
    linarith
  -- The margin.
  rw [abs_mul, abs_of_pos U0] at e1 e2
  have w := w e2 e1 (by rw [← abs_of_pos U0, ← abs_mul]; exact up)
  have room : δ C ψ*U + (E1 + E2) < D := by
    have f : (m:ℝ)/2^48 < ((m/2^48 + 1 : ℕ):ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_mul_div_succ m (show 0 < 2^48 by decide)
      rw [mul_comm] at this
      have := (Nat.cast_lt (α := ℝ)).mpr this
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [hD]; push_cast at f ⊢; linarith
  have E0 : (0:ℝ) ≤ E1 + E2 := by positivity
  have c2 : (D:ℝ)*2^25 < 2^h := by
    have := (Nat.cast_lt (α := ℝ)).mpr c2
    rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
  have tight : δ C ψ*2^25 < |C+ψ| := by
    refine lt_of_mul_lt_mul_right (a := U) ?_ U0.le
    calc δ C ψ*2^25*U = δ C ψ*U*2^25 := by ring
      _ ≤ (D:ℝ)*2^25 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ < 2^h := c2
      _ ≤ |C+ψ| * U := by rwa [abs_mul, abs_of_pos U0] at low
  have large : 1/2^100 ≤ |C+ψ| := by
    refine le_of_mul_le_mul_right (a := U) ?_ U0
    have : U ≤ 2^h*2^100 := by rw [hU, ← pow_add]; exact pow_le_pow_right₀ one_le_two c5
    rw [abs_mul, abs_of_pos U0] at low
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  suffices K : Away (δ C ψ*U) ((C+ψ)*U) by
    refine ⟨?_, tight, large⟩
    have := K.scale (-((z.P+z.J : ℕ):ℤ))
    rwa [zpow_neg, zpow_natCast, ← hU, mul_assoc, mul_assoc, mul_inv_cancel₀ U0.ne', mul_one, mul_one] at this
  refine away_of (h := h) (by omega) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) c2) low ?_
  -- The lanes.
  obtain ⟨r, H, own⟩ := ownP_true H
  have kr : k ∉ r := fun mem => ns (by have := own k mem; rwa [ka] at this)
  have hO : ones (last (2^z.g) T.a T.b) p.length + ones (2^T.b-1) q.length ≤ T.O := by
    rw [ok.O]; exact Nat.add_le_add (ones_mono _ len) (ones_mono _ hq.len)
  have hsp := hp.same.mono (show v+z.t+1 ≤ z.W-1 by omega)
  have hsq := hq.same.mono (show v+z.t+1 ≤ z.W-1 by omega)
  have bx : ∀ k < 2^(T.b+T.a), at2 (2^z.g) T.b k ≤ last (2^z.g) T.a T.b := fun k hk => at_le hk
  have br : ∀ k < 2^(T.b+T.a), k%2^T.b ≤ 2^T.b-1 := fun k _ => Nat.le_sub_one_of_lt (Nat.mod_lt k pb)
  rw [ok.X, ok.R] at H
  rcases o : Nat.blt (c+(v1+v2)) (2^(h+1)) with _ | _ <;> rw [o] at H
  · right; intro n
    simp only [Bool.cond_false, dupF_map] at H
    have hO' : ones (last (2^z.g) T.a T.b) (((p.map (· * 2)).headD 0 + ((2^(h-24) : ℕ):ℤ))::(p.map (· * 2)).tail).length +
        ones (2^T.b-1) (q.map (· * 2)).length ≤ T.O := by
      rw [ok.O, List.length_map, List.length_cons, List.length_tail, List.length_map]
      exact Nat.add_le_add (ones_mono _ (by omega)) (ones_mono _ hq.len)
    have t := once2_slim (z := 2*n+1) (by
        rw [List.length_cons, List.length_tail, List.length_map]; omega) (by rw [List.length_map]; exact hq.len) d0
      bx br hO' (hsp.twice.bump _) hsq.twice H kl kr (by omega)
    rw [ka, km, eval_bump, eval_twice, eval_twice, ← hx, ← hy, vt] at t
    have t := (Nat.cast_le (α := ℝ)).mpr t
    rw [Nat.cast_natAbs, Int.cast_abs, show ((x*2 + ((2^(h-24) : ℕ):ℤ) + y*2 - (2*n+1)*2^(h-24) : ℤ):ℝ) = 2*((x+y) - n*2^(h-24)) by
      push_cast; ring, abs_mul, abs_two] at t
    push_cast at t
    have w := abs_add_le ((x+y) - (C+ψ)*U) ((C+ψ)*U - n*2^(h-24))
    rw [show ((x+y) - (C+ψ)*U) + ((C+ψ)*U - n*2^(h-24)) = (x+y) - n*2^(h-24) by ring, abs_sub_comm ((x:ℝ)+y) ((C+ψ)*U)] at w
    linarith
  · left
    refine ⟨up.trans_lt ?_, fun n odd => ?_⟩
    · have := (Nat.cast_lt (α := ℝ)).mpr (Nat.blt_eq.mp o)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this
    rw [Bool.cond_true] at H
    have t := once2_slim len hq.len d0 bx br hO hsp hsq H kl kr odd
    rw [ka, km, ← hx, ← hy, vt] at t
    have t := (Nat.cast_le (α := ℝ)).mpr t
    rw [Nat.cast_natAbs, Int.cast_abs] at t
    push_cast at t
    have w := abs_add_le ((x+y) - (C+ψ)*U) ((C+ψ)*U - n*2^(h-24))
    rw [show ((x+y) - (C+ψ)*U) + ((C+ψ)*U - n*2^(h-24)) = (x+y) - n*2^(h-24) by ring, abs_sub_comm ((x:ℝ)+y) ((C+ψ)*U)] at w
    linarith

theorem walk_slim {tabs : List Tab} (ok : ∀ T ∈ tabs, SlimOk dX z T) (dz : dX ≤ z.d) (mg : Weighs z δ) (t : Tree) :
    ∀ {a b s : ℕ} {p q : List ℤ}, z.walkS dX tabs skip E1 E2 t a b s p q = true → State z Ψ Γ E1 E2 a b s p q →
      ∀ i < 2^a, ∀ j < 2^b, s+(i*2^z.g+j) ∉ skip → Good δ Ψ Γ (s+(i*2^z.g+j)) := by
  induction t with
  | cell =>
    intro a b s p q H S i hi j hj ns
    unfold Plane.walkS at H
    obtain ⟨T, m, rfl, rfl, h⟩ := findTab_sound H
    simp only [forceNat_eq, modF_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨l0, l1⟩, l2⟩, h⟩ := h
    obtain ⟨S1, S2⟩ := S i hi j hj
    exact leaf_slim (ok T m) mg (lt_of_lt_of_le l0 l1) l1 (whole_part (l1.trans dz) E1) (whole_part l2 E2) h hi hj ns S1 S2
  | gone =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walkS at H
    rw [List.all_eq_true] at H
    obtain ⟨k, kl, -, ka⟩ := lane_at (N := 2^z.g) hi hj
    have := H k (List.mem_range.mpr kl)
    rw [List.contains_iff_mem, ka] at this
    exact absurd this n
  | rows t u h1 h2 =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walkS at H
    simp only [forceNat_eq, moveI_eq, Bool.and_eq_true, Nat.blt_eq] at H
    obtain ⟨a0, H1, H2⟩ := H
    obtain ⟨a, rfl⟩ : ∃ c, a = c+1 := ⟨a-1, by omega⟩
    rw [Nat.add_sub_cancel] at H1 H2
    have two : 2^(a+1) = 2^a + 2^a := by rw [pow_succ]; ring
    by_cases c : i < 2^a
    · exact h1 H1 (fun i hi j hj => S i (by omega) j hj) i c j hj n
    · obtain ⟨i, rfl⟩ : ∃ k, i = 2^a + k := ⟨i-2^a, by omega⟩
      have e (i j : ℕ) : s + ((2^a+i)*2^z.g+j) = s + 2^a*2^z.g + (i*2^z.g+j) := by ring
      rw [e] at n ⊢
      refine h2 H2 (fun i hi j hj => ?_) i (by omega) j hj n
      have := S (2^a+i) (by omega) j hj
      rw [e] at this
      rw [eval_move]
      rwa [show (((2^a+i)*2^z.g+j : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + ((2^a*2^z.g : ℕ):ℤ) by push_cast; ring] at this
  | cols t u h1 h2 =>
    intro a b s p q H S i hi j hj n
    unfold Plane.walkS at H
    simp only [forceNat_eq, moveI_eq, Bool.and_eq_true, Nat.blt_eq] at H
    obtain ⟨b0, H1, H2⟩ := H
    obtain ⟨b, rfl⟩ : ∃ c, b = c+1 := ⟨b-1, by omega⟩
    rw [Nat.add_sub_cancel] at H1 H2
    have two : 2^(b+1) = 2^b + 2^b := by rw [pow_succ]; ring
    by_cases c : j < 2^b
    · exact h1 H1 (fun i hi j hj => S i hi j (by omega)) i hi j c n
    · obtain ⟨j, rfl⟩ : ∃ k, j = 2^b + k := ⟨j-2^b, by omega⟩
      have e (i j : ℕ) : s + (i*2^z.g+(2^b+j)) = s + 2^b + (i*2^z.g+j) := by ring
      rw [e] at n ⊢
      refine h2 H2 (fun i hi j hj => ?_) i hi j (by omega) n
      have := S i hi (2^b+j) (by omega)
      rw [e] at this
      rw [eval_move, eval_move]
      rwa [show ((i*2^z.g+(2^b+j) : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + ((2^b : ℕ):ℤ) by push_cast; ring,
        show ((2^b+j : ℕ):ℤ) = (j:ℤ) + ((2^b : ℕ):ℤ) by push_cast; ring] at this

theorem row_slim {tabs : List Tab} (ok : ∀ T ∈ tabs, SlimOk dX z T) (dz : dX ≤ z.d) (mg : Weighs z δ) {X Y : ℕ} {r : Row} (hr : RowOk z X Y E1 p r) (Kd : r.K ≤ dX)
    {cs : List Col} (hc : ∀ u ∈ cs, ColOk z X u ∧ last (2^z.g) a u.b ≤ Y) {k : ℕ} {ex : List (ℕ × Tree)}
    (S : Fits z Ψ Γ E1 a s p cs)
    (H : z.rowS dX tabs skip a s p r cs k ex = true) :
    ∀ u ∈ cs, ∀ i < 2^a, ∀ j < 2^u.b, s+(i*2^z.g+(u.c+j)) ∉ skip → Good δ Ψ Γ (s+(i*2^z.g+(u.c+j))) := by
  induction cs generalizing k ex with
  | nil => intro u hu; cases hu
  | cons c cs ih =>
    unfold Plane.rowS at H
    simp only [forceNat_eq, moveI_eq, forceInts_eq, cond_eq_ite] at H
    obtain ⟨co, le⟩ := hc c List.mem_cons_self
    have St : State z Ψ Γ E1 c.e a c.b (s+c.c) (move c.c p) c.q := fun i hi j hj => by
      have := S c List.mem_cons_self i hi j hj
      rw [show s + (i*2^z.g+(c.c+j)) = s + c.c + (i*2^z.g+j) by ring] at this
      rw [eval_move]
      rwa [show ((i*2^z.g+(c.c+j) : ℕ):ℤ) = ((i*2^z.g+j : ℕ):ℤ) + (c.c:ℤ) by push_cast; ring] at this
    have cX : c.c ≤ X := Nat.le_of_add_right_le co.stop
    have St : State z Ψ Γ r.e c.e a c.b (s+c.c) ((move c.c p).take r.K) c.q := fun i hi j hj => by
      obtain ⟨S1, S2⟩ := St i hi j hj
      refine ⟨?_, S2⟩
      have t := hr.tail c.c cX _ ((place_le (N := 2^z.g) hi hj).trans le)
      have t : |((Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ):ℝ) - (Poly.eval ((move c.c p).take r.K) ((i*2^z.g+j : ℕ):ℤ) : ℤ)| + E1 ≤ r.e := by
        exact_mod_cast t
      have w := abs_add_le (Ψ (s+c.c+(i*2^z.g+j))*2^(z.P+z.J) - (Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ))
        (((Poly.eval (move c.c p) ((i*2^z.g+j : ℕ):ℤ) : ℤ):ℝ) - (Poly.eval ((move c.c p).take r.K) ((i*2^z.g+j : ℕ):ℤ) : ℤ))
      rw [sub_add_sub_cancel] at w
      linarith
    have main : (∀ i < 2^a, ∀ j < 2^c.b, s+c.c+(i*2^z.g+j) ∉ skip → Good δ Ψ Γ (s+c.c+(i*2^z.g+j))) ∧
        ∃ k ex, z.rowS dX tabs skip a s p r cs k ex = true := by
      split at H <;> rw [Bool.and_eq_true] at H
      · exact ⟨walk_slim ok dz mg _ H.1 St, _, _, H.2⟩
      · refine ⟨fun i hi j hj ns => ?_, _, _, H.2⟩
        obtain ⟨T, m, rfl, hb, h⟩ := findTab_sound H.1
        unfold Plane.whole at h
        simp only [forceNat_eq, forceInt_eq] at h
        obtain ⟨u, h, pu⟩ := digits_part hr (Kd.trans dz) cX h
        rw [← hb] at hj le
        have part := co.part
        rw [← hb] at part
        obtain ⟨S1, S2⟩ := St i hi j (by rw [← hb]; exact hj)
        refine leaf_slim (ok T m) mg (lt_of_lt_of_le hr.K0 Kd) (by rw [List.length_take]; omega) ⟨pu.same, pu.len, fun x hx => pu.head x (hx.trans le)⟩
          part h hi hj ns S1 S2
    obtain ⟨first, k', ex', H'⟩ := main
    intro u hu i hi j hj ns
    rcases List.mem_cons.mp hu with rfl | hu
    · have e : s + (i*2^z.g+(u.c+j)) = s + u.c + (i*2^z.g+j) := by ring
      rw [e] at ns ⊢
      exact first i hi j hj ns
    · exact ih (fun u hu => hc u (List.mem_cons_of_mem _ hu)) (fun u hu => S u (List.mem_cons_of_mem _ hu)) H' u hu i hi j hj ns

variable {E : ℕ} {S : Row}

theorem cols_slim {K : ℕ} (hS : RowOk z (2^z.g) 1 E p S) (all : S.K = p.length) (near : ∀ x < 2^z.g,
      |(digamma (2 - spot z x) - digamma (1 + spot z x))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤ E)
    {f : List Col → Bool} {l : List (ℕ × ℕ)} {c0 c1 c : ℕ} {r : List Col}
    (H : z.colsS c1 K S l c r f = true) (ok : ∀ u ∈ r, ColOk z c u ∧ Close z u) (cover : ∀ y, c0 ≤ y → y < c → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b)
    (le : c0 ≤ c) : ∃ r, f r = true ∧ (∀ u ∈ r, ColOk z (2^z.g) u ∧ Close z u) ∧ ∀ y, c0 ≤ y → y < c1 → ∃ u ∈ r, u.c ≤ y ∧ y < u.c + 2^u.b := by
  induction l generalizing c r with
  | nil =>
    unfold Plane.colsS at H
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at H
    obtain ⟨⟨rfl, top⟩, H⟩ := H
    exact ⟨r, H, fun u hu => ⟨⟨(ok u hu).1.part, (ok u hu).1.stop.trans top⟩, (ok u hu).2⟩, cover⟩
  | cons u l ih =>
    obtain ⟨b, m⟩ := u
    obtain ⟨c, r, H, ok, cover, le⟩ := cols1_sound hS all near H ok cover le
    exact ih H ok cover le

theorem tabs_slim (dz : dX ≤ z.d) {k : ℕ} {f : List Tab → Bool} {l : List (ℕ × ℕ)} (H : z.tabsS dX k (specs z.w z.d k) l f = true) :
    ∃ ts, f ts = true ∧ ∀ T ∈ ts, SlimOk dX z T := by
  induction l generalizing f with
  | nil => exact ⟨[], H, by simp⟩
  | cons u l ih =>
    obtain ⟨a, b⟩ := u
    unfold Plane.tabsS at H
    rw [Bool.and_eq_true, Nat.ble_eq, forceNat_eq] at H
    rw [specs_get _ _ H.1, forceList_eq, forceList_eq, spec_take _ _ _ dz, lanesS_eq, forceNat_eq] at H
    obtain ⟨ts, h, ok⟩ := ih H.2
    refine ⟨_, h, fun T m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨rfl, rfl, rfl⟩
    · exact ok T m

theorem rows_slim (dz : dX ≤ z.d) (mg : Weighs z δ) {tabs : List Tab} (ok : ∀ T ∈ tabs, SlimOk dX z T) {cs : List Col} (hc : ∀ u ∈ cs, ColOk z (2^z.g) u ∧ Close z u)
    {c0 c1 : ℕ} (cover : ∀ y, c0 ≤ y → y < c1 → ∃ u ∈ cs, u.c ≤ y ∧ y < u.c + 2^u.b) (g0 : 0 < z.g) {K Kt Y : ℕ}
    {L : Model} (hL : ∀ t, |t| ≤ 1 → Near z.P L t (Real.log 2)) {n e a m stop i : ℕ} {l : Marks}
    (places : ∀ u ∈ cs, last (2^z.g) a u.b ≤ Y) (H : z.rowsS dX tabs hard cs K Kt Y L n e a m stop l i = true) :
    (∀ y, i*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c0 ≤ y % 2^z.g → y % 2^z.g < c1 → y ∉ listed hard l →
      Good δ (fun y => digamma (1 + (m + spot z y))) (fun y => turn (m + spot z y)) y) ∧
    ∀ ex ∈ l, ∀ h ∈ ex.2, Lands (turn (m + spot z h.1) + digamma (1 + (m + spot z h.1))) h.2.1 := by
  induction l generalizing i with
  | nil =>
    unfold Plane.rowsS at H
    rw [Nat.beq_eq] at H
    subst H; exact ⟨fun y a b => by omega, by simp⟩
  | cons ex l ih =>
    unfold Plane.rowsS at H
    simp only [forceNat_eq, Bool.and_eq_true, psiF_eq] at H
    obtain ⟨⟨o, H⟩, H2⟩ := H
    obtain ⟨ih1, ih2⟩ := ih H2
    obtain ⟨p, H, hp⟩ := lineF_sound H
    obtain ⟨r, H, hr, -⟩ := rowF_sound H
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨Kd, H, hit⟩ := H
    rw [forceList_eq] at H
    have G : 0 < 2^z.g := Nat.pow_pos (by decide)
    have ag : 2^(a+z.g) = 2^a*2^z.g := by rw [pow_add]
    have half : 2^(a+z.g)/2 = 2^(a+z.g-1) := by
      obtain ⟨k, hk⟩ : ∃ k, a + z.g = k+1 := ⟨a+z.g-1, by omega⟩
      rw [hk, pow_succ, Nat.add_sub_cancel]; omega
    have P2 : (2:ℝ)^z.g ≠ 0 := by positivity
    have S : ∀ x < 2^a*2^z.g, |digamma (1 + (m + spot z (i*2^a*2^z.g+x)))*2^(z.P+z.J) - (Poly.eval p (x:ℤ) : ℤ)| ≤
        ((AsIf.Digamma.psi (2^z.P) K L n e (2^z.g) ((2^(a+z.g-1) : ℕ):ℤ) ((1+m+i*2^a)*2^z.g + 2^(a+z.g-1))).e*2^z.J : ℕ) := by
      intro x hx
      have hx : x < 2^(a+z.g) := by rw [ag]; exact hx
      have t := psi_near (P := z.P) (K := K) (place_small hx) hL G (by positivity) o (G := ((2^(a+z.g-1) : ℕ):ℤ)) (abs_of_nonneg (Int.natCast_nonneg _))
      have h := half_line (c := (1+m+i*2^a)*2^z.g) hx
      rw [half] at h
      rw [h, show ((((1+m+i*2^a)*2^z.g + x : ℕ):ℝ))/((2^z.g : ℕ):ℝ) = 1 + (m + spot z (i*2^a*2^z.g+x)) by
        unfold spot; push_cast; field_simp; ring] at t
      exact near_line (J := z.J) t (hp x)
    have in_row {i j : ℕ} {u : Col} (hu : u ∈ cs) (hi : i < 2^a) (hj : j < 2^u.b) : i*2^z.g+(u.c+j) < 2^a*2^z.g := by
      have := (hc u hu).1.stop
      calc i*2^z.g+(u.c+j) < i*2^z.g + 2^z.g := by omega
        _ = (i+1)*2^z.g := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hi
    have one : 2^z.g ≤ 2^a*2^z.g := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have F : Fits z (fun y => digamma (1 + (m + spot z y))) (fun y => turn (m + spot z y)) _ a (i*2^a*2^z.g) p cs :=
      fun u hu i' hi j hj => ⟨S _ (in_row hu hi hj), by
        have w := (hc u hu).2 j hj
        have e : (m:ℝ) + spot z (i*2^a*2^z.g+(i'*2^z.g+(u.c+j))) = ((m+i*2^a+i' : ℕ):ℝ) + spot z (u.c+j) := by
          unfold spot; push_cast; field_simp; ring
        dsimp only; rw [e, turn_add]; exact w⟩
    refine ⟨fun y y0 y1 frac frac1 ns => ?_, fun ex' he => ?_⟩
    · by_cases c : (i+1)*2^a*2^z.g ≤ y
      · exact ih1 y c y1 frac frac1 fun k => ns (listed_tail k)
      obtain ⟨x, rfl⟩ : ∃ x, y = i*2^a*2^z.g + x := ⟨y - i*2^a*2^z.g, by omega⟩
      have hx : x < 2^a*2^z.g := by
        have : (i+1)*2^a*2^z.g = i*2^a*2^z.g + 2^a*2^z.g := by ring
        omega
      have fr : c0 ≤ x % 2^z.g := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at frac
      have fr1 : x % 2^z.g < c1 := by rwa [Nat.add_comm, Nat.add_mul_mod_self_right] at frac1
      obtain ⟨u, hu, u0, u1⟩ := cover (x % 2^z.g) fr fr1
      obtain ⟨j, hj⟩ : ∃ j, x % 2^z.g = u.c + j := ⟨x % 2^z.g - u.c, by omega⟩
      have xe : x = x/2^z.g*2^z.g + (u.c + j) := by rw [← hj, mul_comm]; exact (Nat.div_add_mod _ _).symm
      have := row_slim ok dz mg hr Kd (fun u hu => ⟨⟨(hc u hu).1.part, (hc u hu).1.stop.trans one⟩, places u hu⟩) F H u hu (x/2^z.g)
        (by rw [Nat.div_lt_iff_lt_mul G]; exact hx) j (by omega) (by rw [← xe]; exact fun k => ns (listed_head k))
      rwa [← xe] at this
    · rcases List.mem_cons.mp he with rfl | he
      · exact hits_sound F hit
      · exact ih2 ex' he

/-- **A checked part of a binade below 0.** The input is `-(m + y/2^g)`, and `y/2^g` has a fraction between `c/2^g` and `c1/2^g`. -/
theorem plane_slim (mg : Weighs z δ) {k K0 K1 K2 Kt Y n e a m c c1 start stop : ℕ} {sizes cs : List (ℕ × ℕ)} {hard : List ℕ} {cuts : Marks}
    (H : z.slim dX k K0 K1 K2 Kt Y n e a m c c1 sizes cs hard cuts start stop = true) :
    (∀ y, start*2^a*2^z.g ≤ y → y < stop*2^a*2^z.g → c ≤ y % 2^z.g → y % 2^z.g < c1 → y ∉ listed hard cuts →
      Clear (δ (turn (m + spot z y)) (digamma (1 + (m + spot z y)))) (turn (m + spot z y) + digamma (1 + (m + spot z y)))) ∧
    ∀ ex ∈ cuts, ∀ h ∈ ex.2, Lands (turn (m + spot z h.1) + digamma (1 + (m + spot z h.1))) h.2.1 := by
  unfold Plane.slim withLog at H
  rw [ratioF_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.ble_eq] at H
  obtain ⟨⟨⟨g0, -⟩, dz⟩, H⟩ := H
  obtain ⟨S, E, p, H, hS, all, near⟩ := smooth_sound log_two g0 H
  rw [specsF_eq] at H
  obtain ⟨ts, H, ok⟩ := tabs_slim dz H
  obtain ⟨cs, H, oc, cover⟩ := cols_slim (c0 := c) hS all near H (by simp) (fun y a b => by omega) le_rfl
  rw [Bool.and_eq_true, forceNat_eq, List.all_eq_true] at H
  exact rows_slim dz mg ok oc cover g0 log_two (fun u hu => Nat.ble_eq.mp (H.1 u hu)) H.2

end AsIfReal.Digamma
