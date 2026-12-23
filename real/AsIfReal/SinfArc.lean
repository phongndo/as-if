import AsIfReal.SinfBox

/-!
An arc and the ends: for every input of a binade whose angle lies there, the sine and the cosine are far from the midpoints, or
the input is on the list of exceptions.
-/

namespace AsIfReal.Sinf
open AsIf AsIf.Sinf AsIf.Sweep AsIf.Trig AsIf.Packed AsIfReal AsIfReal.BesselJ AsIfReal.Tanf Real
open AsIf.Tanf (P Lat boxes boxes_spec stepF stepF_spec pair_of topE)
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### A box -/

theorem angle_add (φ δ : ℤ) : angle (φ+δ) = angle φ + δ/2^331 := by unfold angle; push_cast; ring

theorem tile_spec {r : Bound} {bs bc : ℤ → ℤ → Bool} {g : Lat} {w : Waves} {i j : ℤ} (hr : Usual r)
    (hw : WavesOk g.E1 g.E2 w) (ok : tile bs bc g w i j = true)
    {l : ℕ} (hl : l < 2^w.v.a*2^w.v.b) :
    (bs (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)) = true ∨ FarW r (sin (angle (g.φ (i + ((l%2^w.v.a : ℕ):ℤ))
        (j + ((l/2^w.v.a : ℕ):ℤ)))))) ∧
    (bc (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)) = true ∨ FarW r (cos (angle (g.φ (i + ((l%2^w.v.a : ℕ):ℤ))
        (j + ((l/2^w.v.a : ℕ):ℤ)))))) := by
  unfold tile at ok
  rw [forceInt_eq] at ok
  obtain ⟨φ0, hφ⟩ : ∃ φ0, φ0 = g.φ (i + ((2^w.v.a/2 : ℕ):ℤ)) (j + ((2^w.v.b/2 : ℕ):ℤ)) := ⟨_, rfl⟩
  change both (g.φ (i + ((2^w.v.a/2 : ℕ):ℤ)) (j + ((2^w.v.b/2 : ℕ):ℤ))).toNat _ = true at ok
  rw [← hφ] at ok
  obtain ⟨s, c, ok, n⟩ := both_spec ok
  rw [Bool.and_eq_true] at ok
  have e : angle (g.φ (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)))
      = angle φ0 + lane w.v.eta g.E1 g.E2 w.v.a w.v.b l/2^w.v.eta := by
    have e : g.φ (i + ((l%2^w.v.a : ℕ):ℤ)) (j + ((l/2^w.v.a : ℕ):ℤ)) =
        φ0 + ((((l%2^w.v.a : ℕ):ℤ) - ((2^w.v.a/2 : ℕ):ℤ))*g.E1 + (((l/2^w.v.a : ℕ):ℤ) - ((2^w.v.b/2 : ℕ):ℤ))*g.E2) := by
      rw [hφ]; unfold Lat.φ; ring
    rw [e, angle_add]
    congr 1
    unfold lane
    rw [reach_eq]
    unfold scaled
    generalize 2^w.v.a/2 = A'; generalize 2^w.v.b/2 = B'; generalize l%2^w.v.a = l1; generalize l/2^w.v.a = l2
    push_cast
    field_simp; ring
  rw [e]
  obtain ⟨U, V, hU, hV, nr⟩ := hw.pair
  have small : ∀ l < 2^w.v.a*2^w.v.b, |sn w.v.eta (lane w.v.eta g.E1 g.E2 w.v.a w.v.b l)| ≤
      scaled w.v.eta (reach g.E1 g.E2 w.v.a w.v.b) ∧
      |cn w.v.eta (lane w.v.eta g.E1 g.E2 w.v.a w.v.b l)| ≤ scaled w.v.eta (reach g.E1 g.E2 w.v.a w.v.b) := fun l hl =>
    ⟨(sn_le _ _).trans (lane_le hl), (cn_le _ ((lane_le hl).trans (hw.reach.trans (by norm_num)))).trans (lane_le hl)⟩
  have s0 := n.sin0
  have c0 := n.cos0
  have p : (0:ℝ) < 1/2^33 := by positivity
  have hs := test_spec hw hr hU hV (fun l hl => (nr l hl).1) (fun l hl => (nr l hl).2) (fun l hl => (small l hl).1)
      (fun l hl => (small l hl).2)
    n.sin n.cos s0 (sin_le_one _) (p.le.trans c0) ok.1 hl
  have hU' := Holds.neg hU
  rw [← hw.ns] at hU'
  have hc := test_spec hw hr (F := fun l => -sn w.v.eta (lane w.v.eta g.E1 g.E2 w.v.a w.v.b l)) hU' hV
    (fun l hl => by
      rw [show ((-U l : ℤ):ℝ) - 2^54*(-sn w.v.eta (lane w.v.eta g.E1 g.E2 w.v.a w.v.b l)) =
        -((U l:ℝ) - 2^54*sn w.v.eta (lane w.v.eta g.E1 g.E2 w.v.a w.v.b l)) by push_cast; ring, abs_neg]
      exact (nr l hl).1)
    (fun l hl => (nr l hl).2) (fun l hl => by rw [abs_neg]; exact (small l hl).1) (fun l hl => (small l hl).2)
    n.cos n.sin c0 (cos_le_one _) (p.le.trans s0) ok.2 hl
  have N : (2:ℝ)^w.v.eta ≠ 0 := by positivity
  have es : ∀ x y : ℝ, sin (x + y/2^w.v.eta) = sin x + (cos x*sn w.v.eta y + sin x*cn w.v.eta y)/2^w.v.eta := fun x y => by
    unfold sn cn; rw [sin_add]; field_simp; ring
  have ec : ∀ x y : ℝ, cos (x + y/2^w.v.eta) = cos x + (sin x*(-sn w.v.eta y) + cos x*cn w.v.eta y)/2^w.v.eta := fun x y => by
    unfold sn cn; rw [cos_add]; field_simp; ring
  rw [es, ec]
  exact ⟨hs, hc⟩

/-! ### One input -/

/-- The numerator in `room`. -/
def num (r : Bound) (Y : ℕ) : ℕ := cond (Nat.ble (Nat.add (Nat.mul 42 Y) (2^70)) (2^120)) (Nat.mul r.c0 Y)
  (cond (Nat.ble (Nat.add (Nat.mul 10 Y) (2^70)) (7*2^120)) (Nat.add (Nat.mul r.c1 Y) (Nat.mul r.d (2^120)))
      (Nat.mul r.e (2^120)))

/-- The bound with the number instead of the value. -/
theorem room_spec {r : Bound} (hr : Usual r) {Y : ℕ} {y : ℝ} (y1 : 1/2^33 ≤ y) (hY : |(Y:ℝ)/2^120 - y| ≤ y/2^60) :
    2^120*errW r y + 1 + |(Y:ℝ) - 2^120*y| ≤ room r Y := by
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) y1
  obtain ⟨v, hv⟩ : ∃ v, v = 2^120*y := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have E : |(Y:ℝ) - v| ≤ v/2^60 := by
    have : (Y:ℝ) - v = 2^120*((Y:ℝ)/2^120 - y) := by rw [hv]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^120), hv, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hY (by positivity)
  have E' := abs_le.mp E
  have c0 : (r.c0:ℝ) ≤ 910000 := by exact_mod_cast hr.c0
  have c1 : (r.c1:ℝ) ≤ 405000 := by exact_mod_cast hr.c1
  have low : (r.c0:ℝ) ≤ r.c1 + 42*r.d := by exact_mod_cast hr.low
  have high : 7*(r.c1:ℝ) + 10*r.d ≤ 10*r.e := by exact_mod_cast hr.high
  have c00 : (0:ℝ) ≤ r.c0 := Nat.cast_nonneg _
  have c10 : (0:ℝ) ≤ r.c1 := Nat.cast_nonneg _
  have d0 : (0:ℝ) ≤ r.d := Nat.cast_nonneg _
  have hs (x n : ℕ) : Nat.shiftRight x n = x/2^n := Nat.shiftRight_eq_div_pow _ _
  obtain ⟨N, hN⟩ : ∃ N, N = num r Y := ⟨_, rfl⟩
  have re : room r Y = N/(10000*2^48) + Y/2^59 + (r.ext + 2) := by rw [hN]; unfold AsIf.Sinf.room; rw [hs]; rfl
  unfold num at hN
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (if y + 1/2^100 ≤ 1/42 then r.c0*v else if y + 1/2^100 ≤
      7/10 then r.c1*v + r.d*2^120 else r.e*2^120) := ⟨_, rfl⟩
  have errE : 2^120*errW r y = T/(10000*2^48) + r.ext := by
    rw [hT, hv]; unfold errW; split_ifs <;> field_simp
  -- the bound in the units of the numerator
  have key : T ≤ N + 910000*(v/2^60) := by
    have m0 : (r.c0:ℝ)*v ≤ r.c0*Y + 910000*(v/2^60) := by
      have : (r.c0:ℝ)*v ≤ r.c0*(Y + v/2^60) := mul_le_mul_of_nonneg_left (by linarith) c00
      have : (r.c0:ℝ)*(v/2^60) ≤ 910000*(v/2^60) := by gcongr
      linarith
    have m1 : (r.c1:ℝ)*v ≤ r.c1*Y + 910000*(v/2^60) := by
      have : (r.c1:ℝ)*v ≤ r.c1*(Y + v/2^60) := mul_le_mul_of_nonneg_left (by linarith) c10
      have : (r.c1:ℝ)*(v/2^60) ≤ 910000*(v/2^60) := by gcongr; linarith
      linarith
    have pos : (0:ℝ) ≤ 910000*(v/2^60) := by positivity
    have t1 : y ≤ 1/42 → (r.c0:ℝ)*v ≤ r.c1*v + r.d*2^120 := fun h => by
      have h1 : v*42 ≤ 2^120 := by rw [hv]; linarith
      have h2 := mul_le_mul_of_nonneg_right low v0.le
      have h3 := mul_le_mul_of_nonneg_left h1 d0
      linarith
    have t2 : y ≤ 7/10 → (r.c1:ℝ)*v + r.d*2^120 ≤ r.e*2^120 := fun h => by
      have h1 : v*10 ≤ 7*2^120 := by rw [hv]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 c10
      have h3 := mul_le_mul_of_nonneg_right high (show (0:ℝ) ≤ 2^120 by positivity)
      linarith
    by_cases b1 : 42*Y + 2^70 ≤ 2^120
    · have s : y + 1/2^100 ≤ 1/42 := by
        have : (42*Y + 2^70 : ℝ) ≤ 2^120 := by exact_mod_cast b1
        have v1 : v ≤ 2^121/42 := by linarith
        have k : (42:ℝ)*(v/2^60) ≤ 42*(2^121/42/2^60) := by gcongr
        have : v*42 ≤ 2^120 := by linarith [show (42:ℝ)*(2^121/42/2^60) ≤ 2^70 by norm_num]
        rw [hv] at this; linarith
      rw [show Nat.ble (Nat.add (Nat.mul 42 Y) (2^70)) (2^120) = true from Nat.ble_eq_true_of_le b1, Bool.cond_true] at hN
      rw [hT, ite_eq_left s, hN]
      refine m0.trans (le_of_eq ?_)
      congr 1; exact (Nat.cast_mul _ _).symm
    · rw [show Nat.ble (Nat.add (Nat.mul 42 Y) (2^70)) (2^120) = false from ble_false b1, Bool.cond_false] at hN
      by_cases b2 : 10*Y + 2^70 ≤ 7*2^120
      · have s : y + 1/2^100 ≤ 7/10 := by
          have : (10*Y + 2^70 : ℝ) ≤ 7*2^120 := by exact_mod_cast b2
          have v1 : v ≤ 2^121 := by linarith
          have k : (10:ℝ)*(v/2^60) ≤ 10*(2^121/2^60) := by gcongr
          have : v*10 ≤ 7*2^120 := by linarith [show (10:ℝ)*(2^121/2^60) ≤ 2^70 by norm_num]
          rw [hv] at this; linarith
        rw [show Nat.ble (Nat.add (Nat.mul 10 Y) (2^70)) (7*2^120) = true from Nat.ble_eq_true_of_le b2, Bool.cond_true] at hN
        have eN : (N:ℝ) = r.c1*Y + r.d*2^120 := by rw [hN]; exact_mod_cast rfl
        rw [hT, eN, ite_eq_left s]
        split_ifs with a
        · linarith [t1 (by linarith)]
        · linarith
      · rw [show Nat.ble (Nat.add (Nat.mul 10 Y) (2^70)) (7*2^120) = false from ble_false b2, Bool.cond_false] at hN
        have eN : (N:ℝ) = r.e*2^120 := by rw [hN]; exact_mod_cast rfl
        rw [hT, eN]
        split_ifs with a b
        · linarith [t1 (by linarith), t2 (by linarith)]
        · linarith [t2 (by linarith)]
        · linarith
  have f1 := fl N (b := 10000*2^48) (by positivity)
  have f2 := (floor_two Y 59).2
  rw [re, errE, ← hv]
  generalize N/(10000*2^48) = a1 at *
  generalize Y/2^59 = a2 at *
  push_cast at f1 ⊢
  have f1 : (N:ℝ)/(10000*2^48) ≤ a1 + 1 := by
    have := f1.2
    rwa [show (10000*2^48 : ℝ) = 2814749767106560000 by norm_num]
  have k1 : T/(10000*2^48) ≤ a1 + 1 + 910000*(v/2^60)/(10000*2^48) := by
    refine le_trans ?_ (add_le_add_left f1 _)
    rw [← add_div]; gcongr
  have v87 : 2^87 ≤ v := by rw [hv]; linarith
  have k2 : 910000*(v/2^60)/(10000*2^48) ≤ v/2^100 := by
    rw [show 910000*(v/2^60)/(10000*2^48) = 91/2^108*v by ring, show v/2^100 = 1/2^100*v by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) v0.le
  linarith

/-- An odd multiple is a step away from a power of two. -/
theorem odd_step {k : ℕ} (q : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : s ≤ |2^k*s - (2*q+1)*s| := by
  have i : (1:ℤ) ≤ |2^k - (2*(q:ℤ)+1)| := by
    refine Int.one_le_abs fun h => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [pow_succ] at h
    generalize (2:ℤ)^j = p at h
    omega
  have i' : (1:ℝ) ≤ |2^k - (2*(q:ℝ)+1)| := by exact_mod_cast i
  rw [← sub_mul, abs_mul, abs_of_pos hs]
  nlinarith

theorem clear_spec {r : Bound} (hr : Usual r) {Y : ℕ} {y : ℝ} (y0 : 1/2^33 ≤ y) (y1 : y ≤ 1) (hY : |(Y:ℝ)/2^120 - y| ≤ y/2^60)
    (ok : clear r Y = true) : FarW r y := by
  unfold AsIf.Sinf.clear at ok
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  have hY' := abs_le.mp hY
  have Y0 : 0 < Y := by
    have : (0:ℝ) < Y/2^120 := by linarith
    have : (0:ℝ) < Y := by rwa [div_pos_iff_of_pos_right (by positivity)] at this
    exact_mod_cast this
  have Y1 : Y < 2^121 := by
    have : (Y:ℝ)/2^120 < 2 := by linarith
    rw [div_lt_iff₀ (by positivity)] at this
    have : (Y:ℝ) < 2^121 := by linarith [show (2:ℝ)^121 = 2*2^120 by norm_num]
    exact_mod_cast this
  have tT := topE_spec Y0 Y1
  rw [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, forceNat_eq, forceNat_eq, forceNat_eq, Bool.and_eq_true,
      Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq] at ok
  obtain ⟨h1, t4, test⟩ := ok
  obtain ⟨h, hh⟩ : ∃ h, topE Y 121 = h+24 := ⟨topE Y 121 - 24, by have : 1 ≤ topE Y 121 - 24 := h1; omega⟩
  have hs : Nat.sub (topE Y 121) 24 = h := by rw [hh]; exact Nat.add_sub_cancel _ _
  rw [hs] at h1 t4 test
  rw [hh] at tT
  change 4*room r Y < 2^h at t4
  change Y%(2*2^h) + room r Y < 2^h ∨ 2^h + room r Y < Y%(2*2^h) at test
  have R := room_spec hr y0 hY
  obtain ⟨v, hv⟩ : ∃ v, v = 2^120*y := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = 2^120*errW r y := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by
    rw [hE]; unfold errW
    split_ifs <;> positivity
  have t4' : 4*((room r Y : ℕ):ℝ) ≤ 2^h := by exact_mod_cast t4.le
  have T0' : (2:ℝ)^(h+24) ≤ Y := by exact_mod_cast tT.1
  have T1' : (Y:ℝ) < 2^(h+25) := by exact_mod_cast tT.2
  have g0 : (0:ℝ) < 2^h := by positivity
  intro k q lo hi
  rw [← hv] at lo hi R ⊢
  rw [← hE] at R ⊢
  have ab := abs_nonneg ((Y:ℝ) - v)
  have a := abs_le.mp (show |(Y:ℝ) - v| ≤ (room r Y : ℕ) by linarith)
  have two : (1:ℝ) < 2 := by norm_num
  have p1 : (2:ℝ)^(h+26) = 2*2^(h+25) := by rw [pow_succ _ (h+25)]; ring
  have p2 : (2:ℝ)^(h+25) = 2^25*2^h := by rw [pow_add]; ring
  have p3 : (2:ℝ)^(h+24) = 2^24*2^h := by rw [pow_add]; ring
  have b1 : k + 24 < h + 26 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo (by rw [p1]; linarith))
  have b2 : h + 24 < k + 26 := (pow_lt_pow_iff_right₀ two).mp (show (2:ℝ)^(h+24) < 2^(k+25+1) by rw [pow_succ _ (k+25)]; linarith)
  have tri (M : ℝ) : |(Y:ℝ) - M| - |(Y:ℝ) - v| ≤ |v - M| := by
    have : (Y:ℝ) - M = (Y - v) + (v - M) := by ring
    rw [this]; linarith [abs_add_le ((Y:ℝ)-v) (v-M)]
  rcases (by omega : k = h ∨ k + 1 = h ∨ k = h + 1) with c | c | c
  · subst c
    have dm := Nat.div_add_mod Y (2*2^k)
    have md := Nat.mod_lt Y (show 0 < 2*2^k by positivity)
    generalize Y/(2*2^k) = j at dm
    generalize Y%(2*2^k) = d at dm md test
    have ev : (Y:ℝ) = 2*2^k*j + d := by exact_mod_cast dm.symm
    have d1 : (d:ℝ) < 2*2^k := by exact_mod_cast md
    have key : ((room r Y : ℕ):ℝ) < |(d:ℝ) - 2^k| := by
      rcases test with h | h
      · have : (d:ℝ) + (room r Y : ℕ) < 2^k := by exact_mod_cast h
        exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      · have : (2:ℝ)^k + (room r Y : ℕ) < d := by exact_mod_cast h
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    have le : |(d:ℝ) - 2^k| ≤ |(Y:ℝ) - (2*q+1)*2^k| := by rw [ev]; exact odd_dist g0 (Nat.cast_nonneg _) d1 j q
    exact ⟨by linarith [tri ((2*q+1)*2^k)], by linarith⟩
  · subst c
    have gap := odd_step (k := 25) q (by decide) (show (0:ℝ) < 2^k by positivity)
    have e1 : (2:ℝ)^25*2^k = 2^(k+25) := by rw [pow_add]; ring
    rw [e1] at gap
    rw [show k+1+24 = k+25 by omega] at T0'
    have e2 : (2:ℝ)^(k+1) = 2*2^k := by rw [pow_succ]; ring
    rw [e2] at t4'
    have : |(2:ℝ)^(k+25) - (2*q+1)*2^k| ≤ |(Y:ℝ) - v| + |v - (2*q+1)*2^k| := by
      have e : (2:ℝ)^(k+25) - (2*q+1)*2^k = (2^(k+25) - v) + (v - (2*q+1)*2^k) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    exact ⟨by linarith [show (0:ℝ) < 2^k by positivity], by linarith⟩
  · subst c
    have gap := odd_step (k := 24) q (by decide) (show (0:ℝ) < 2^(h+1) by positivity)
    have e1 : (2:ℝ)^24*2^(h+1) = 2^(h+25) := by rw [← pow_add]; congr 1; omega
    rw [e1] at gap
    rw [show h+1+24 = h+25 by omega] at lo
    have e2 : (2:ℝ)^(h+1) = 2*2^h := by rw [pow_succ]; ring
    have : |(2:ℝ)^(h+25) - (2*q+1)*2^(h+1)| ≤ |(Y:ℝ) - v| + |v - (2*q+1)*2^(h+1)| := by
      have e : (2:ℝ)^(h+25) - (2*q+1)*2^(h+1) = (2^(h+25) - v) + (v - (2*q+1)*2^(h+1)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact ⟨by linarith, by linarith⟩

/-- One of the two functions. -/
noncomputable def fn (cos : Bool) (x : ℝ) : ℝ := cond cos (Real.cos x) (Real.sin x)

theorem leaf_spec {cos : Bool} {skip : List ℕ} {r : Bound} {A B : ℕ} {g : Lat} {i j : ℤ} (hr : Usual r)
    (ok : leaf cos skip r A B g i j = true)
    (z0 : g.Zlo ≤ g.z i j) (z1 : g.z i j ≤ g.Zhi) (f0 : (A:ℤ) ≤ g.φ i j) (f1 : g.φ i j ≤ B)
        : (g.z i j).natAbs ∈ skip ∨ FarW r (fn cos (angle (g.φ i j))) := by
  unfold leaf at ok
  rw [forceInt_eq, forceInt_eq] at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h | h) | (h | h) | h | h
  · omega
  · omega
  · omega
  · omega
  · right
    obtain ⟨s, c, ok, n⟩ := both_spec h
    cases cos with
    | true => exact clear_spec hr n.cos0 (cos_le_one _) n.cos ok
    | false => exact clear_spec hr n.sin0 (sin_le_one _) n.sin ok
  · left
    obtain ⟨s, hs, e⟩ := List.any_eq_true.mp h
    rw [← Nat.eq_of_beq_eq_true e]; exact hs

/-! ### An arc -/

/-- The result of a sweep for the angles from `A` to `B`: `z = ±X` is the input `X*2^(t-35)`. -/
def Clear (t A B : ℕ) (sS sC : List ℕ) : Prop := ∀ z K : ℤ, 2^23 ≤ z.natAbs → z.natAbs < 2^24 →
  (A:ℤ) ≤ z*2^(296+t) - K*(2*P) → z*2^(296+t) - K*(2*P) ≤ B → (z.natAbs ∈ sS ∨ FarW (boundOf t) (sin (angle (z*2^(296+t)
      - K*(2*P))))) ∧
    (z.natAbs ∈ sC ∨ FarW (boundOf t) (cos (angle (z*2^(296+t) - K*(2*P)))))

/-- From the check of all pairs to the inputs. -/
theorem signs_spec {body : Lat → ℤ → ℤ → Bool} {A B : ℕ} {d1 d2 k1 k2 : ℤ} {E1 E2 a b t : ℕ} {sS sC : List ℕ}
    (h1 : (E1:ℤ) = d1*(2^(296+t) : ℕ) - k1*(2*P))
    (h2 : (E2:ℤ) = d2*(2^(296+t) : ℕ) - k2*(2*P)) (ok : signs body A B d1 d2 E1 E2 a b = true)
    (sound : ∀ (g : Lat) (i j i0 j0 : ℤ), g.E1 = E1 → g.E2 = E2 → body g i0 j0 = true → i0 ≤ i → i < i0 + (2^a : ℕ) → j0 ≤
        j → j < j0 + (2^b : ℕ) →
      g.Zlo ≤ g.z i j → g.z i j ≤ g.Zhi → (A:ℤ) ≤ g.φ i j → g.φ i j ≤ B → ((g.z i j).natAbs ∈ sS ∨ FarW (boundOf t)
          (sin (angle (g.φ i j)))) ∧
        ((g.z i j).natAbs ∈ sC ∨ FarW (boundOf t) (cos (angle (g.φ i j))))) :
    Clear t A B sS sC := by
  intro z K z0 z1 f0 f1
  unfold signs at ok
  rw [Bool.and_eq_true] at ok
  have go : ∀ g : Lat, g.d1 = d1 → g.d2 = d2 → g.E1 = E1 → g.E2 = E2 → boxes (body g) A B g a b = true → g.Zlo ≤ z → z ≤ g.Zhi →
      (z.natAbs ∈ sS ∨ FarW (boundOf t) (sin (angle (z*2^(296+t) - K*(2*P))))) ∧ (z.natAbs ∈ sC ∨ FarW (boundOf t)
          (cos (angle (z*2^(296+t) - K*(2*P))))) := by
    intro g e1 e2 e3 e4 ok l u
    have det : (g.E2*g.d1 - g.E1*g.d2 : ℤ).natAbs = 2*P := by
      unfold boxes at ok
      rw [forceInt_eq, Bool.and_eq_true, Bool.and_eq_true] at ok
      exact Nat.eq_of_beq_eq_true ok.1.1
    obtain ⟨i, j, ez, eφ⟩ := pair_of (g := g) (U := (2^(296+t) : ℕ)) (k1 := k1) (k2 := k2) (by rw [e3, e1]; exact h1)
        (by rw [e4, e2]; exact h2) det z K
    have eφ' : g.φ i j = z*2^(296+t) - K*(2*P) := by rw [eφ]; push_cast; ring
    obtain ⟨i0, j0, hb, a1, a2, a3, a4⟩ := boxes_spec ok (by rw [ez]; exact l) (by rw [ez]; exact u)
        (by rw [eφ']; exact f0) (by rw [eφ']; exact f1)
    have := sound g i j i0 j0 e3 e4 hb a1 a2 a3 a4 (by rw [ez]; exact l) (by rw [ez]; exact u) (by rw [eφ']; exact f0)
        (by rw [eφ']; exact f1)
    rwa [ez, eφ'] at this
  rcases le_total 0 z with s | s
  · exact go _ rfl rfl rfl rfl ok.1 (by change (2:ℤ)^23 ≤ z; omega) (by change z ≤ (2:ℤ)^24-1; omega)
  · exact go _ rfl rfl rfl rfl ok.2 (by change -((2:ℤ)^24-1) ≤ z; omega) (by change z ≤ -(2:ℤ)^23; omega)

/-- The angle `A/2^18` quadrants. -/
def quad (A : ℕ) : ℕ := P*A/2^18

theorem shr (A : ℕ) : Nat.shiftRight (Nat.mul P A) 18 = quad A := Nat.shiftRight_eq_div_pow _ _

theorem arcF_spec {t A B d1 d2 a b eta : ℕ} {sS sC : List ℕ} (ok : arcF t A B d1 d2 a b eta sS sC = true)
    : Clear t (quad A) (quad B) sS sC := by
  unfold arcF at ok
  simp only [forceNat_eq, shr] at ok
  obtain ⟨d1', E1, k1, ok, h1⟩ := stepF_spec ok
  obtain ⟨d2', E2, k2, ok, h2⟩ := stepF_spec ok
  obtain ⟨w, ok, hw, rfl, rfl⟩ := wavesF_spec ok
  refine signs_spec h1 h2 ok fun g i j i0 j0 e1 e2 hb a1 a2 a3 a4 z0 z1 f0 f1 => ?_
  subst e1 e2
  obtain ⟨p, hp⟩ : ∃ p : ℕ, i = i0 + p := ⟨(i-i0).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, j = j0 + q := ⟨(j-j0).toNat, by omega⟩
  have p1 : p < 2^w.v.a := by omega
  have q1 : q < 2^w.v.b := by omega
  have l1 : p + 2^w.v.a*q < 2^w.v.a*2^w.v.b := by
    calc p + 2^w.v.a*q < 2^w.v.a + 2^w.v.a*q := Nat.add_lt_add_right p1 _
      _ = 2^w.v.a*(q+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q1
  have m : (p + 2^w.v.a*q)%2^w.v.a = p := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]
  have d : (p + 2^w.v.a*q)/2^w.v.a = q := by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt p1, Nat.zero_add]
  have := tile_spec (usual t) hw hb l1
  rw [m, d, ← hp, ← hq] at this
  constructor
  · rcases this.1 with h | h
    · exact leaf_spec (usual t) h z0 z1 f0 f1
    · exact .inr h
  · rcases this.2 with h | h
    · exact leaf_spec (usual t) h z0 z1 f0 f1
    · exact .inr h

theorem tailF_spec {t N d1 d2 : ℕ} {flip : Bool} {sS sC : List ℕ} (ok : tailF t flip N d1 d2 sS sC = true) :
    Clear t (cond flip (quad (2^18-N)) (2^300)) (cond flip (P - 2^300) (quad N)) sS sC := by
  unfold tailF at ok
  simp only [forceNat_eq, shr] at ok
  obtain ⟨d1', E1, k1, ok, h1⟩ := stepF_spec ok
  obtain ⟨d2', E2, k2, ok, h2⟩ := stepF_spec ok
  refine signs_spec h1 h2 ok fun g i j i0 j0 e1 e2 hb a1 a2 a3 a4 z0 z1 f0 f1 => ?_
  have hi : i = i0 := by rw [pow_zero] at a2; push_cast at a2; omega
  have hj : j = j0 := by rw [pow_zero] at a4; push_cast at a4; omega
  rw [← hi, ← hj, Bool.and_eq_true] at hb
  exact ⟨leaf_spec (usual t) hb.1 z0 z1 f0 f1, leaf_spec (usual t) hb.2 z0 z1 f0 f1⟩

/-- Two arcs with a common end. -/
theorem Clear.join {t A B C : ℕ} {sS sC : List ℕ} (h : Clear t A B sS sC) (k : Clear t B C sS sC) : Clear t A C sS sC := by
  intro z K z0 z1 f0 f1
  rcases le_total (z*2^(296+t) - K*(2*P)) (B:ℤ) with c | c
  · exact h z K z0 z1 f0 c
  · exact k z K z0 z1 c f1

end AsIfReal.Sinf
