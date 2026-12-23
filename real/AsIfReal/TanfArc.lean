import AsIfReal.TanfBoxes

/-!
An arc and the tails: every input of a binade whose angle lies there is far from the midpoints or on the list of exceptions.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ Real
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- An odd multiple is a step away from a power of two. -/
theorem odd_gap {k : ℕ} (q : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) : s ≤ |2^k*s - (2*q+1)*s| := by
  have i : (1:ℤ) ≤ |2^k - (2*(q:ℤ)+1)| := by
    refine Int.one_le_abs fun h => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [pow_succ] at h
    generalize (2:ℤ)^j = p at h
    omega
  have i' : (1:ℝ) ≤ |2^k - (2*(q:ℝ)+1)| := by exact_mod_cast i
  rw [← sub_mul, abs_mul, abs_of_pos hs]
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The check of a single input. -/
theorem deep_spec {r : Arc} {φ : ℤ} (hc : r.c ≤ 2^16) (he : r.ext ≤ 2^54) (ht : r.top ≤ 144) (ok : deep r φ.toNat = true) : FarT r φ := by
  unfold deep at ok
  obtain ⟨T, ok, T0, Tt, p0, hp⟩ := tanG_spec ok
  have tT := topE_spec T0 Tt
  rw [forceNat_eq, Bool.and_eq_true, Nat.ble_eq, forceNat_eq, forceNat_eq, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq] at ok
  obtain ⟨h1, t2, test⟩ := ok
  obtain ⟨h, hh⟩ : ∃ h, topE T r.top = h+24 := ⟨topE T r.top - 24, by have : 1 ≤ topE T r.top - 24 := h1; omega⟩
  have hs : Nat.sub (topE T r.top) 24 = h := by rw [hh]; exact Nat.add_sub_cancel _ _
  rw [hs] at h1 t2 test
  rw [hh] at tT
  change 4*room r T < 2^h at t2
  change T%(2*2^h) + room r T < 2^h ∨ 2^h + room r T < T%(2*2^h) at test
  obtain ⟨p, hpe⟩ : ∃ p, p = tan (ang r.flip φ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = tanV r.flip φ := ⟨_, rfl⟩
  have vp : v = 2^110*p := by rw [hv, hpe]; rfl
  rw [← hpe] at p0 hp
  have v0 : 0 < v := by rw [vp]; positivity
  have E : |(T:ℝ) - v| ≤ v/2^60 := by
    have : (T:ℝ) - v = 2^110*((T:ℝ)/2^110 - p) := by rw [vp]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^110), vp, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have E' := abs_le.mp E
  have T144 : (T:ℝ) ≤ 2^144 := by exact_mod_cast (Tt.trans_le (Nat.pow_le_pow_right (by decide) ht)).le
  have hc' : (r.c:ℝ) ≤ 2^16 := by exact_mod_cast hc
  have he' : (r.ext:ℝ) ≤ 2^54 := by exact_mod_cast he
  have c0 : (0:ℝ) ≤ r.c := Nat.cast_nonneg _
  have e0 : (0:ℝ) ≤ r.ext := Nat.cast_nonneg _
  -- the error that is allowed
  have R : allow r.c r.ext v + |(T:ℝ) - v| ≤ (room r T : ℕ) := by
    unfold allow
    have s1 : Nat.shiftRight (Nat.mul r.c T) 48 = r.c*T/2^48 := Nat.shiftRight_eq_div_pow _ _
    have s2 : Nat.shiftRight (Nat.mul r.ext (Nat.add (Nat.pow 2 220) (Nat.mul T T))) 220 = r.ext*(2^220+T*T)/2^220 := Nat.shiftRight_eq_div_pow _ _
    have re : room r T = r.c*T/2^48 + r.ext*(2^220+T*T)/2^220 + 2^48 := by unfold Tanf.room; rw [s1, s2]; rfl
    have f1 := (floor_two (r.c*T) 48).2
    have f2 := (floor_two (r.ext*(2^220+T*T)) 220).2
    rw [re]
    generalize r.c*T/2^48 = a1 at *
    generalize r.ext*(2^220+T*T)/2^220 = a2 at *
    push_cast at f1 f2 ⊢
    have g1 : (r.c:ℝ)*v/2^48 ≤ r.c*T/2^48 + v/2^60 := by
      have : (r.c:ℝ)*v ≤ r.c*(T + v/2^60) := mul_le_mul_of_nonneg_left (by linarith) c0
      have : (r.c:ℝ)*(v/2^60) ≤ 2^16*(v/2^60) := mul_le_mul_of_nonneg_right hc' (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have g2 : (r.ext:ℝ)*(1+(v/2^110)^2) ≤ r.ext*(2^220+T*T)/2^220 + v/2^56 := by
      have v1 : v ≤ 2^145 := by linarith
      have h1 : v*v ≤ T*T + v/2^58*2^145 := by
        have a1 : (v-T)*(v+T) ≤ v/2^60*(v+T) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have a2 : v/2^60*(v+T) ≤ v/2^60*2^146 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have a3 : v*v = T*T + (v-T)*(v+T) := by ring
        rw [a3]; linarith
      have h2 : (r.ext:ℝ)*(v/2^58*2^145) ≤ 2^54*(v/2^58*2^145) := mul_le_mul_of_nonneg_right he' (by positivity)
      have h3 : (r.ext:ℝ)*(1+(v/2^110)^2) = r.ext*(2^220+v*v)/2^220 := by field_simp
      have h4 : (r.ext:ℝ)*(v*v) ≤ r.ext*(T*T + v/2^58*2^145) := mul_le_mul_of_nonneg_left h1 e0
      rw [h3, div_le_iff₀ (by positivity)]
      have h5 : ((r.ext:ℝ)*(2^220+T*T)/2^220 + v/2^56)*2^220 = r.ext*(2^220+T*T) + v/2^56*2^220 := by field_simp
      rw [h5]
      linarith
    have g3 : ((r.c:ℝ)-1/16)*v/2^48 = r.c*v/2^48 - v/2^52 := by ring
    rw [g3]
    linarith
  have t2' : 4*((room r T : ℕ):ℝ) ≤ 2^h := by exact_mod_cast t2.le
  have E0 := abs_nonneg ((T:ℝ) - v)
  have g0 : (0:ℝ) < 2^h := by positivity
  have T0' : (2:ℝ)^(h+24) ≤ T := by exact_mod_cast tT.1
  have T1' : (T:ℝ) < 2^(h+25) := by exact_mod_cast tT.2
  intro k q lo hi
  rw [← hv] at lo hi ⊢
  have two : (1:ℝ) < 2 := by norm_num
  have b1 : k + 24 < h + 26 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo (by rw [pow_succ]; linarith))
  have b2 : h + 24 < k + 26 := (pow_lt_pow_iff_right₀ two).mp (show (2:ℝ)^(h+24) < 2^(k+25+1) by rw [pow_succ (2:ℝ) (k+25)]; linarith)
  have tri (M : ℝ) : |(T:ℝ) - M| - |(T:ℝ) - v| ≤ |v - M| := by
    have : (T:ℝ) - M = (T - v) + (v - M) := by ring
    rw [this]; linarith [abs_add_le ((T:ℝ)-v) (v-M)]
  have half : 2*allow r.c r.ext v ≤ 2^k := by
    have : (2:ℝ)^h ≤ 2^(k+1) := pow_le_pow_right₀ two.le (by omega)
    rw [pow_succ] at this; linarith
  refine ⟨?_, half⟩
  rcases (by omega : k = h ∨ k + 1 = h ∨ k = h + 1) with c | c | c
  · subst c
    have dm := Nat.div_add_mod T (2*2^k)
    have md := Nat.mod_lt T (show 0 < 2*2^k by positivity)
    generalize T/(2*2^k) = j at dm
    generalize T%(2*2^k) = d at dm md test
    have ev : (T:ℝ) = 2*2^k*j + d := by exact_mod_cast dm.symm
    have d1 : (d:ℝ) < 2*2^k := by exact_mod_cast md
    have key : ((room r T : ℕ):ℝ) ≤ |(d:ℝ) - 2^k| := by
      rcases test with h | h
      · have : (d:ℝ) + (room r T : ℕ) ≤ 2^k := by exact_mod_cast h.le
        exact le_trans (by linarith) (neg_le_abs _)
      · have : (2:ℝ)^k + (room r T : ℕ) ≤ d := by exact_mod_cast h.le
        exact le_trans (by linarith) (le_abs_self _)
    have le : |(d:ℝ) - 2^k| ≤ |(T:ℝ) - (2*q+1)*2^k| := by rw [ev]; exact odd_dist g0 (Nat.cast_nonneg _) d1 j q
    linarith [tri ((2*q+1)*2^k)]
  · subst c
    have gap := odd_gap (k := 25) q (by decide) (show (0:ℝ) < 2^k by positivity)
    have e1 : (2:ℝ)^25*2^k = 2^(k+25) := by rw [pow_add]; ring
    rw [e1] at gap
    rw [show k+1+24 = k+25 by omega] at T0'
    have e2 : (2:ℝ)^(k+1) = 2*2^k := by rw [pow_succ]; ring
    rw [e2] at t2'
    have a := abs_le.mp E
    have : |(2:ℝ)^(k+25) - (2*q+1)*2^k| ≤ |(T:ℝ) - v| + |v - (2*q+1)*2^k| := by
      have e : (2:ℝ)^(k+25) - (2*q+1)*2^k = (2^(k+25) - v) + (v - (2*q+1)*2^k) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    linarith
  · subst c
    have gap := odd_gap (k := 24) q (by decide) (show (0:ℝ) < 2^(h+1) by positivity)
    have e1 : (2:ℝ)^24*2^(h+1) = 2^(h+25) := by rw [← pow_add]; congr 1; omega
    rw [e1] at gap
    rw [show h+1+24 = h+25 by omega] at lo
    have e2 : (2:ℝ)^(h+1) = 2*2^h := by rw [pow_succ]; ring
    have : |(2:ℝ)^(h+25) - (2*q+1)*2^(h+1)| ≤ |(T:ℝ) - v| + |v - (2*q+1)*2^(h+1)| := by
      have e : (2:ℝ)^(h+25) - (2*q+1)*2^(h+1) = (2^(h+25) - v) + (v - (2*q+1)*2^(h+1)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    linarith

theorem leaf_spec {skip : List ℕ} {r : Arc} {g : Lat} {i j : ℤ} (hc : r.c ≤ 2^16) (he : r.ext ≤ 2^54) (ht : r.top ≤ 144) (ok : leaf skip r g i j = true)
    (z0 : g.Zlo ≤ g.z i j) (z1 : g.z i j ≤ g.Zhi) (f0 : (r.A:ℤ) ≤ g.φ i j) (f1 : g.φ i j ≤ r.B) : (g.z i j).natAbs ∈ skip ∨ FarT r (g.φ i j) := by
  unfold leaf at ok
  rw [forceInt_eq, forceInt_eq] at ok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with (h | h) | (h | h) | h | h
  · omega
  · omega
  · omega
  · omega
  · exact .inr (deep_spec hc he ht h)
  · left
    obtain ⟨s, hs, e⟩ := List.any_eq_true.mp h
    rw [← Nat.eq_of_beq_eq_true e]; exact hs

theorem boxes_det {body : ℤ → ℤ → Bool} {A B : ℕ} {g : Lat} {a b : ℕ} (ok : boxes body A B g a b = true) : (g.E2*g.d1 - g.E1*g.d2 : ℤ).natAbs = 2*P := by
  unfold boxes at ok
  rw [forceInt_eq, Bool.and_eq_true, Bool.and_eq_true] at ok
  exact Nat.eq_of_beq_eq_true ok.1.1

/-- The result of a sweep for the angles from `A` to `B`: `z = ±X` is the input `X*2^(t-35)`. -/
def Clear (t : ℕ) (flip : Bool) (c ext A B : ℕ) (skip : List ℕ) : Prop := ∀ z K : ℤ, 2^23 ≤ z.natAbs → z.natAbs < 2^24 →
  (A:ℤ) ≤ z*2^(296+t) - K*(2*P) → z*2^(296+t) - K*(2*P) ≤ B → z.natAbs ∈ skip ∨ FarT ⟨flip, 0, 0, c, ext, 0⟩ (z*2^(296+t) - K*(2*P))

/-- From the check of all pairs to the inputs. -/
theorem signs_spec {body : Lat → ℤ → ℤ → Bool} {r : Arc} {d1 d2 k1 k2 : ℤ} {E1 E2 a b t : ℕ} {skip : List ℕ} (h1 : (E1:ℤ) = d1*(2^(296+t) : ℕ) - k1*(2*P))
    (h2 : (E2:ℤ) = d2*(2^(296+t) : ℕ) - k2*(2*P)) (ok : signs body r d1 d2 E1 E2 a b = true)
    (sound : ∀ (g : Lat) (i j i0 j0 : ℤ), g.E1 = E1 → g.E2 = E2 → body g i0 j0 = true → i0 ≤ i → i < i0 + (2^a : ℕ) → j0 ≤ j → j < j0 + (2^b : ℕ) →
      g.Zlo ≤ g.z i j → g.z i j ≤ g.Zhi → (r.A:ℤ) ≤ g.φ i j → g.φ i j ≤ r.B → (g.z i j).natAbs ∈ skip ∨ FarT r (g.φ i j)) :
    Clear t r.flip r.c r.ext r.A r.B skip := by
  intro z K z0 z1 f0 f1
  unfold signs at ok
  rw [Bool.and_eq_true] at ok
  have go : ∀ g : Lat, g.d1 = d1 → g.d2 = d2 → g.E1 = E1 → g.E2 = E2 → boxes (body g) r.A r.B g a b = true → g.Zlo ≤ z → z ≤ g.Zhi →
      z.natAbs ∈ skip ∨ FarT r (z*2^(296+t) - K*(2*P)) := by
    intro g e1 e2 e3 e4 ok l u
    obtain ⟨i, j, ez, eφ⟩ := pair_of (g := g) (U := (2^(296+t) : ℕ)) (k1 := k1) (k2 := k2) (by rw [e3, e1]; exact h1) (by rw [e4, e2]; exact h2) (boxes_det ok) z K
    have eφ' : g.φ i j = z*2^(296+t) - K*(2*P) := by rw [eφ]; push_cast; ring
    obtain ⟨i0, j0, hb, a1, a2, a3, a4⟩ := boxes_spec ok (by rw [ez]; exact l) (by rw [ez]; exact u) (by rw [eφ']; exact f0) (by rw [eφ']; exact f1)
    have := sound g i j i0 j0 e3 e4 hb a1 a2 a3 a4 (by rw [ez]; exact l) (by rw [ez]; exact u) (by rw [eφ']; exact f0) (by rw [eφ']; exact f1)
    rwa [ez, eφ'] at this
  rcases le_total 0 z with s | s
  · exact go _ rfl rfl rfl rfl ok.1 (by change (2:ℤ)^23 ≤ z; omega) (by change z ≤ (2:ℤ)^24-1; omega)
  · exact go _ rfl rfl rfl rfl ok.2 (by change -((2:ℤ)^24-1) ≤ z; omega) (by change z ≤ -(2:ℤ)^23; omega)

theorem shr (n : ℕ) : Nat.shiftRight P n = P/2^n := Nat.shiftRight_eq_div_pow _ _

theorem arcF_spec {t s : ℕ} {flip : Bool} {c ext top d1 d2 a b N K eta β : ℕ} {skip : List ℕ}
    (ok : arcF t s flip c ext top d1 d2 a b N K eta β skip = true) (hc : c ≤ 2^16) (he : ext ≤ 2^54) (ht : top ≤ 144) :
    Clear t flip c ext (cond flip (P - P/2^(s+1)) (P/2^(s+2))) (cond flip (P - P/2^(s+2)) (P/2^(s+1))) skip := by
  unfold arcF at ok
  simp only [forceNat_eq] at ok
  obtain ⟨d1', E1, k1, ok, h1⟩ := stepF_spec ok
  obtain ⟨d2', E2, k2, ok, h2⟩ := stepF_spec ok
  obtain ⟨v, ok, hv, rfl, rfl⟩ := vecsF_spec ok
  rw [show Nat.shiftRight P (Nat.add s 1) = P/2^(s+1) from shr _, show Nat.shiftRight P (Nat.add s 2) = P/2^(s+2) from shr _] at ok
  refine signs_spec h1 h2 ok fun g i j i0 j0 e1 e2 hb a1 a2 a3 a4 z0 z1 f0 f1 => ?_
  subst e1 e2
  obtain ⟨p, hp⟩ : ∃ p : ℕ, i = i0 + p := ⟨(i-i0).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, j = j0 + q := ⟨(j-j0).toNat, by omega⟩
  have p1 : p < 2^v.a := by omega
  have q1 : q < 2^v.b := by omega
  have l1 : p + 2^v.a*q < 2^v.a*2^v.b := by
    calc p + 2^v.a*q < 2^v.a + 2^v.a*q := Nat.add_lt_add_right p1 _
      _ = 2^v.a*(q+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ q1
  have m : (p + 2^v.a*q)%2^v.a = p := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p1]
  have d : (p + 2^v.a*q)/2^v.a = q := by rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt p1, Nat.zero_add]
  have := tile_spec hv hc hb l1
  rw [m, d, ← hp, ← hq] at this
  rcases this with h | h
  · exact leaf_spec hc he ht h z0 z1 f0 f1
  · exact .inr h

theorem tailF_spec {t s : ℕ} {flip : Bool} {c ext top d1 d2 : ℕ} {skip : List ℕ} (ok : tailF t s flip c ext top d1 d2 skip = true)
    (hc : c ≤ 2^16) (he : ext ≤ 2^54) (ht : top ≤ 144) :
    Clear t flip c ext (cond flip (P - P/2^s) (2^300)) (cond flip (P - 2^300) (P/2^s)) skip := by
  unfold tailF at ok
  simp only [forceNat_eq] at ok
  obtain ⟨d1', E1, k1, ok, h1⟩ := stepF_spec ok
  obtain ⟨d2', E2, k2, ok, h2⟩ := stepF_spec ok
  rw [show Nat.shiftRight P s = P/2^s from shr _] at ok
  refine signs_spec h1 h2 ok fun g i j i0 j0 e1 e2 hb a1 a2 a3 a4 z0 z1 f0 f1 => ?_
  have hi : i = i0 := by rw [pow_zero] at a2; push_cast at a2; omega
  have hj : j = j0 := by rw [pow_zero] at a4; push_cast at a4; omega
  rw [← hi, ← hj] at hb
  exact leaf_spec hc he ht hb z0 z1 f0 f1

end AsIfReal.Tanf
