import AsIfReal.TanfBox

/-!
The test of all lanes of a box.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ Real
open AsIf.BesselJ (Level levelF bad scan)
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

theorem topE_spec {v n : ℕ} (h0 : 0 < v) (hv : v < 2^n) : 2^(topE v n) ≤ v ∧ v < 2^(topE v n + 1) := topBit_spec v n h0 hv

/-- A lane without a mark is at least `thr` away from all multiples of `2^e`. -/
theorem unmarked {n thr e A0 Y : ℕ} {G : ℕ → ℤ} (hthr : 2*thr ≤ 2^112) (he : e ≤ 112) (hy : Fits 118 n (fun i => (G i + A0).toNat) Y)
    (lo : ∀ i < n, 0 ≤ G i + A0) (hi : ∀ i < n, G i + A0 < 2^114) {i : ℕ} (h' : i < n) (h : (bad (lvl n thr e) Y).testBit (118*i+113) ≠ true)
    (M : ℤ) : (thr:ℤ) ≤ |G i + A0 - M*2^e| := by
  have r : 2*thr ≤ ((G i + A0).toNat + thr) % 2^e := by
    by_contra c; exact h (bad_bit hthr he hy (fun i hi' => by have := lo i hi'; have := hi i hi'; omega) h' (by omega))
  have e1 : (((G i + A0).toNat + thr : ℕ) : ℤ) = G i + A0 - M*2^e + thr + M*2^e := by
    rw [Nat.cast_add, Int.toNat_of_nonneg (lo i h')]; ring
  have r' : (2*thr:ℤ) ≤ (G i + A0 - M*2^e + thr) % 2^e := by
    have : ((2*thr:ℕ):ℤ) ≤ ((((G i + A0).toNat + thr) % 2^e : ℕ) : ℤ) := by exact_mod_cast r
    rw [Int.natCast_emod, e1] at this
    push_cast at this
    rwa [Int.add_mul_emod_self_right] at this
  by_contra c
  have c := abs_lt.mp (not_le.mp c)
  have b : (2*thr:ℤ) < 2^e := lt_of_le_of_lt r' (Int.emod_lt_of_pos _ (by positivity))
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at r'
  linarith

/-- The lanes that are not visited are not marked. -/
theorem lanesF_spec {body : ℤ → ℤ → Bool} {v : Vecs} {thr e acc k : ℕ} {i j : ℤ} (one : v.one = ones (2^v.a*2^v.b)) (tp : v.tp = 2^113*ones (2^v.a*2^v.b))
    (ok : lanesF body v (lvl (2^v.a*2^v.b) thr e) acc k i j = true) {l : ℕ} (hl : l < 2^v.a*2^v.b) :
    body (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)) = true ∨
      (bad (lvl (2^v.a*2^v.b) thr e) (acc + k*ones (2^v.a*2^v.b))).testBit (118*l+113) ≠ true := by
  unfold lanesF at ok
  rw [forceNat_eq, one, tp] at ok
  change scan _ (v.a+v.b) 0 (bad (lvl (2^v.a*2^v.b) thr e) (acc + k*ones (2^v.a*2^v.b)) &&& (2^113*ones (2^v.a*2^v.b))) 0 = true at ok
  by_cases F : (bad (lvl (2^v.a*2^v.b) thr e) (acc + k*ones (2^v.a*2^v.b))).testBit (118*l+113) = true
  · left
    have tb : (2^113*ones (2^v.a*2^v.b)).testBit (118*l+113) = true := by
      have := const_fits (n := 2^v.a*2^v.b) (a := 2^113) (by norm_num)
      rw [this.1, testBit_pack this.2 (by decide)]
      simp only [hl, decide_true, Bool.true_and]
      exact bit113 le_rfl (by norm_num)
    have := scan_spec (v.a+v.b) 0 _ 0 (by positivity) ok l (by rw [pow_add]; exact hl) (by rw [Nat.testBit_and, F, tb]; rfl)
    rw [Nat.zero_add] at this
    exact this
  · exact Or.inr F

/-- The same distance in both units. -/
theorem scale_far {m h e c ext : ℕ} {q : ℕ} {v thr bud G t : ℝ} (hm : h + 110 = e + m) (v0 : 0 < v) (v1 : c*(v*2^110/2^m)/2^48 + bud ≤ thr)
    (near : |v*2^110/2^m - (t+G)| + (ext*(1+(v/2^110)^2)+1)*2^110/2^m ≤ bud) (far : thr ≤ |t + G - (2*q+1)*2^e|) (half : 2*thr ≤ 2^e) :
    allow c ext v ≤ |v - (2*q+1)*2^h| ∧ 2*allow c ext v ≤ 2^h := by
  unfold allow
  have M : (0:ℝ) < 2^m := by positivity
  have k0 : (0:ℝ) < 2^110/2^m := by positivity
  have mid : (2*(q:ℝ)+1)*2^h*(2^110/2^m) = (2*q+1)*2^e := by
    have : (2:ℝ)^h*2^110 = 2^e*2^m := by rw [← pow_add, ← pow_add, hm]
    field_simp; linarith
  have mid' : (2:ℝ)^h*(2^110/2^m) = 2^e := by
    have : (2:ℝ)^h*2^110 = 2^e*2^m := by rw [← pow_add, ← pow_add, hm]
    field_simp; linarith
  rw [← mul_le_mul_iff_left₀ k0, ← mul_le_mul_iff_left₀ (b := 2*_) k0, mid', mul_assoc 2]
  have e1 : |v - (2*q+1)*2^h| * (2^110/2^m) = |v*2^110/2^m - (2*q+1)*2^e| := by
    have : v*2^110/2^m - (2*(q:ℝ)+1)*2^e = (v - (2*q+1)*2^h)*(2^110/2^m) := by rw [sub_mul, mid]; ring
    rw [this, abs_mul, abs_of_pos k0]
  rw [e1]
  have tri : |t + G - (2*q+1)*2^e| ≤ |v*2^110/2^m - (t+G)| + |v*2^110/2^m - (2*q+1)*2^e| := by
    have : t + G - (2*(q:ℝ)+1)*2^e = -(v*2^110/2^m - (t+G)) + (v*2^110/2^m - (2*q+1)*2^e) := by ring
    rw [this]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  have e2 : (((c:ℝ)-1/16)*v/2^48 + ext*(1+(v/2^110)^2) + 1)*(2^110/2^m) =
      c*(v*2^110/2^m)/2^48 - 1/16*(v*2^110/2^m)/2^48 + (ext*(1+(v/2^110)^2)+1)*2^110/2^m := by ring
  rw [e2]
  have : 0 ≤ 1/16*(v*2^110/2^m)/2^48 := by positivity
  have := abs_nonneg (v*2^110/2^m - (t+G))
  constructor <;> linarith

theorem sumF_false {T s sh : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (h : ∀ acc bias err c, f acc bias err c = false) (ws : List (ℕ × ℕ)) :
    ∀ c acc bias err : ℕ, sumF T s sh ws c acc bias err f = false := by
  induction ws with
  | nil => intro c acc bias err; exact h _ _ _ _
  | cons w ws ih =>
    intro c acc bias err
    change forceNat (Nat.shiftRight c s) (fun a => forceNat (Nat.shiftRight (c*T) sh) fun c => forceNat (acc + a*w.1) fun acc => forceNat (bias + a) fun bias =>
      forceNat (err + a*w.2) fun err => sumF T s sh ws c acc bias err f) = false
    simp only [forceNat_eq]
    exact ih _ _ _ _

theorem tile_spec {body : ℤ → ℤ → Bool} {r : Arc} {g : Lat} {v : Vecs} {i j : ℤ} (hv : VecsOk g.E1 g.E2 r.c v) (hc : r.c ≤ 2^16)
    (ok : tile body r g v i j = true) {l : ℕ} (hl : l < 2^v.a*2^v.b) :
    body (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)) = true ∨ FarT r (g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ))) := by
  unfold tile at ok
  rw [forceInt_eq] at ok
  obtain ⟨φ0, hφ⟩ : ∃ φ0, φ0 = g.φ (i + ((2^v.a/2 : ℕ):ℤ)) (j + ((2^v.b/2 : ℕ):ℤ)) := ⟨_, rfl⟩
  change tanG r (g.φ (i + ((2^v.a/2 : ℕ):ℤ)) (j + ((2^v.b/2 : ℕ):ℤ))).toNat _ = true at ok
  rw [← hφ] at ok
  obtain ⟨T, ok, T0, Tt, p0, hp⟩ := tanG_spec ok
  obtain ⟨m, hm⟩ : ∃ m, m = topE T r.top := ⟨_, rfl⟩
  have tT := topE_spec T0 Tt
  rw [← hm] at tT
  rw [forceNat_eq, ← hm, forceNat_eq] at ok
  have hs1 : Nat.shiftRight (Nat.add (Nat.pow 2 220) (Nat.mul T T)) 54 = (2^220+T*T)/2^54 := Nat.shiftRight_eq_div_pow _ _
  rw [hs1] at ok
  -- the sum
  have small : ∀ l < 2^v.a*2^v.b, |tanAt v.eta (lane v.eta g.E1 g.E2 v.a v.b l)| ≤ 17/64 ∧
      2^54*|tanAt v.eta (lane v.eta g.E1 g.E2 v.a v.b l)| ≤ (v.w1:ℝ) + 2 := fun l hl => by
    have a := (lane_le (η := v.eta) (E1 := g.E1) (E2 := g.E2) hl)
    have b := tanAt_small hv.eta (a.trans hv.reach)
    have := hv.reach
    have := hv.w1
    constructor <;> linarith
  by_cases hT : T ≤ 2^(110+v.eta)
  swap
  · exfalso
    refine absurd ok ?_
    rw [Bool.not_eq_true]
    refine sumF_false (fun acc bias err c => ?_) _ _ _ _ _
    rw [forceNat_eq, forceNat_eq, show Nat.ble T (Nat.pow 2 (Nat.add 110 v.eta)) = false from ble_false hT]; rfl
  have cT : ((2^220+T*T : ℕ):ℝ) = 2^220+(T:ℝ)*T := by rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have C0 : ((((2^220+T*T)/2^54 : ℕ)):ℝ) ≤ (2^220+(T:ℝ)*T)/2^54 := by
    have := (floor_two (2^220+T*T) 54).1; rw [cT] at this; exact this
  have C1 : (2^220+(T:ℝ)*T)/2^54 ≤ ((((2^220+T*T)/2^54 : ℕ)):ℝ) + (1:ℕ) := by
    have := (floor_two (2^220+T*T) 54).2; rw [cT] at this; rw [Nat.cast_one]; exact this
  have L15 := hv.len
  obtain ⟨acc, bias, err, c', G, hf, hg, hc0, hc1, hn⟩ := sumF_spec (s := m+v.eta) (fun l hl => (small l hl).1) hT (by have := hv.eta; omega) v.ws 1 _ 0 0 0 _ _
    hv.pow le_rfl (by omega) C0 C1 (Lanes.zero _)
  have ok := (hf _).symm.trans ok
  rw [forceNat_eq, forceNat_eq, Bool.and_eq_true] at ok
  obtain ⟨gu, ok⟩ := ok
  simp only [Bool.and_eq_true, Nat.ble_eq] at gu
  obtain ⟨⟨_, m80⟩, ⟨hR, hb⟩, hbud⟩ := gu
  have hs2 : Nat.shiftRight c' (Nat.add m v.eta) = c'/2^(m+v.eta) := Nat.shiftRight_eq_div_pow _ _
  have hs3 : Nat.shiftRight (Nat.mul r.ext ((2^220+T*T)/2^54)) (Nat.add m 53) = r.ext*((2^220+T*T)/2^54)/2^(m+53) := Nat.shiftRight_eq_div_pow _ _
  rw [hs2, hs3] at hbud
  have hs4 : Nat.div (Nat.shiftLeft T 110) (Nat.pow 2 m) = T*2^110/2^m := by
    change Nat.shiftLeft T 110/2^m = _; rw [show Nat.shiftLeft T 110 = T*2^110 from Nat.shiftLeft_eq _ _]
  rw [hs4] at ok
  obtain ⟨t, ht⟩ : ∃ t, t = T*2^110/2^m := ⟨_, rfl⟩
  rw [← ht] at ok
  -- every lane
  have cosh : ∀ x : ℝ, |x| ≤ 1/4 → cos (x/2^v.eta) ≠ 0 := fun x hx => by
    have p1 : (1:ℝ) ≤ 2^v.eta := one_le_pow₀ (by norm_num)
    have : |x/2^v.eta| ≤ 1/4 := by
      rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < 2^v.eta)]; exact (div_le_self (abs_nonneg _) p1).trans hx
    have a := abs_le.mp this
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).ne'
  have cos0 : cos (ang r.flip φ0) ≠ 0 := fun h => by rw [tan_eq_sin_div_cos, h, div_zero] at p0; exact lt_irrefl _ p0
  have angle : ∀ l, tan (ang r.flip (g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)))) = tan (ang r.flip φ0 + lane v.eta g.E1 g.E2 v.a v.b l/2^v.eta) := fun l => by
    have e : g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)) = φ0 + ((((l%2^v.a : ℕ):ℤ) - ((2^v.a/2 : ℕ):ℤ))*g.E1 + (((l/2^v.a : ℕ):ℤ) - ((2^v.b/2 : ℕ):ℤ))*g.E2) := by
      rw [hφ]; unfold Lat.φ; ring
    rw [e, ang_add]
    congr 2
    unfold lane
    rw [reach_eq]
    unfold scaled
    generalize 2^v.a/2 = A'; generalize 2^v.b/2 = B'; generalize l%2^v.a = l1; generalize l/2^v.a = l2
    push_cast
    field_simp; ring
  have all : ∀ l < 2^v.a*2^v.b, |tan (ang r.flip (g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ))))*2^220/2^m - (t+G l)| +
        (r.ext*(1+(tan (ang r.flip (g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)))))^2)+1)*2^110/2^m ≤ (v.bud:ℝ) ∧
      |tan (ang r.flip (g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ))))*2^220/2^m - t| < (bias:ℝ)*v.w1 + 2*v.bud ∧ |(G l:ℝ)| ≤ (bias:ℝ)*v.w1 + 2*v.bud := fun l hl => by
    obtain ⟨n1, n2⟩ := hn l hl
    rw [Int.cast_zero, sub_zero, Nat.cast_zero, sub_zero] at n1 n2
    rw [sub_zero] at n2
    refine lane_near (y := tanAt v.eta (lane v.eta g.E1 g.E2 v.a v.b l)) (τ := tan (lane v.eta g.E1 g.E2 v.a v.b l/2^v.eta)) m80 tT.2 p0 hp hT rfl (small l hl).1 hv.eta (small l hl).2 rfl hv.z hv.len
      hc1 n1 n2 hb ?_ ht ?_
    · exact hbud
    · rw [angle l]; exact tan_sum cos0 (cosh _ ((lane_le hl).trans hv.reach))
  have tb : 2^110 ≤ t ∧ t < 2^111 := by
    rw [ht]; constructor
    · rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]; exact Nat.mul_le_mul_right _ tT.1
    · rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc T*2^110 < 2^(m+1)*2^110 := Nat.mul_lt_mul_of_pos_right tT.2 (by positivity)
        _ = _ := by rw [pow_succ]; ring
  change bias*v.w1 + 2*v.bud ≤ 2^109 at hR
  change bias ≤ 2^58 at hb
  have Gs : ∀ l < 2^v.a*2^v.b, |G l| ≤ 2^109 := fun l hl => by
    have a := (all l hl).2.2
    have b : (bias:ℝ)*v.w1 + 2*v.bud ≤ 2^109 := by exact_mod_cast hR
    exact_mod_cast a.trans b
  have fits : ∀ A0 : ℕ, 2^113 ≤ A0 → A0 + 2^110 ≤ 2^114 → Fits 118 (2^v.a*2^v.b) (fun i => (G i + A0).toNat) (acc + (A0 - 2^55*bias)*ones (2^v.a*2^v.b)) ∧
      (∀ i < 2^v.a*2^v.b, 0 ≤ G i + A0) ∧ ∀ i < 2^v.a*2^v.b, G i + A0 < 2^114 := fun A0 h1 h2 => by
    have lo : ∀ i < 2^v.a*2^v.b, 0 ≤ G i + A0 := fun i hi => by have := abs_le.mp (Gs i hi); omega
    have hi : ∀ i < 2^v.a*2^v.b, G i + A0 < 2^114 := fun i hi => by have := abs_le.mp (Gs i hi); omega
    refine ⟨fits_shifted ?_ lo (fun i h => (hi i h).trans (by norm_num)), lo, hi⟩
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), hg.val]; push_cast; ring
  have hbu := hv.bud
  obtain ⟨φ, hφl⟩ : ∃ φ, φ = g.φ (i + ((l%2^v.a : ℕ):ℤ)) (j + ((l/2^v.a : ℕ):ℤ)) := ⟨_, rfl⟩
  obtain ⟨a1, a2, _⟩ := all l hl
  rw [← hφl] at a1 a2 ⊢
  have u1 : tanV r.flip φ*2^110/2^m = tan (ang r.flip φ)*2^220/2^m := by unfold tanV; ring
  have u2 : tanV r.flip φ/2^110 = tan (ang r.flip φ) := by unfold tanV; field_simp
  rw [← u1] at a1 a2
  rw [← u2] at a1
  have a2 := abs_lt.mp a2
  have M : (0:ℝ) < 2^m := by positivity
  have t0 : (2:ℝ)^110 ≤ t := by exact_mod_cast tb.1
  have t1 : (t:ℝ) < 2^111 := by exact_mod_cast tb.2
  have R1 : (bias:ℝ)*v.w1 + 2*v.bud ≤ 2^109 := by exact_mod_cast hR
  have cc : (0:ℝ) ≤ r.c := Nat.cast_nonneg _
  have bb : (0:ℝ) ≤ v.bud := Nat.cast_nonneg _
  have two : (1:ℝ) < 2 := by norm_num
  cases one : (and (Nat.ble (Nat.add (Nat.pow 2 110) (Nat.add (Nat.mul bias v.w1) (Nat.mul 2 v.bud))) t)
      (Nat.ble (Nat.add t (Nat.add (Nat.mul bias v.w1) (Nat.mul 2 v.bud))) (Nat.pow 2 111))) with
  | true =>
    rw [one, Bool.cond_true, forceNat_eq, hv.l1] at ok
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at one
    have o1 : (2:ℝ)^110 + (bias*v.w1 + 2*v.bud) ≤ t := by exact_mod_cast one.1
    have o2 : (t:ℝ) + (bias*v.w1 + 2*v.bud) ≤ 2^111 := by exact_mod_cast one.2
    rcases lanesF_spec hv.one hv.tp ok hl with h | h
    · exact Or.inl h
    right
    intro h' q lo hi
    obtain ⟨F, f0, f1⟩ := fits (t + (2^113+2^86)) ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
      ((Nat.add_le_add_right (Nat.add_le_add_right tb.2.le _) _).trans (by norm_num))
    have far := unmarked (A0 := t + (2^113+2^86)) (thr := r.c*2^63+2*v.bud) (by omega) (by decide) F f0 f1 hl h (q+1+2^26)
    have V0 : (2:ℝ)^110 < tanV r.flip φ*2^110/2^m := by linarith
    have V1 : tanV r.flip φ*2^110/2^m < 2^111 := by linarith
    rw [lt_div_iff₀ M] at V0
    have V1' := V1
    rw [div_lt_iff₀ M] at V1'
    have v0 : (2:ℝ)^m < tanV r.flip φ := by linarith
    have v1 : tanV r.flip φ < 2^(m+1) := by rw [pow_succ]; linarith [show (2:ℝ)^111 = 2*2^110 by norm_num]
    have b1 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo v1)
    have b2 := (pow_lt_pow_iff_right₀ two).mp (v0.trans hi)
    refine scale_far (m := m) (e := 86) (thr := ((r.c*2^63+2*v.bud : ℕ):ℝ)) (bud := v.bud) (G := G l) (t := t) (by omega) (M.trans v0) ?_ a1 ?_ ?_
    · push_cast
      have : (r.c:ℝ)*(tanV r.flip φ*2^110/2^m) ≤ r.c*2^111 := by gcongr
      linarith
    · have := (Int.cast_le (R := ℝ)).mpr far
      rw [Int.cast_abs, Int.cast_natCast] at this
      refine this.trans (le_of_eq ?_)
      congr 1; push_cast; ring
    · have h : 2*(r.c*2^63+2*v.bud) ≤ 2^86 := by omega
      exact_mod_cast h
  | false =>
    rw [one, Bool.cond_false, forceNat_eq, hv.l2] at ok
    rcases lanesF_spec hv.one hv.tp ok hl with h | h
    · exact Or.inl h
    right
    intro h' q lo hi
    obtain ⟨F, f0, f1⟩ := fits (t + 2^113) (Nat.le_add_left _ _) ((Nat.add_le_add_right (Nat.add_le_add_right tb.2.le _) _).trans (by norm_num))
    have V0 : (2:ℝ)^109 < tanV r.flip φ*2^110/2^m := by linarith [show (2:ℝ)^110 = 2^109+2^109 by norm_num]
    have V1 : tanV r.flip φ*2^110/2^m < 2^112 := by linarith [show (2:ℝ)^112 = 2^111+4*2^109 by norm_num]
    rw [lt_div_iff₀ M] at V0
    have V1' := V1
    rw [div_lt_iff₀ M] at V1'
    have v0 : (2:ℝ)^m < 2*tanV r.flip φ := by linarith [show (2:ℝ)^110 = 2*2^109 by norm_num]
    have v1 : tanV r.flip φ < 2^(m+2) := by rw [pow_add]; linarith [show (2:ℝ)^112 = 4*2^110 by norm_num]
    have b1 := (pow_lt_pow_iff_right₀ two).mp (lt_of_le_of_lt lo v1)
    have b2 := (pow_lt_pow_iff_right₀ two).mp (show (2:ℝ)^m < 2^(h'+25+1) by rw [pow_succ]; linarith)
    have far := unmarked (A0 := t + 2^113) (thr := 2*(r.c*2^63+2*v.bud)) (by omega) (by decide) F f0 f1 hl h ((2*q+1)*2^(h'+25-m)+2^28)
    refine scale_far (m := m) (e := h'+25-m+85) (thr := ((2*(r.c*2^63+2*v.bud) : ℕ):ℝ)) (bud := v.bud) (G := G l) (t := t) (by omega) (by linarith) ?_ a1 ?_ ?_
    · push_cast
      have : (r.c:ℝ)*(tanV r.flip φ*2^110/2^m) ≤ r.c*2^112 := by gcongr
      linarith
    · have := (Int.cast_le (R := ℝ)).mpr far
      rw [Int.cast_abs, Int.cast_natCast] at this
      refine this.trans (le_of_eq ?_)
      rw [pow_add]
      congr 1; push_cast; ring
    · have h : 2*(2*(r.c*2^63+2*v.bud)) ≤ 2^85 := by omega
      have h' : ((2*(2*(r.c*2^63+2*v.bud)) : ℕ):ℝ) ≤ ((2^85 : ℕ):ℝ) := Nat.cast_le.mpr h
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h'
      exact h'.trans (pow_le_pow_right₀ two.le (by omega))

end AsIfReal.Tanf
