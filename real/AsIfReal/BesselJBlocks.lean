import AsIfReal.BesselJChunk

/-!
A block that passes, the blocks of a chunk, and a chunk: what the sweep says about each of its inputs.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex
open scoped Real
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- `lanes_ok` for the fields of a structure of tests. The projections are reduced while the fields are variables:
a check of `tests.top` against `2^113*ones (2^15)` by `rfl` or `simp` evaluates the packed number (over 6 GiB). -/
theorem lanes_ok' {V : ℕ → ℤ} {Y : ℕ} {deep : ℕ → Bool} {m : ℕ} (hy : Fits 118 (2^15) (fun i => (V i + 2^113).toNat) Y)
    (b : ∀ i < 2^15, |V i| < 2^112) {ts : Tests} {L1 L2 L3 : Level} {S1 S2 S3 : Small} {T : ℕ}
    (h : scan (leaf 72 (15*2^63) (57*2^63) deep m) 15 Y (flags ts.l1 ts.l2 ts.l3 ts.s1 ts.s2 ts.s3 ts.top Y) 0 = true)
    (ets : ts = ⟨L1, L2, L3, S1, S2, S3, T⟩) (e1 : L1 = lvl (2^15) (57*2^63) 84) (e2 : L2 = lvl (2^15) (24*2^63) 79)
    (e3 : L3 = lvl (2^15) (31*2^62) 73) (e4 : S1 = sml (2^15) 108) (e5 : S2 = sml (2^15) 103) (e6 : S3 = sml (2^15) 97)
    (e7 : T = 2^113*ones (2^15)) : ∀ i < 2^15, Far (V i).natAbs ∨ deep (m+i) = true := by
  subst ets
  change scan (leaf 72 (15*2^63) (57*2^63) deep m) 15 Y (flags L1 L2 L3 S1 S2 S3 T Y) 0 = true at h
  rw [e1, e2, e3, e4, e5, e6, e7] at h
  exact lanes_ok hy b h

/-- One block that passes. -/
theorem block_ok (first : Bool) {ds : List ℤ} (hd : Sums ds) {e m s : ℕ} {z : ℤ × ℤ} (hm : 2^23+2^14 ≤ m) (hm' : m < 2^24)
    (hz : ‖cx 80 z - rotor (arg e m)‖ ≤ 1/2^71) {vs : List (Vec × Vec)} (hv : Rows 15 (2^e/2^20) vs) {deep : ℕ → Bool}
    {a : ℕ} (ha : a = (pi80*m*half e) >>> 23) (lo : 2^240 - 2^168 ≤ s*s*a) (hi : s*s*a ≤ 2^240 + 2^168)
    (h : gatherF ((2^103 >>> e)/m) (rows 0 ds) (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ (fun p q =>
      coefF first m s z p q vs fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) 0) = true) :
    ∀ i < 2^15, Seen first ds deep e (m-2^14+i) := by
  have a0 := arg_ge (e := e) (m := m) (by omega)
  have rt := root_ok (e := e) (by omega) hm' ha lo hi
  have v := ratio_near (e := e) (m := m) (by omega)
  obtain ⟨p, q, ef, near⟩ := gatherF_spec (V := 8/arg e m) (by positivity) ((div_le_one (by linarith)).mpr a0) v.1 v.2 ds 0 (2^80)
    ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ hd.ok.even (by have := hd.ok.short; omega) hd.ok.small (by norm_num)
  rw [ef] at h
  have zero (k : ℕ) (hk : k < 5) : ((Five.get ⟨0, 0, 0, 0, 0⟩ k : ℤ) : ℝ)/2^80 = 0 := by interval_cases k <;> simp [Five.get]
  have len : (ds.length:ℝ) ≤ 24 := by exact_mod_cast hd.ok.short
  obtain ⟨l, g, B, eg, hl, hB, hg⟩ := lanes_near first hd (e := e) (s := s) (z := z) (p := p) (q := q) hm rt hz
    (fun k hk => by
      have := (near k hk).1
      rw [zero k hk, zero_add] at this
      exact this.trans (by gcongr))
    (fun k hk => by
      have := (near k hk).2
      rw [zero k hk, zero_add] at this
      exact this.trans (by gcongr)) hv
  rw [eg] at h
  obtain ⟨A, ec, hA⟩ := comb_spec hl 0 0 (fun acc bias =>
    forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) 0)
  rw [ec, forceNat_eq, Nat.zero_add] at h
  have K : (((2^113 - 2^55*B : ℕ)) : ℤ) = 2^113 - 2^55*B := by
    have : 2^55*B ≤ 2^113 := by
      calc 2^55*B ≤ 2^55*2^58 := by gcongr
        _ = _ := by norm_num
    rw [Nat.cast_sub this]; norm_num
  have fit : Fits 118 (2^15) (fun i => (g i + 2^113).toNat) (A + (2^113 - 2^55*B)*ones (2^15)) := by
    have := fits_shifted (n := 2^15) (g := g) (k := 2^113) (A := A + (2^113 - 2^55*B)*ones (2^15))
      (by rw [Nat.cast_add, Nat.cast_mul, K, hA]; push_cast; ring)
      (fun i hi => by have := abs_lt.mp (hg i hi).1; push_cast; linarith [show (2:ℤ)^112 < 2^113 by norm_num])
      (fun i hi => by have := abs_lt.mp (hg i hi).1; push_cast; linarith [show (2:ℤ)^112 + 2^113 < 2^118 by norm_num])
    exact_mod_cast this
  have fit' : Fits 118 (2^15) (fun i => (g i + 2^113).toNat)
      (Nat.add A (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) B)) (ones (2^15)))) := fit
  intro i hi
  exact ⟨g i, (hg i hi).2, lanes_ok' fit' (fun i hi => (hg i hi).1) h tests.eq_1 rfl rfl rfl rfl rfl rfl rfl i hi⟩

/-- The error of the rotation after some turns. -/
theorem turn_near {z w : ℤ × ℤ} {a b : ℝ} {k : ℕ} (hk : k ≤ 60) (hz : ‖cx 80 z - rotor a‖ ≤ (3+5*k)/2^80) (hw : ‖cx 80 w - rotor b‖ ≤ 9/4/2^80) :
    ‖cx 80 (mulP 80 z w) - rotor (a+b)‖ ≤ (3+5*(k+1:ℕ))/2^80 := by
  have m := mul_near (rotor_norm a).le (rotor_norm b).le hz hw
  rw [← rotor_add] at m
  refine m.trans ?_
  have k' : (k:ℝ) ≤ 60 := by exact_mod_cast hk
  have : (3+5*(k:ℝ))/2^80*(9/4/2^80) ≤ 1/2/2^80 := by
    calc (3+5*(k:ℝ))/2^80*(9/4/2^80) ≤ (3+5*60)/2^80*(9/4/2^80) := by gcongr
      _ ≤ _ := by norm_num
  push_cast
  refine (add_le_add_left (add_le_add_right this _) _).trans (le_of_eq_of_le (b := (3+5*(k:ℝ)+9/4+1/2+2)/2^80) (by ring) ?_)
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem blocks_ok (first : Bool) {ds : List ℤ} (hd : Sums ds) {e : ℕ} {w : ℤ × ℤ} (hw : ‖cx 80 w - rotor (2^15*(2^e/2^20))‖ ≤ 9/4/2^80)
    {vs : List (Vec × Vec)} (hv : Rows 15 (2^e/2^20) vs) {deep : ℕ → Bool} : ∀ (n m : ℕ) (z : ℤ × ℤ) (s k : ℕ), 2^23+2^14 ≤ m →
    m + 2^15*n ≤ 2^24+2^14 → k+n ≤ 60 → ‖cx 80 z - rotor (arg e m)‖ ≤ (3+5*k)/2^80 →
    blocks first (rows 0 ds) deep (ones (2^15)) (half e) (2^103 >>> e) w vs tests n m z s = true →
    ∀ i < 2^15*n, Seen first ds deep e (m-2^14+i)
  | 0, m, z, s, k, _, _, _, _, _ => fun i hi => by omega
  | n+1, m, z, s, k, hm, hn, hk, hz, h => by
    have c1 : 2^23+2^14 ≤ m+2^15 := Nat.le_trans hm (Nat.le_add_right m _)
    have c2 : m+2^15 + 2^15*n ≤ 2^24+2^14 := by
      rw [Nat.mul_succ] at hn; rw [Nat.add_assoc, Nat.add_comm (2^15)]; exact hn
    have c3 : k+1+n ≤ 60 := by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact hk
    have c4 : m < 2^24 := by
      have a : m + 2^15 ≤ 2^24+2^14 := Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) m) hn
      have b : 2^24+2^14 < 2^24 + 2^15 := by norm_num
      exact Nat.lt_of_add_lt_add_right (Nat.lt_of_le_of_lt a b)
    have c5 : k ≤ 60 := Nat.le_trans (Nat.le_add_right k _) hk
    change forceNat (Nat.shiftRight (Nat.mul (Nat.mul pi80 m) (half e)) 23) (fun a => rootF a 4 s fun s =>
      forceNat (Nat.mul (Nat.mul s s) a) fun one' =>
      and (and (Nat.ble (2^240 - 2^168) one') (Nat.ble one' (2^240 + 2^168)))
      (forceNat (Nat.div (2^103 >>> e) m) fun v => gatherF v (rows 0 ds) (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ fun p q =>
      coefF first m s z p q vs fun l => comb l 0 0 fun acc bias =>
      forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
      and (scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) 0)
      (forceNat (Nat.add m (2^15)) fun m => mulF 80 z w fun z =>
        blocks first (rows 0 ds) deep (ones (2^15)) (half e) (2^103 >>> e) w vs tests n m z s))) = true at h
    rw [forceNat_eq] at h
    obtain ⟨s', es⟩ := rootF_some (α := Bool) (Nat.shiftRight (Nat.mul (Nat.mul pi80 m) (half e)) 23) 4 s
    rw [es, forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, forceNat_eq] at h
    obtain ⟨⟨lo, hi⟩, h⟩ := h
    have two : ∀ (v : ℕ) (R : Bool), gatherF v (rows 0 ds) (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ (fun p q =>
        coefF first m s' z p q vs fun l => comb l 0 0 fun acc bias =>
        forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
        and (scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) 0) R) =
        and (gatherF v (rows 0 ds) (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩ (fun p q =>
          coefF first m s' z p q vs fun l => comb l 0 0 fun acc bias =>
          forceNat (Nat.add acc (Nat.mul (Nat.sub (2^113) (Nat.mul (2^55) bias)) (ones (2^15)))) fun y =>
          scan (leaf 72 (15*2^63) (57*2^63) deep (m - 2^14)) 15 y (flags tests.l1 tests.l2 tests.l3 tests.s1 tests.s2 tests.s3 tests.top y) 0)) R := by
      intro v R
      obtain ⟨p, q, eg⟩ := gatherF_some v (rows 0 ds) (2^80) ⟨0, 0, 0, 0, 0⟩ ⟨0, 0, 0, 0, 0⟩
      obtain ⟨l, el⟩ := coefF_some first m s' z p q hv.1
      obtain ⟨A, B, ec⟩ := comb_some l 0 0
      rw [eg, eg, el, el, ec, ec, forceNat_eq, forceNat_eq]
    rw [two, Bool.and_eq_true] at h
    have z71 : ‖cx 80 z - rotor (arg e m)‖ ≤ 1/2^71 := hz.trans (by
      have : (k:ℝ) ≤ 60 := by exact_mod_cast c5
      calc (3+5*(k:ℝ))/2^80 ≤ (3+5*60)/2^80 := by gcongr
        _ ≤ _ := by norm_num)
    have first' := block_ok first hd hm c4 z71 hv rfl (Nat.le_of_ble_eq_true lo) (Nat.le_of_ble_eq_true hi) h.1
    have t := turn_near c5 hz hw
    have ea : arg e m + 2^15*(2^e/2^20) = arg e (m+2^15) := by unfold arg; push_cast; ring
    rw [ea] at t
    have h2 := h.2
    rw [forceNat_eq, mulF_eq] at h2
    have h2' : blocks first (rows 0 ds) deep (ones (2^15)) (half e) (2^103 >>> e) w vs tests n (m+2^15) (mulP 80 z w) s' = true := h2
    have rest := blocks_ok first hd hw hv n (m+2^15) (mulP 80 z w) s' (k+1) c1 c2 c3 t h2'
    intro i hi
    by_cases c : i < 2^15
    · exact first' i c
    · have := rest (i-2^15) (by omega)
      rwa [show m+2^15-2^14+(i-2^15) = m-2^14+i by omega] at this

/-- A chunk that passes: `n` blocks from the input `2^23 + 2^20*j` on. -/
theorem chunk_ok (first : Bool) {ds : List ℤ} (hd : Sums ds) {deep : ℕ → ℕ → Bool} {e j n : ℕ} {js : List ℕ} (he : e ≤ 124) (hj : j < 8) (hn : n ≤ 32)
    (h : chunk first ds deep e js n = true) (jm : j ∈ js) : ∀ i < 2^15*n, Seen first ds (deep e) e (2^23+2^20*j+i) := by
  have d1 : 2^23+2^14 ≤ 2^23+2^14+2^20*j := by omega
  have d2 : 2^23+2^14+2^20*j + 2^15*n ≤ 2^24+2^14 := by omega
  have d3 : 4 + n ≤ 60 := by omega
  have sq (k : ℕ) (hk : e+k ≤ 170) : ‖cx 400 (sqIter k (sqIter e base)) - rotor (2^k*(2^e/2^20))‖ ≤ 1/2^200 := by
    rw [sqIter_add]
    have := sqIter_near (by omega : e+k ≤ 190) base_near
    rw [show 2^(e+k)*(1/2^20 : ℝ) = 2^k*(2^e/2^20) by rw [pow_add]; ring] at this
    refine this.trans ?_
    have p : (2:ℝ)^(e+k) ≤ 2^170 := pow_le_pow_right₀ (by norm_num) hk
    calc _ ≤ (2:ℝ)^170*(8/2^400) := by
          have : (0:ℝ) ≤ 3/2^400 := by positivity
          have : (2:ℝ)^(e+k)*(8/2^400) ≤ 2^170*(8/2^400) := by gcongr
          linarith
      _ ≤ _ := by norm_num
  have hi (k : ℕ) (hk : k < 10) : ‖cx 80 ((sqList 80 10 (sqIter 14 (sqIter e base)))[k]'(by simp [sqList, hk])) - rotor (2^(14+k)*(2^e/2^20))‖ ≤ 9/4/2^80 := by
    have := sqList_near (g := 80) (n := 10) (by norm_num) hk (by norm_num) (z := sqIter 14 (sqIter e base)) (θ := 2^14*(2^e/2^20)) (e := 1/2^200)
      (fun k _ hk => by
        rw [sqIter_add, show 2^k*(2^14*(2^e/2^20) : ℝ) = 2^(14+k)*(2^e/2^20) by rw [pow_add]; ring]
        exact sq _ (by omega))
    rw [show 2^k*(2^14*(2^e/2^20) : ℝ) = 2^(14+k)*(2^e/2^20) by rw [pow_add]; ring] at this
    exact this.trans (by norm_num)
  have lo (k : ℕ) (hk : k < 14) : ‖cx 56 ((sqList 56 14 (sqIter e base))[k]'(by simp [sqList, hk])) - rotor (2^k*(2^e/2^20))‖ ≤ 9/4/2^56 := by
    have := sqList_near (g := 56) (n := 14) (by norm_num) hk (by norm_num) (z := sqIter e base) (θ := 2^e/2^20) (e := 1/2^200)
      (fun k _ hk => sq _ (by omega))
    exact this.trans (by norm_num)
  unfold chunk at h
  rw [squaresF_eq, listF_eq, listF_eq] at h
  generalize sqIter e base = z at *
  have h14 := hi 0 (by norm_num)
  have h15 := hi 1 (by norm_num)
  have h20 := hi 6 (by norm_num)
  have h21 := hi 7 (by norm_num)
  have h22 := hi 8 (by norm_num)
  have h23 := hi 9 (by norm_num)
  clear hi
  obtain ⟨z14, z15, y0, y1, y2, y3, z20, z21, z22, z23, hH⟩ : ∃ a b c d e f g h i j,
      sqList 80 10 (sqIter 14 z) = [a, b, c, d, e, f, g, h, i, j] := by
    have lH : (sqList 80 10 (sqIter 14 z)).length = 10 := by simp [sqList]
    generalize sqList 80 10 (sqIter 14 z) = H at lH
    match H, lH with
    | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩
  simp only [hH, List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceAdd] at h14 h15 h20 h21 h22 h23
  rw [hH] at h
  simp only [forceInt_eq] at h
  obtain ⟨sv, hsv, es⟩ := seed_ok (h := 2^e/2^20) (h14.trans (by norm_num))
  rw [es] at h
  have zs : ∀ j (hj : j < (sqList 56 14 z ++ [(z14.1 >>> 24, z14.2 >>> 24)]).length),
      ‖cx 56 (sqList 56 14 z ++ [(z14.1 >>> 24, z14.2 >>> 24)])[j] - rotor (2^(0+j)*(2^e/2^20))‖ ≤ 9/4/2^56 := by
    intro j hj
    have ls : (sqList 56 14 z).length = 14 := by simp [sqList]
    rw [Nat.zero_add]
    by_cases c : j < 14
    · rw [List.getElem_append_left (by omega)]; exact lo j c
    · have : j = 14 := by simp [ls] at hj; omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [ls, Nat.sub_self, List.getElem_cons_zero]
      have := cut_near 56 24 z14.1 z14.2
      exact (norm_sub_le_norm_sub_add_norm_sub _ (cx 80 z14) _).trans ((add_le_add this h14).trans (by norm_num))
  obtain ⟨vs, hvs, ev⟩ := buildF_spec _ 0 sv (by simp [sqList]) zs hsv
  rw [show (2:ℕ)^0 = 1 by rfl, ones_one] at ev
  rw [ev, rowsF_eq, testsF_eq, List.all_eq_true] at h
  replace h := h j jm
  have turnC (b : Bool) (z x : ℤ × ℤ) (f : ℤ × ℤ → Bool) : cond b (mulF 80 z x f) (f z) = f (cond b (mulP 80 z x) z) := by
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, mulF_eq]
  simp only [turnC] at h
  simp only [mulF_eq, forceNat_eq] at h
  -- the turn to the first center
  have start := turn_near (k := 0) (by norm_num) (z := z23) (w := z14) (h23.trans (by norm_num)) h14
  have step (b : Bool) (z x : ℤ × ℤ) (a c : ℝ) (k : ℕ) (hk : k ≤ 60) (hz : ‖cx 80 z - rotor a‖ ≤ (3+5*k)/2^80)
      (hx : ‖cx 80 x - rotor c‖ ≤ 9/4/2^80) : ‖cx 80 (cond b (mulP 80 z x) z) - rotor (a + cond b c 0)‖ ≤ (3+5*(k+1:ℕ))/2^80 := by
    cases b
    · simp only [Bool.cond_false, add_zero]
      refine hz.trans ?_
      gcongr; linarith
    · exact turn_near hk hz hx
  have r1 := step (Nat.testBit j 0) _ z20 _ _ _ (by norm_num) start h20
  have r2 := step (Nat.testBit j 1) _ z21 _ _ _ (by norm_num) r1 h21
  have r3 := step (Nat.testBit j 2) _ z22 _ _ _ (by norm_num) r2 h22
  have ang : 2^23*(2^e/2^20) + 2^14*(2^e/2^20) + cond (Nat.testBit j 0) (2^20*(2^e/2^20)) 0 + cond (Nat.testBit j 1) (2^21*(2^e/2^20)) 0 +
      cond (Nat.testBit j 2) (2^22*(2^e/2^20)) 0 = arg e (2^23+2^14+2^20*j) := by
    unfold arg
    push_cast
    interval_cases j <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;> ring
  rw [ang] at r3
  obtain ⟨s, hs⟩ := rootF_some (α := Bool) (Nat.shiftRight (Nat.mul (Nat.mul pi80 (2^23+2^14+2^20*j)) (Nat.add 1 (Nat.mod (Nat.add e 1) 2))) 23) 9 (2^80*3/10)
  rw [hs] at h
  have := blocks_ok first hd h15 hvs n (2^23+2^14+2^20*j) _ s 4 d1 d2 d3 r3 h
  intro i hi
  have := this i hi
  rwa [show 2^23+2^14+2^20*j-2^14+i = 2^23+2^20*j+i by omega] at this

end AsIfReal.BesselJ
