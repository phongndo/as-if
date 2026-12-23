import AsIf.MathCore.BesselJWaves
import AsIf.MathCore.Compare
import AsIf.MathCore.TrigammaLeft
import AsIf.MathCore.TrigammaParts

/-! The code of `as_if_trigammaf_cr` for a negative input, with the evaluator of `BesselJRun.lean`. -/

namespace AsIf.Trigamma
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.BesselJ.Run

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r s : DF} {x : W} {v h l a b : Int} {e u : Nat} {k : Int → Int → Nat → Bool}

/-! ### Words and one step -/

theorem zero_is : Is 0x00000000#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩
theorem one_is : Is 0x3f800000#32 (2^149) := ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

theorem words_is : Is 0x40000000#32 (2*2^149) ∧ Is (fneg 0x40400000#32) (-3*2^149) ∧ Is (fneg 0x40a00000#32) (-5*2^149) ∧
    Is (fneg 0x40800000#32) (-4*2^149) ∧ Is 0x3f000000#32 (2^148) ∧ Is (fneg 0x3f000000#32) (-2^148) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by unfold finite; decide, by decide +kernel, by decide +kernel⟩

theorem limits : (finite 0x40000000#32 ∧ val 0x40000000#32 = 2*2^149) ∧ (finite 0x40800000#32 ∧ val 0x40800000#32 = 4*2^149) ∧
    (finite 0x40c00000#32 ∧ val 0x40c00000#32 = 6*2^149) ∧ (finite 0x41200000#32 ∧ val 0x41200000#32 = 10*2^149) ∧
    (finite 0x57800000#32 ∧ val 0x57800000#32 = 2^48*2^149) ∧ (finite 0x4b800000#32 ∧ val 0x4b800000#32 = 2^24*2^149) := by
  unfold finite; decide +kernel

/-- `fmaf`. -/
noncomputable def fmaK (U : Nat) (a b c : Int) (k : Int → Nat → Bool) : Bool :=
  forceInt (a*b + c*2^149) fun x => rnd 149 U x fun _ p e => forceNat (Nat.sub e 149) fun e => k p e

theorem fmaK_sound {a b c : W} {x y z : Int} {U : Nat} {k : Int → Nat → Bool} (ha : Is a x) (hb : Is b y) (hc : Is c z)
    (h : fmaK U x y z k = true) : ∃ p e, Is (fmaf a b c) p ∧ k p e = true := by
  unfold fmaK at h
  rw [forceInt_eq] at h
  obtain ⟨e, sm, h⟩ := rnd_sound h
  rw [forceNat_eq] at h
  exact ⟨_, _, fma_is ha.fin ha.eq hb.fin hb.eq hc sm, h⟩

/-- `x - rint x`. -/
theorem rint_is {x : W} (f : finite x) (small : (val x).natAbs ≤ 2^173) :
    Is (fneg (rintf x)) (-(nearestInt (val x) (2^149)*2^149)) := by
  have b := nearestInt_bounds (val x) (d := 2^149) (Nat.pow_pos (by decide))
  have shape : rintf x = store (nearestInt (val x) (2^149)*2^149) (decide (F.sign ≤ x.toNat)) := by
    unfold rintf integral ofInteger
    exact ite_eq_left f
  generalize nearestInt (val x) (2^149) = n at *
  have cast : ((2^149 : Nat) : Int) = 2^149 := by decide +kernel
  rw [cast] at b
  have fit : EFT.Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ x.toNat))).exact fit
  rw [← shape] at r
  exact Is.neg ⟨r.1, r.2, by omega⟩

/-- The magnitude of a word. -/
theorem mag_is {a : W} {v : Int} (h : Is a v) : Is (fabsf a) (Int.ofNat v.natAbs) := by
  unfold fabsf
  have b := (val_code (a &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (a &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← (val_code a).1, h.eq] at c
  refine ⟨?_, ?_, ?_⟩
  · have f := h.fin
    unfold finite at *
    rw [mag_eq]
    change a.toNat % 2^31 % 2^31 < F.inf
    rw [Nat.mod_mod]; exact f
  · change _ = ((v.natAbs : Nat) : Int); omega
  · change ((v.natAbs : Nat) : Int).natAbs ≤ _; rw [Int.natAbs_natCast]; exact h.small

/-! ### The recurrence and the series -/

/-- `poly`. -/
noncomputable def polyK (qh ql : Int) (qe : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  wordK 0x3f955555#32 fun c7 _ => wordK 0xbe819608#32 fun c6 _ => wordK 0x3d9b13b1#32 fun c5 _ => wordK 0xbd088889#32 fun c4 _ =>
  fmaK 298 qh c7 c6 fun t _ => fmaK 296 qh t c5 fun t _ => fmaK 295 qh t c4 fun t te => mulV qh qe t te fun t te =>
  pairK ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ fun ch cl ce => addW ch cl ce t te fun h l e => mulD h l e qh ql qe fun h l e =>
  pairK ⟨0xbd088889#32, 0x30888889#32⟩ fun ch cl ce => addD ch cl ce h l e fun h l e => mulD h l e qh ql qe fun h l e =>
  pairK ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ fun ch cl ce => addD ch cl ce h l e k

theorem polyK_sound (hq : IsD r h l) (H : polyK h l u k = true) : ∃ s t e, IsD (poly r) s t ∧ k s t e = true := by
  unfold polyK at H
  obtain ⟨_, c7, H⟩ := wordK_sound H
  obtain ⟨_, c6, H⟩ := wordK_sound H
  obtain ⟨_, c5, H⟩ := wordK_sound H
  obtain ⟨_, c4, H⟩ := wordK_sound H
  obtain ⟨_, _, t, H⟩ := fmaK_sound hq.hi c7 c6 H
  obtain ⟨_, _, t, H⟩ := fmaK_sound hq.hi t c5 H
  obtain ⟨_, _, t, H⟩ := fmaK_sound hq.hi t c4 H
  obtain ⟨_, _, t, H⟩ := mulV_sound hq.hi.fin hq.hi.eq t.fin t.eq H
  obtain ⟨_, _, _, c3, H⟩ := pairK_sound H
  obtain ⟨_, _, _, p, H⟩ := addW_sound c3 t H
  obtain ⟨_, _, _, p, H⟩ := mulD_sound p hq H
  obtain ⟨_, _, _, c2, H⟩ := pairK_sound H
  obtain ⟨_, _, _, p, H⟩ := addD_sound c2 p H
  obtain ⟨_, _, _, p, H⟩ := mulD_sound p hq H
  obtain ⟨_, _, _, c1, H⟩ := pairK_sound H
  exact addD_sound c1 p H

/-- `series`. -/
noncomputable def seriesK (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  divD (2^149) 0 149 h l e fun ih il ie => mulD ih il ie ih il ie fun qh ql qe => mulW qh ql qe (2^148) 148 fun hh hl he =>
  addD ih il ie hh hl he fun ah al ae => mulD qh ql qe ih il ie fun ch cl ce => polyK qh ql qe fun ph pl pe =>
  mulD ch cl ce ph pl pe fun bh bl be => addD ah al ae bh bl be k

theorem seriesK_sound (hr : IsD r h l) (H : seriesK h l e k = true) : ∃ s t e, IsD (series r) s t ∧ k s t e = true := by
  unfold seriesK at H
  obtain ⟨_, _, _, i, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0#32⟩) ⟨one_is, zero_is⟩ hr H
  obtain ⟨_, _, _, q, H⟩ := mulD_sound i i H
  obtain ⟨_, _, _, m, H⟩ := mulW_sound q words_is.2.2.2.2.1.fin words_is.2.2.2.2.1.eq H
  obtain ⟨_, _, _, a, H⟩ := addD_sound i m H
  obtain ⟨_, _, _, c, H⟩ := mulD_sound q i H
  obtain ⟨_, _, _, p, H⟩ := polyK_sound q H
  obtain ⟨_, _, _, b, H⟩ := mulD_sound c p H
  exact addD_sound a b H

/-- The recurrence, with up to `n` steps. -/
noncomputable def loopK : Nat → Int → Int → Nat → Int → Int → Nat → (Int → Int → Nat → Int → Int → Nat → Bool) → Bool
  | 0, _, _, _, _, _, _, _ => false
  | n+1, ah, al, ae, xh, xl, xe, k => cond (decide (xh < 10*2^149))
    (mulD xh xl xe xh xl xe fun qh ql qe => divD (2^149) 0 149 qh ql qe fun ih il ie => addD ah al ae ih il ie fun ah al ae =>
      addW xh xl xe (2^149) 149 fun xh xl xe => loopK n ah al ae xh xl xe k)
    (k ah al ae xh xl xe)

theorem loopK_sound {k : Int → Int → Nat → Int → Int → Nat → Bool} (n : Nat) : ∀ {m : Nat}, n ≤ m → ∀ {s : DF × DF} {ah al xh xl : Int} {ae xe : Nat},
    IsD s.1 ah al → IsD s.2 xh xl → loopK n ah al ae xh xl xe k = true → ∃ (t : DF × DF) (bh bl : Int) (be : Nat) (yh yl : Int) (ye : Nat),
      whileLoop more step m s = some t ∧ IsD t.1 bh bl ∧ IsD t.2 yh yl ∧ k bh bl be yh yl ye = true := by
  induction n with
  | zero => intro m _ s ah al xh xl ae xe _ _ H; cases H
  | succ n ih =>
    intro m le s ah al xh xl ae xe ha hx H
    obtain ⟨m, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
    have c : more s = decide (xh < 10*2^149) := by
      unfold more
      rw [flt_eq hx.hi.fin limits.2.2.2.1.1, limits.2.2.2.1.2, hx.hi.eq]
    rw [whileLoop, c]
    rw [loopK] at H
    revert H; cases decide (xh < 10*2^149) <;> intro H
    · rw [Bool.cond_false] at H ⊢
      exact ⟨s, _, _, _, _, _, _, rfl, ha, hx, H⟩
    · rw [Bool.cond_true] at H ⊢
      obtain ⟨_, _, _, q, H⟩ := mulD_sound hx hx H
      obtain ⟨_, _, _, i, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0#32⟩) ⟨one_is, zero_is⟩ q H
      obtain ⟨_, _, _, a, H⟩ := addD_sound ha i H
      obtain ⟨_, _, _, y, H⟩ := addW_sound hx one_is H
      exact ih (m := m) (by omega) (s := step s) a y H

/-- `asif_trigamma_ge1_df`. -/
noncomputable def ge1K (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  loopK 12 0 0 0 h l e fun ah al ae xh xl xe => seriesK xh xl xe fun sh sl se => addD ah al ae sh sl se k

theorem ge1K_sound (hr : IsD r h l) (H : ge1K h l e k = true) : ∃ s t e, IsD (asif_trigamma_ge1_df r) s t ∧ k s t e = true := by
  unfold ge1K at H
  obtain ⟨t, _, _, _, _, _, _, run, a, x, H⟩ := loopK_sound 12 (m := 64) (by decide) (s := (⟨0#32, 0#32⟩, r)) ⟨zero_is, zero_is⟩ hr H
  obtain ⟨_, _, _, s, H⟩ := seriesK_sound x H
  rw [ge1_eq, run]
  exact addD_sound a s H

open AsIf.Sincos in
/-- `asif_mc_sincos_reduced`, like `BesselJ.Run.sincosR`, but with the index as the code rounds it. The middle between two cells is allowed. -/
noncomputable def sincosE (h l : Int) (e : Nat) (k : Int → Int → Nat → Int → Int → Nat → Bool) : Bool :=
  and (decide ((h*2^11).natAbs ≤ 51*2^154)) (wordK 0x41a2f983#32 fun c ce => mulV h e c ce fun w _ =>
  and (Nat.ble w.natAbs (Nat.pow 2 173)) (forceInt (nearestInt w (2^149)) fun n =>
  pairK ⟨stepHi n, stepLo n⟩ fun jh jl je => addD h l e jh jl je fun dh dl de => mulD dh dl de dh dl de fun qh ql qe =>
  sinD dh dl de qh ql qe fun yh yl ye => cosD qh ql qe fun xh xl xe =>
  pairK ⟨sinHi n, sinLo n⟩ fun sh sl se => pairK ⟨cosHi n, cosLo n⟩ fun ch cl ce =>
  combD sh sl se ch cl ce yh yl ye xh xl xe fun Sh Sl Se => negK sh sl fun nh nl =>
  combD ch cl ce nh nl se yh yl ye xh xl xe fun Ch Cl Ce => k Sh Sl Se Ch Cl Ce))

open AsIf.Sincos in
theorem sincosE_sound (hr : IsD r h l) {k : Int → Int → Nat → Int → Int → Nat → Bool} (ok : sincosE h l e k = true) :
    ∃ sh sl se ch cl ce, IsD (asif_mc_sincos_reduced r).1 sh sl ∧ IsD (asif_mc_sincos_reduced r).2 ch cl ∧ k sh sl se ch cl ce = true := by
  unfold sincosE at ok
  rw [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨small, ok⟩ := ok
  obtain ⟨_, c, ok⟩ := wordK_sound ok
  obtain ⟨w, _, i, ok⟩ := mulV_sound hr.hi.fin hr.hi.eq c.fin c.eq ok
  rw [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at ok
  obtain ⟨top, ok⟩ := ok
  obtain ⟨m, ix⟩ := nearest_spec hr.hi.fin (in_iff.mpr (by rw [hr.hi.eq]; omega))
  have u : m = nearestInt w (2^149) := by
    have a := (rint_is i.fin (by rw [i.eq]; exact top)).eq
    have b := neg_val (rintf (fmul r.hi 0x41a2f983#32))
    have v := ix.value
    change val (rintf (fmul r.hi 0x41a2f983#32)) = _ at v
    change val (fneg _) = _ at b
    rw [i.eq] at a
    omega
  rw [← u] at ok
  clear u top i c small
  rw [core_eq]
  unfold core
  rw [step_eq ix, (entry_eq ix).1, (entry_eq ix).2]
  obtain ⟨_, _, _, hj, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, hd, ok⟩ := addD_sound hr hj ok
  obtain ⟨_, _, _, hq, ok⟩ := mulD_sound hd hd ok
  obtain ⟨_, _, _, hs, ok⟩ := sinD_sound hd hq ok
  obtain ⟨_, _, _, hc, ok⟩ := cosD_sound hq ok
  obtain ⟨_, _, _, h1, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, h2, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, hS, ok⟩ := combD_sound h1 h2 hs hc ok
  rw [negK_eq] at ok
  obtain ⟨_, _, _, hC, ok⟩ := combD_sound h2 h1.neg hs hc ok
  exact ⟨_, _, _, _, _, _, hS, hC, ok⟩
/-- `cscOf`, from the magnitude of the fraction. -/
noncomputable def cscK (v : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
  pairK ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ fun ph pl pe => cond (decide (v ≤ 2^147))
    (mulW ph pl pe v e fun h l e => sincosE h l e fun sh sl se _ _ _ => divD ph pl pe sh sl se fun h l e => mulD h l e h l e k)
    (addV (2^148) (-v) 148 fun v e => mulW ph pl pe v e fun h l e => sincosE h l e fun _ _ _ ch cl ce =>
      divD ph pl pe ch cl ce fun h l e => mulD h l e h l e k)

theorem cscK_sound {r : W} {v : Int} (hr : Is r v) (H : cscK (Int.ofNat v.natAbs) e k = true) : ∃ s t e, IsD (cscOf r) s t ∧ k s t e = true := by
  have m := mag_is hr
  unfold cscK at H
  obtain ⟨_, _, _, hp, H⟩ := pairK_sound H
  unfold cscOf sineOf
  dsimp only
  have q : finite 0x3e800000#32 ∧ val 0x3e800000#32 = 2^147 := by unfold finite; decide +kernel
  have cl : fle (fabsf r) 0x3e800000#32 = decide (Int.ofNat v.natAbs ≤ 2^147) := by
    rw [Bool.eq_iff_iff, fle_iff m.fin q.1, q.2, m.eq, decide_eq_true_eq]
  rw [cl]
  revert H; cases decide (Int.ofNat v.natAbs ≤ 2^147) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, b, H⟩ := addV_sound words_is.2.2.2.2.1 m.neg H
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp b.fin b.eq H
    obtain ⟨_, _, _, _, _, _, s, c, H⟩ := sincosE_sound a H
    obtain ⟨_, _, _, d, H⟩ := divD_sound hp c H
    exact mulD_sound d d H
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, a, H⟩ := mulW_sound hp m.fin m.eq H
    obtain ⟨_, _, _, _, _, _, s, c, H⟩ := sincosE_sound a H
    obtain ⟨_, _, _, d, H⟩ := divD_sound hp s H
    exact mulD_sound d d H

/-- The result for a negative input that is not in the table and not an integer. -/
noncomputable def leftK (x : W) (k : Int → Bool) : Bool :=
  wordK x fun v e => and (Nat.ble v.natAbs (Nat.pow 2 173)) (forceInt (-(nearestInt v (2^149)*2^149)) fun n => addV v n e fun r e' =>
  forceInt (Int.ofNat r.natAbs) fun m => cscK m e' fun th tl te => forceInt (-v) fun w => twoP (Nat.add e 2) (2^149) w fun h l u =>
  ge1K h l u fun ph pl pe => negK ph pl fun ph pl => addD th tl te ph pl pe fun h l _ => addV h l 200 fun p _ => k p)

theorem leftK_sound {k : Int → Bool} (H : leftK x k = true) : ∃ p, Is (fadd (left x).hi (left x).lo) p ∧ k p = true := by
  unfold leftK at H
  obtain ⟨e, i, H⟩ := wordK_sound H
  simp only [Bool.and_eq_true, Nat.ble_eq, forceInt_eq] at H
  obtain ⟨sm, H⟩ := H
  obtain ⟨r, _, hr, H⟩ := addV_sound i (rint_is i.fin sm) H
  have hr : Is (fsub x (rintf x)) r := hr
  obtain ⟨_, _, _, t, H⟩ := cscK_sound hr H
  obtain ⟨_, _, _, a, H⟩ := twoP_sound one_is i.neg H
  obtain ⟨_, _, _, g, H⟩ := ge1K_sound a H
  rw [negK_eq] at H
  obtain ⟨_, _, _, s, H⟩ := addD_sound t g.neg H
  obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
  exact ⟨_, p, H⟩

/-- The result for a positive input that is not in the table, up to `2^33`. -/
noncomputable def rightK (x : W) (k : Int → Bool) : Bool :=
  wordK x fun v e => cond (decide (v < 2^149))
    (mulD v 0 e v 0 e fun qh ql qe => divD (2^149) 0 149 qh ql qe fun ih il ie => addW v 0 e (2^149) 149 fun h l u =>
      ge1K h l u fun gh gl ge => addD gh gl ge ih il ie fun h l _ => addV h l 200 fun p _ => k p)
    (ge1K v 0 e fun h l _ => addV h l 200 fun p _ => k p)

theorem rightK_sound {k : Int → Bool} (H : rightK x k = true) :
    ∃ p, Is (fadd (asif_trigamma_pos_df ⟨x, 0#32⟩).hi (asif_trigamma_pos_df ⟨x, 0#32⟩).lo) p ∧ k p = true := by
  unfold rightK at H
  obtain ⟨e, i, H⟩ := wordK_sound H
  have d : IsD ⟨x, 0#32⟩ (val x) 0 := ⟨i, zero_is⟩
  have c : flt x 0x3f800000#32 = decide (val x < 2^149) := by rw [flt_eq i.fin one_is.fin, one_is.eq]
  rw [show asif_trigamma_pos_df ⟨x, 0#32⟩ = cond (flt x 0x3f800000#32)
    (asif_df_add (asif_trigamma_ge1_df (asif_df_add_f ⟨x, 0#32⟩ 0x3f800000#32))
      (asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_mul ⟨x, 0#32⟩ ⟨x, 0#32⟩))) (asif_trigamma_ge1_df ⟨x, 0#32⟩) from rfl, c]
  revert H; cases decide (val x < 2^149) <;> intro H
  · rw [Bool.cond_false] at H ⊢
    obtain ⟨_, _, _, g, H⟩ := ge1K_sound d H
    obtain ⟨_, _, p, H⟩ := addV_sound g.hi g.lo H
    exact ⟨_, p, H⟩
  · rw [Bool.cond_true] at H ⊢
    obtain ⟨_, _, _, q, H⟩ := mulD_sound d d H
    obtain ⟨_, _, _, i, H⟩ := divD_sound (a := ⟨0x3f800000#32, 0#32⟩) ⟨one_is, zero_is⟩ q H
    obtain ⟨_, _, _, y, H⟩ := addW_sound d one_is H
    obtain ⟨_, _, _, g, H⟩ := ge1K_sound y H
    obtain ⟨_, _, _, s, H⟩ := addD_sound g i H
    obtain ⟨_, _, p, H⟩ := addV_sound s.hi s.lo H
    exact ⟨_, p, H⟩

end AsIf.Trigamma
