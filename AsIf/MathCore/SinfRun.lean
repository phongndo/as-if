import AsIf.MathCore.BesselJBranch
import AsIf.MathCore.TrigReduceShape
import AsIf.MathCore.Reduce

/-!
`asif_mc_trig_reduce` on one input, with the evaluator of `BesselJRun.lean`: `trigR x k` holds only if `k` accepts the quadrant and the pair
that the C code computes.
-/

namespace AsIf.Sinf.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.BesselJ.Run AsIf.Trig.Reduce

set_option exponentiation.threshold 600
set_option maxRecDepth 20000
set_option Elab.async false

/-! ### Above `2^15`: Payne-Hanek -/

noncomputable def farR (X : Nat) (k : Nat → Int → Int → Nat → Bool) : Bool :=
  forceNat (Nat.mul (Nat.add 8388608 (Nat.mod X 8388608)) (Nat.div (bits (Nat.div X 8388608)) (2^32))) fun Y =>
  forceNat (Nat.div (Nat.mod Y (2^128)) (2^126)) fun q => forceNat (Nat.div (Nat.mod Y (2^126)) (2^62)) fun F =>
  cond (Nat.blt F (2^63)) (turnR F 0 false (k q)) (forceNat (Nat.sub (2^64) F) fun F => forceNat (Nat.mod (Nat.add q 1) 4) fun q => turnR F 0 true (k q))

theorem far_sound {x : W} {k : Nat → Int → Int → Nat → Bool} (lo : 0x47000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (ok : farR x.toNat k = true) :
    ∃ q h l e, q < 4 ∧ (asif_mc_payne_hanek x).1 = BitVec.ofNat 32 q ∧ IsD (asif_mc_payne_hanek x).2 h l ∧ k q h l e = true := by
  unfold farR at ok
  rw [forceNat_eq, forceNat_eq, forceNat_eq] at ok
  have m : Nat.mul (Nat.add 8388608 (Nat.mod x.toNat 8388608)) (Nat.div (bits (Nat.div x.toNat 8388608)) (2^32)) =
      (2^23 + x.toNat%2^23)*(bits (x.toNat/2^23)/2^32) := by rw [show (2^23 : Nat) = 8388608 from rfl]; rfl
  rw [m] at ok
  obtain ⟨Y, q, F, hY, hq, hF, s⟩ := reduce_words lo hi
  rw [← hY] at ok
  change cond (Nat.blt (Y%2^126/2^62) (2^63)) (turnR (Y%2^126/2^62) 0 false (k (Y%2^128/2^126)))
    (forceNat (Nat.sub (2^64) (Y%2^126/2^62)) fun F => forceNat (Nat.mod (Nat.add (Y%2^128/2^126) 1) 4) fun q => turnR F 0 true (k q)) = true at ok
  rw [← hq, ← hF] at ok
  have q4 : q < 4 := by rw [hq]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  rcases s with ⟨lt, e⟩ | ⟨ge, e⟩
  · rw [Nat.blt_eq.mpr lt, Bool.cond_true] at ok
    obtain ⟨h, l, e', i, ok⟩ := turnR_sound (Nat.lt_trans lt (by decide)) ok
    rw [scaled_zero] at i
    rw [e]
    exact ⟨q, h, l, e', q4, rfl, i, ok⟩
  · rw [show Nat.blt F (2^63) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact Nat.not_lt.mpr ge, Bool.cond_false, forceNat_eq, forceNat_eq] at ok
    obtain ⟨h, l, e', i, ok⟩ := turnR_sound (Nat.sub_lt (by decide) (Nat.lt_of_lt_of_le (by decide) ge)) ok
    rw [scaled_zero] at i
    rw [e]
    exact ⟨(q+1)%4, h, l, e', Nat.mod_lt _ (by decide), rfl, i, ok⟩

/-! ### Below `2^15`: three words of `π/2` -/

noncomputable def midR (x : W) (k : Nat → Int → Int → Nat → Bool) : Bool :=
  wordK x fun X xe => mulV X xe (10680707*2^125) 149 fun a _ => forceNat (Nat.div (Nat.add (Nat.mul 2 a.natAbs) (2^149)) (2^150)) fun n =>
  and (and (decide (0 ≤ a)) (Nat.ble n 20862))
  (forceNat (Nat.mul n (2^150)) fun T => and (and (Nat.blt T (Nat.add (Nat.mul 2 a.natAbs) (2^149))) (Nat.blt (Nat.mul 2 a.natAbs) (Nat.add T (2^149))))
  (forceInt (-(Int.ofNat (Nat.mul n (2^149)))) fun K =>
  prodP 315 K (13176795*2^126) fun ph pl _ e => forceNat (Nat.sub e 149) fun pe => addW ph pl pe X xe fun h l re =>
  prodP 290 K (-6151831*2^102) fun qh ql _ e => forceNat (Nat.sub e 149) fun qe => addD h l re qh ql qe fun h l re =>
  mulV K 165 (-16198893*2^76) 100 fun p pe => addW h l re p pe fun h l re => k (Nat.mod n 4) h l re))

theorem word_vals : (finite 0x3fc90fdb#32 ∧ val 0x3fc90fdb#32 = 13176795*2^126) ∧ (finite 0xb33bbd2e#32 ∧ val 0xb33bbd2e#32 = -6151831*2^102) ∧
    (finite 0xa6f72ced#32 ∧ val 0xa6f72ced#32 = -16198893*2^76) ∧ (finite 0x3f22f983#32 ∧ val 0x3f22f983#32 = 10680707*2^125) := by
  decide +kernel

theorem abs_word {x : W} (hi : x.toNat < 2^31) : x &&& 0x7fffffff#32 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt hi)

theorem mid_shape {x : W} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x47000000) : asif_mc_trig_reduce x =
    (toInt (rintf (fmul x 0x3f22f983#32)) &&& 3#32,
      asif_df_add_f (asif_df_add (asif_df_add_f (asif_df_2prod (fneg (rintf (fmul x 0x3f22f983#32))) 0x3fc90fdb#32) x)
        (asif_df_2prod (fneg (rintf (fmul x 0x3f22f983#32))) 0xb33bbd2e#32)) (fmul (fneg (rintf (fmul x 0x3f22f983#32))) 0xa6f72ced#32)) := by
  have m := abs_word (x := x) (by omega)
  have c1 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = false := by rw [m]; exact decide_eq_false (Nat.not_lt.mpr lo)
  have c2 : BitVec.ule 0x47000000#32 (x &&& 0x7fffffff#32) = false := by rw [m]; exact decide_eq_false (Nat.not_le.mpr hi)
  unfold asif_mc_trig_reduce
  dsimp only
  rw [c1, c2]
  rfl

theorem quad_word : ∀ n < 20863, (BitVec.ofNat 32 n &&& 3#32) = BitVec.ofNat 32 (n%4) := by
  intro n hn
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (3#32).toNat = 2^2-1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem mid_sound {x : W} {k : Nat → Int → Int → Nat → Bool} (lo : 0x3f490fdb ≤ x.toNat) (hi : x.toNat < 0x47000000) (ok : midR x k = true) :
    ∃ q h l e, q < 4 ∧ (asif_mc_trig_reduce x).1 = BitVec.ofNat 32 q ∧ IsD (asif_mc_trig_reduce x).2 h l ∧ k q h l e = true := by
  rw [mid_shape lo hi]
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨fi, vi⟩⟩ := word_vals
  unfold midR at ok
  obtain ⟨_, hx, ok⟩ := wordK_sound ok
  obtain ⟨a, _, ha, ok⟩ := mulV_sound hx.fin hx.eq fi vi ok
  generalize fmul x 0x3f22f983#32 = w at *
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq,
    Nat.blt_eq, forceInt_eq] at ok
  obtain ⟨⟨a0, n1⟩, ⟨b1, b2⟩, ok⟩ := ok
  generalize Nat.div (Nat.add (Nat.mul 2 a.natAbs) (2^149)) (2^150) = n at *
  have b1 : n*2^150 < 2*a.natAbs + 2^149 := b1
  have b2 : 2*a.natAbs < n*2^150 + 2^149 := b2
  obtain ⟨m, fk, vk, ik, l, u⟩ := rint_spec ha.fin (by rw [ha.eq]; omega)
  rw [ha.eq] at l u
  have mn : m = n := by omega
  subst mn
  generalize rintf w = y at *
  rw [ik, BitVec.ofInt_natCast]
  have K0 : -(Int.ofNat (Nat.mul n (2^149))) = -((n:Int)*2^149) := by
    rw [show Int.ofNat (Nat.mul n (2^149)) = ((n*2^149 : Nat) : Int) from rfl, Int.natCast_mul]
    rfl
  rw [K0] at ok
  have fy : finite (fneg y) := finite_neg fk
  have vy : val (fneg y) = -((n:Int)*2^149) := by rw [← vk]; exact neg_val y
  obtain ⟨_, _, _, h1, ok⟩ := prodP_sound fy vy f1 v1 ok
  rw [forceNat_eq] at ok
  obtain ⟨_, _, _, h2, ok⟩ := addW_sound h1 hx ok
  obtain ⟨_, _, _, h3, ok⟩ := prodP_sound fy vy f2 v2 ok
  rw [forceNat_eq] at ok
  obtain ⟨_, _, _, h4, ok⟩ := addD_sound h2 h3 ok
  obtain ⟨_, _, h5, ok⟩ := mulV_sound fy vy f3 v3 ok
  obtain ⟨h, l, e, h6, ok⟩ := addW_sound h4 h5 ok
  exact ⟨n%4, h, l, e, Nat.mod_lt _ (by decide), quad_word n (by omega), h6, ok⟩

/-! ### The whole function -/

theorem zero_word : Is 0#32 0 := ⟨by unfold finite; decide, by decide +kernel, by decide⟩

/-- `asif_mc_trig_reduce` for `2^-12 ≤ x < ∞`. -/
noncomputable def trigR (x : W) (k : Nat → Int → Int → Nat → Bool) : Bool :=
  forceNat x.toNat fun X => and (and (Nat.ble 0x39800000 X) (Nat.blt X 0x7f800000))
  (cond (Nat.blt X 0x3f490fdb) (wordK x fun h e => k 0 h 0 e) (cond (Nat.blt X 0x47000000) (midR x k) (farR X k)))

theorem trigR_sound {x : W} {k : Nat → Int → Int → Nat → Bool} (ok : trigR x k = true) : ∃ q h l e, q < 4 ∧
    (asif_mc_trig_reduce x).1 = BitVec.ofNat 32 q ∧ IsD (asif_mc_trig_reduce x).2 h l ∧ k q h l e = true := by
  unfold trigR at ok
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨lo, hi⟩, ok⟩ := ok
  have m := abs_word (x := x) (by omega)
  by_cases c1 : x.toNat < 0x3f490fdb
  · rw [Nat.blt_eq.mpr c1, Bool.cond_true] at ok
    obtain ⟨e, hx, ok⟩ := wordK_sound ok
    have s : asif_mc_trig_reduce x = (0#32, ⟨x, 0#32⟩) := by
      have c : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = true := by rw [m]; exact decide_eq_true c1
      unfold asif_mc_trig_reduce
      dsimp only
      rw [c]
      rfl
    rw [s]
    exact ⟨0, _, 0, e, by decide, rfl, ⟨hx, zero_word⟩, ok⟩
  · rw [show Nat.blt x.toNat 0x3f490fdb = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c1, Bool.cond_false] at ok
    by_cases c2 : x.toNat < 0x47000000
    · rw [Nat.blt_eq.mpr c2, Bool.cond_true] at ok
      exact mid_sound (Nat.not_lt.mp c1) c2 ok
    · rw [show Nat.blt x.toNat 0x47000000 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c2, Bool.cond_false] at ok
      have s : asif_mc_trig_reduce x = asif_mc_payne_hanek x := by
        have c1 : BitVec.ult (x &&& 0x7fffffff#32) 0x3f490fdb#32 = false := by rw [m]; exact decide_eq_false c1
        have c2 : BitVec.ule 0x47000000#32 (x &&& 0x7fffffff#32) = true := by rw [m]; exact decide_eq_true (Nat.not_lt.mp c2)
        unfold asif_mc_trig_reduce
        dsimp only
        rw [c1, c2]
        rfl
      rw [s]
      exact far_sound (Nat.not_lt.mp c2) hi ok

end AsIf.Sinf.Run
