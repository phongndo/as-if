import AsIf.MathCore.BesselJStep

/-!
The angle of the reduced argument on one input, for the branch `x ≥ 8`.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

variable {r : DF} {x y : Int}

/-! ### The reduction -/

/-- The angle from the leading bits `t`, the shift `s` and the sign. -/
noncomputable def turnR (t s : Nat) (neg : Bool) (k : Int → Int → Nat → Bool) : Bool :=
  forceInt ((Nat.div t (2^48) : Nat)*2^133) fun a0 => forceInt ((Nat.mod (Nat.div t (2^32)) (2^16) : Nat)*2^117) fun a1 =>
  forceInt ((Nat.mod (Nat.div t (2^16)) (2^16) : Nat)*2^101) fun a2 => forceInt ((Nat.mod t (2^16) : Nat)*2^85) fun a3 =>
  fastP 150 a0 a1 fun bh bl be => fastP 118 a2 a3 fun ch cl ce => addD bh bl be ch cl ce fun fh fl fe =>
  and (Nat.ble s 55) (forceNat (Nat.sub 149 s) fun u => forceInt (Int.ofNat (Nat.pow 2 u)) fun c =>
  cond (Nat.beq s 0) (turnS neg fh fl fe k) (mulV fh fe c u fun fh fe => mulV fl fe c u fun fl _ => turnS neg fh fl fe k))
where
  turnS (neg : Bool) (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
    cond neg (negK h l fun h l => turnT h l e k) (turnT h l e k)
  turnT (h l : Int) (e : Nat) (k : Int → Int → Nat → Bool) : Bool :=
    pairK (DF.mk 0x3fc90fdb#32 0xb33bbd2e#32) fun ph pl pe => mulD h l e ph pl pe fun mh ml me =>
    wordK 0xa6f72ced#32 fun c ce => mulV h e c ce fun p pe => addW mh ml me p pe k

theorem turnT_sound {f : DF} {h l : Int} {e : Nat} (hf : IsD f h l) {k : Int → Int → Nat → Bool} (ok : turnR.turnT h l e k = true) :
    ∃ s t e, IsD (turn f) s t ∧ k s t e = true := by
  unfold turnR.turnT at ok
  obtain ⟨_, _, _, h1, ok⟩ := pairK_sound ok
  obtain ⟨_, _, _, h2, ok⟩ := mulD_sound hf h1 ok
  obtain ⟨_, h3, ok⟩ := wordK_sound ok
  obtain ⟨_, _, h4, ok⟩ := mulV_sound hf.hi.fin hf.hi.eq h3.fin h3.eq ok
  exact addW_sound h2 h4 ok

theorem signed_no (f : DF) : signed f 0#32 = f := by
  unfold signed
  rw [show ((0#32 : W) != 0) = false by decide +kernel, Bool.cond_false]

theorem signed_yes (f : DF) : signed f 1#32 = ⟨fneg f.hi, fneg f.lo⟩ := by
  unfold signed
  rw [show ((1#32 : W) != 0) = true by decide +kernel, Bool.cond_true]

theorem turnS_sound {f : DF} {h l : Int} {e : Nat} (hf : IsD f h l) {neg : Bool} {k : Int → Int → Nat → Bool}
    (ok : turnR.turnS neg h l e k = true) : ∃ s t e, IsD (turn (signed f (cond neg 1#32 0#32))) s t ∧ k s t e = true := by
  unfold turnR.turnS at ok
  cases neg with
  | false =>
    rw [Bool.cond_false] at ok
    rw [Bool.cond_false, signed_no]
    exact turnT_sound hf ok
  | true =>
    rw [Bool.cond_true, negK_eq] at ok
    rw [Bool.cond_true, signed_yes]
    exact turnT_sound hf.neg ok

theorem part_word {a : W} {n g : Nat} (fa : finite a) (ea : val a = (n : Int)*2^g) (hn : n < 2^16) (hg : g ≤ 200) : Is a ((n : Int)*2^g) := by
  refine ⟨fa, ea, ?_⟩
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, show (2:Int).natAbs = 2 from rfl]
  refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hn) (Nat.pow_le_pow_right (by decide) hg)) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)

theorem slt_shift : ∀ s < 64, BitVec.slt 0#32 (BitVec.ofNat 32 s) = decide (0 < s) := by decide +kernel

theorem scaled_shift {f : DF} {s : Nat} (hs : s < 64) (s0 : 0 < s) :
    scaled f (BitVec.ofNat 32 s) = ⟨fmul f.hi ((127#32 - BitVec.ofNat 32 s) <<< 23), fmul f.lo ((127#32 - BitVec.ofNat 32 s) <<< 23)⟩ := by
  unfold scaled
  rw [slt_shift s hs, decide_eq_true s0, Bool.cond_true]

theorem scaled_zero (f : DF) : scaled f (BitVec.ofNat 32 0) = f := by
  unfold scaled
  rw [show BitVec.slt 0#32 (BitVec.ofNat 32 0) = false by decide +kernel, Bool.cond_false]

theorem turnR_sound {t s : Nat} (ht : t < 2^64) {neg : Bool} {k : Int → Int → Nat → Bool} (ok : turnR t s neg k = true) :
    ∃ h l e, IsD (turn (signed (scaled (parts (BitVec.ofNat 64 t)) (BitVec.ofNat 32 s)) (cond neg 1#32 0#32))) h l ∧ k h l e = true := by
  unfold turnR at ok
  rw [forceInt_eq, forceInt_eq, forceInt_eq, forceInt_eq] at ok
  obtain ⟨a0, a1, a2, a3, pe, ⟨f0, e0⟩, ⟨f1, e1⟩, ⟨f2, e2⟩, ⟨f3, e3⟩⟩ := parts_words (BitVec.ofNat 64 t)
  have tn : (BitVec.ofNat 64 t).toNat = t := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt ht
  rw [tn] at e0 e1 e2 e3
  have i0 := part_word (g := 133) f0 e0 ((Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_of_lt_of_eq ht (by decide +kernel : 2^64 = 2^16*2^48))) (by decide)
  have i1 := part_word (g := 117) f1 e1 (Nat.mod_lt _ (by decide)) (by decide)
  have i2 := part_word (g := 101) f2 e2 (Nat.mod_lt _ (by decide)) (by decide)
  have i3 := part_word (g := 85) f3 e3 (Nat.mod_lt _ (by decide)) (by decide)
  obtain ⟨_, _, _, h1, ok⟩ := fastP_sound i0 i1 ok
  obtain ⟨_, _, _, h2, ok⟩ := fastP_sound i2 i3 ok
  obtain ⟨_, _, _, h3, ok⟩ := addD_sound h1 h2 ok
  rw [Bool.and_eq_true, Nat.ble_eq, forceNat_eq, forceInt_eq] at ok
  obtain ⟨s55, ok⟩ := ok
  rw [pe]
  by_cases s0 : s = 0
  · rw [show Nat.beq s 0 = true from Nat.beq_eq.mpr s0, Bool.cond_true] at ok
    rw [s0, scaled_zero]
    exact turnS_sound h3 ok
  · rw [show Nat.beq s 0 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact s0, Bool.cond_false] at ok
    obtain ⟨fc, hc⟩ := shift_word s s55
    obtain ⟨_, _, m1, ok⟩ := mulV_sound h3.hi.fin h3.hi.eq fc hc ok
    obtain ⟨_, _, m2, ok⟩ := mulV_sound h3.lo.fin h3.lo.eq fc hc ok
    rw [scaled_shift (Nat.lt_of_le_of_lt s55 (by decide)) (Nat.pos_of_ne_zero s0)]
    exact turnS_sound ⟨m1, m2⟩ ok

end AsIf.BesselJ.Run
