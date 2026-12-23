import AsIf.MathCore.BesselJAngle

/-!
The reduction of the argument on one input, for the branch `x ≥ 8`.
-/

namespace AsIf.BesselJ.Run
open AsIf.Sweep AsIf.MathCore AsIf.Grid AsIf.Fused AsIf.EFT AsIf.EFT.Lane AsIf.Alg AsIf.Erf AsIf.BesselI AsIf.BesselJ

set_option exponentiation.threshold 600
set_option maxRecDepth 10000
set_option Elab.async false

theorem shift_unique {G s t : Nat} (a : 2^63 ≤ G*2^s/2^62) (b : G*2^s/2^62 < 2^64) (c : 2^63 ≤ G*2^t/2^62) (d : G*2^t/2^62 < 2^64) : s = t := by
  have key {s t : Nat} (b : 2^63 ≤ G*2^s/2^62) (c : G*2^t/2^62 < 2^64) : ¬ s < t := by
    intro lt
    obtain ⟨i, rfl⟩ : ∃ i, t = s+1+i := ⟨t-s-1, by omega⟩
    have h1 : 2^63*2^62 ≤ G*2^s := (Nat.le_div_iff_mul_le (by decide)).mp b
    have h2 : G*2^(s+1+i) < 2^64*2^62 := (Nat.div_lt_iff_lt_mul (by decide)).mp c
    have h3 : G*2^s*2 ≤ G*2^(s+1+i) := by
      rw [Nat.pow_add, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i)
    omega
  exact Nat.le_antisymm (Nat.not_lt.mp (key c b)) (Nat.not_lt.mp (key a d))

theorem side_words {F G : Nat} {neg : Bool} (big : 2^91 ≤ G) (sg : (F:Int) - 2^125 = cond neg (-(G:Int)) G) :
    cond (Nat.blt F (2^125)) (Nat.sub (2^125) F) (Nat.sub F (2^125)) = G ∧ Nat.blt F (2^125) = neg := by
  cases neg with
  | true =>
    rw [Bool.cond_true] at sg
    have lt : F < 2^125 := by omega
    rw [Nat.blt_eq.mpr lt, Bool.cond_true]
    refine ⟨?_, rfl⟩
    rw [Nat.sub_eq]; omega
  | false =>
    rw [Bool.cond_false] at sg
    have ge : ¬ F < 2^125 := by omega
    rw [show Nat.blt F (2^125) = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact ge, Bool.cond_false]
    refine ⟨?_, rfl⟩
    rw [Nat.sub_eq]; omega

/-- The leading bits and the rest of `redR`, on the fraction. -/
noncomputable def restR (Y F : Nat) (k : Nat → Int → Int → Nat → Bool) : Bool :=
  forceNat (cond (Nat.blt F (2^125)) (Nat.sub (2^125) F) (Nat.sub F (2^125))) fun G =>
  forceNat (Nat.sub 125 (length G)) fun s => forceNat (Nat.div (Nat.mul G (Nat.pow 2 s)) (2^62)) fun t =>
  and (and (Nat.ble (2^63) t) (Nat.blt t (2^64)))
    (forceNat (Nat.div (Nat.mod Y (2^160)) (2^158)) fun q => turnR t s (Nat.blt F (2^125)) fun h l e => k q h l e)

theorem restR_sound {Y F G s : Nat} {neg : Bool} {k : Nat → Int → Int → Nat → Bool} (ok : restR Y F k = true) (big : 2^91 ≤ G)
    (sg : (F:Int) - 2^125 = cond neg (-(G:Int)) G) (g1 : 2^63 ≤ G*2^s/2^62) (g2 : G*2^s/2^62 < 2^64) :
    ∃ h l e, IsD (turn (signed (scaled (parts (BitVec.ofNat 64 (G*2^s/2^62))) (BitVec.ofNat 32 s)) (cond neg 1#32 0#32))) h l ∧
      k (Y%2^160/2^158) h l e = true := by
  obtain ⟨e1, e2⟩ := side_words big sg
  unfold restR at ok
  rw [e1, e2, forceNat_eq] at ok
  generalize Nat.sub 125 (length G) = r at ok
  rw [forceNat_eq, forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, forceNat_eq] at ok
  obtain ⟨⟨t0, t1⟩, ok⟩ := ok
  have se : r = s := shift_unique t0 t1 g1 g2
  subst se
  exact turnR_sound g2 ok

/-- `asif_bessel_payne_hanek`. -/
noncomputable def redR (x : W) (k : Nat → Int → Int → Nat → Bool) : Bool :=
  forceNat x.toNat fun X => and (and (Nat.ble 0x41000000 X) (Nat.blt X 0x7f800000))
  (forceNat (Nat.mul (Nat.add 8388608 (Nat.mod X 8388608)) (bits (Nat.div X 8388608))) fun Y =>
  forceNat (Nat.div (Nat.mod Y (2^158)) (2^32)) fun F => restR Y F k)

theorem mant_form (X : Nat) : Nat.mul (Nat.add 8388608 (Nat.mod X 8388608)) (bits (Nat.div X 8388608)) = (2^23 + X%2^23)*bits (X/2^23) := by
  rw [show (2^23 : Nat) = 8388608 from rfl]
  rfl

theorem redR_sound {x : W} {k : Nat → Int → Int → Nat → Bool} (ok : redR x k = true) : ∃ q h l e, q < 4 ∧
    (asif_bessel_payne_hanek x).1 = BitVec.ofNat 32 q ∧ IsD (asif_bessel_payne_hanek x).2 h l ∧ k q h l e = true := by
  unfold redR at ok
  rw [forceNat_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, mant_form] at ok
  obtain ⟨⟨lo, hi⟩, ok⟩ := ok
  obtain ⟨F, G, s, neg, shape, hF, -, g1, g2, big, sg⟩ := reduce_words lo hi
  generalize (2^23 + x.toNat%2^23)*bits (x.toNat/2^23) = Y at ok shape hF
  rw [forceNat_eq, forceNat_eq] at ok
  subst hF
  obtain ⟨h, l, e, hr, ok⟩ := restR_sound ok big sg g1 g2
  rw [shape]
  exact ⟨_, h, l, e, (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), rfl, hr, ok⟩

end AsIf.BesselJ.Run
