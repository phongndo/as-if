import AsIf.MathCore.GumbelMain
import AsIf.MathCore.CauchyLast
import AsIf.MathCore.LambertWStep

/-!
The arithmetic of `gumbel_cdff` for the kernel, with the operations on numbers of `LambertWRun`: a finite word with the
value `v` in units of `2^-149` is the number `v + Lam.B`.
-/

namespace AsIf.Gumbel
open MathCore Real32 EFT EFT.Lane Grid Hyp Program
open Lam (Is Two negK mulK addK expK negK_sound mulK_sound addK_sound expK_sound)

set_option exponentiation.threshold 600

/-- `2^131`, the offset of the exponents of `Lam.expK`. -/
def Q : Nat := 2722258935367507707706996859454145691648

/-- `asif_mc_scale_df_pow2` for a positive normalized pair. `f` receives the code of the result. -/
noncomputable def scaleK (h l q : Nat) (f : Nat → Bool) : Bool :=
  addK h l fun s => Nat.beq s h && (Nat.ble (Lam.B + 2^72) h && (Nat.ble h (Lam.B + 2^270) && (Nat.ble Lam.B2 (h+l) &&
    (Nat.ble (Q-149) q && (Nat.ble q (Q+149) && forceNat (roundOnce ((h+l-Lam.B2)*2^(q-(Q-149)))) f)))))

/-- `next` at a word with the number `x`. -/
noncomputable def nextK (x : Nat) (f : Nat → Bool) : Bool :=
  negK x fun x => expK x Lam.B fun h l q => Nat.ble (Q-40) q && (Nat.ble q (Q+10) &&
  forceNat (Lam.B + 2^(q-(Q-149))) fun s => negK h fun h => negK l fun l => mulK h s fun a => mulK l s fun b =>
  expK a b fun h l q => scaleK h l q f)

theorem Q_eq : Q = 2^131 := by decide +kernel

theorem scaleK_sound {h l q : Nat} {v : DF} {k : W} {f : Nat → Bool} (hv : Two h l v) (hq : (q:Int) = k.toInt + (Q:Nat))
    (ok : scaleK h l q f = true) : f (asif_mc_scale_df_pow2 v k).toNat = true := by
  obtain ⟨s, h1, ok⟩ := addK_sound hv.hi hv.lo ok
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, forceNat_eq] at ok
  obtain ⟨e, lo, hi, pos, k1, k2, ok⟩ := ok
  have k3 : -149 ≤ k.toInt ∧ k.toInt ≤ 149 := by
    have : 149 ≤ Q := by decide +kernel
    clear ok pos lo hi e h1
    omega
  have e1 := hv.hi.eq
  have e2 := hv.lo.eq
  have e3 := h1.eq
  have Q149 : 149 ≤ Q := by decide +kernel
  have P : 0 < 2^72 := by decide
  rw [Lam.B2_eq] at pos ok
  generalize Q = Q at *
  have n : fadd v.hi v.lo = v.hi := word_eq h1.fin hv.hi.fin (by omega) (by omega)
  obtain ⟨c1, -, c3⟩ := val_code v.hi
  have small : v.hi.toNat < 2^31 := by
    apply Nat.lt_of_not_le; intro c
    have := c3 c; omega
  rw [Nat.mod_eq_of_lt small] at c1
  have b1 : 50*2^23 ≤ v.hi.toNat := value_le.mp (by
    rw [← c1, show value F.n (50*2^23) = 2^72 by decide +kernel]; omega)
  have b2 : v.hi.toNat ≤ 248*2^23 := value_le.mp (by
    rw [← c1, show value F.n (248*2^23) = 2^270 by decide +kernel]; omega)
  have s := scale_spec (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) hv.hi.fin hv.lo.fin n
    (by omega) (by omega) (by omega) (Int.le_trans (by decide) k3.1) (Int.le_trans k3.2 (by decide))
  rw [round_scaled _ (r := q-(Q-149)) (by omega), roundTo_eq, ← roundOnce_eq, Nat.div_eq_of_lt small,
    Nat.zero_mul, Nat.zero_add, show (val v.hi + val v.lo).natAbs = h + l - (Lam.B + Lam.B) by omega] at s
  rwa [← s] at ok

theorem zero_is : Is Lam.B 0#32 := Lam.is_word (by decide +kernel)

theorem nextK_sound {X : Nat} {x : W} {f : Nat → Bool} (hx : Is X x) (h : nextK X f = true) : f (next x).toNat = true := by
  obtain ⟨_, n, h⟩ := negK_sound hx h
  obtain ⟨_, _, q, v, hq, h⟩ := expK_sound (u := ⟨fneg x, 0#32⟩) ⟨n, zero_is⟩ h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, forceNat_eq] at h
  obtain ⟨k1, k2, h⟩ := h
  have hq : (q:Int) = (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2.toInt + (Q:Nat) := hq
  have Q149 : 149 ≤ Q := by decide +kernel
  have w := scale_word (k := (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2) (by omega) (by omega)
  have e : (149 + (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2.toInt).toNat = q-(Q-149) := by omega
  rw [e] at w
  have w : Is (Lam.B + 2^(q-(Q-149))) (scaleWord (asif_exp_df_scaled ⟨fneg x, 0#32⟩).2) := by
    refine ⟨w.1, by rw [w.2, Int.natCast_add, Int.natCast_pow]; exact Int.add_comm _ _, ?_⟩
    rw [w.2, Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨_, a, h⟩ := negK_sound v.hi h
  obtain ⟨_, b, h⟩ := negK_sound v.lo h
  obtain ⟨_, a, h⟩ := mulK_sound a w h
  obtain ⟨_, b, h⟩ := mulK_sound b w h
  obtain ⟨_, _, q, v, hq, h⟩ := expK_sound (u := inner (fneg x)) ⟨a, b⟩ h
  exact scaleK_sound v hq h

end AsIf.Gumbel
