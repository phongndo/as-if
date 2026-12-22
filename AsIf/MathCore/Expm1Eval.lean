import AsIf.MathCore.AlgTools
import AsIf.MathCore.ExpMain
import AsIf.MathCore.Expm1Grid

/-!
The last steps of `expm1f`, `sinhf` and `coshf`, computed quickly in the kernel. `f` receives the
result.
-/

namespace AsIf.Hyp
open MathCore EFT EFT.Lane Grid Alg
open AsIf.Exp (argFast argFast_eq powerFast powerFast_sound power scaleOf product core_eq)

/-- The last step of `asif_mc_rto_add3`: `t` is made odd unless the error `e` is zero. -/
def oddSum (hi t e : W) : W := fadd hi (cond (!(feq e 0#32))
  (cond (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32))
    (cond ((flt 0#32 t) == (flt 0#32 e)) (t + 1#32) (t - 1#32)) t) t)

theorem oddSum_eq (a b c : W) : asif_mc_rto_add3 a b c =
    oddSum a (asif_df_2sum b c).hi (asif_df_2sum b c).lo := by
  unfold asif_mc_rto_add3 oddSum
  dsimp only
  generalize asif_df_2sum b c = t
  cases (!(feq t.lo 0#32)) <;>
    cases (((t.hi &&& 1#32) == 0#32) && ((t.hi &&& 0x7fffffff#32) != 0#32)) <;>
    cases ((flt 0#32 t.hi) == (flt 0#32 t.lo)) <;> rfl

noncomputable def oddF (hi t e : W) (f : W → Bool) : Bool :=
  forceWord (cond (!(feq e 0#32)) (cond (((t &&& 1#32) == 0#32) && ((t &&& 0x7fffffff#32) != 0#32))
    (cond ((flt 0#32 t) == (flt 0#32 e)) (t + 1#32) (t - 1#32)) t) t) fun w => addF hi w f

/-- `asif_mc_rto_add3`. -/
noncomputable def rtoF (a b c : W) (f : W → Bool) : Bool := twoSumF b c fun t => oddF a t.hi t.lo f

theorem rtoF_eq (a b c : W) (f : W → Bool) : rtoF a b c f = f (asif_mc_rto_add3 a b c) := by
  unfold rtoF oddF
  rw [twoSumF_eq, forceWord_eq, addF_eq, oddSum_eq]
  rfl

theorem round_scaled (S : Nat) {p q r : Nat} (h : r + q = 149 + p) :
    round F (2^q) (S*2^p) = round F (2^149) (S*2^r) := by
  have P (n : Nat) : 0 < 2^n := Nat.pow_pos (by decide)
  have e : 2^149*(S*2^p) = 2^q*(S*2^r) := by
    rw [Nat.mul_left_comm, Nat.mul_left_comm (2^q), ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  exact Nat.le_antisymm (round_mono F (P q) (P 149) (Nat.le_of_eq e))
    (round_mono F (P 149) (P q) (Nat.le_of_eq e.symm))

/-- `asif_mc_scale_df_pow2` for a normalized pair away from the ends of the exponent range. The
answer is `false` for other arguments. -/
noncomputable def scaleF (h l : W) (k : Int) (f : W → Bool) : Bool :=
  addF h l fun s => Nat.beq s.toNat h.toNat && Nat.blt (h.toNat%2^31) 0x7f800000 &&
    Nat.blt (l.toNat%2^31) 0x7f800000 && Nat.ble 50 (h.toNat%2^31/2^23) && Nat.ble (h.toNat%2^31/2^23) 253 &&
    decide (-149 ≤ k) && decide (k ≤ 149) &&
    forceWord (BitVec.ofNat 32 (h.toNat/2^31*2^31 + roundOnce ((val h + val l).natAbs*2^(149+k).toNat))) f

theorem scaleF_sound {h l k : W} {f : W → Bool} (ok : scaleF h l k.toInt f = true) :
    f (asif_mc_scale_df_pow2 ⟨h, l⟩ k) = true := by
  simp only [scaleF, addF_eq, forceWord_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨n, fh⟩, fl⟩, lo⟩, hi⟩, k1⟩, k2⟩, ok⟩ := ok
  have fh : finite h := by unfold finite; rw [F_sign, F_inf]; exact fh
  have fl : finite l := by unfold finite; rw [F_sign, F_inf]; exact fl
  have s := scale_spec (k := k) (p := k.toInt.toNat) (q := (-k.toInt).toNat) fh fl (BitVec.eq_of_toNat_eq n)
    lo hi (by omega) (by omega) (by omega)
  rw [round_scaled _ (r := (149 + k.toInt).toNat) (by omega), roundTo_eq, ← roundOnce_eq] at s
  rwa [← s, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok

/-- `asif_exp_df_scaled` at a word. `f` receives the exponent and the pair. -/
noncomputable def coreF (x : W) (f : Int → W → W → Bool) : Bool :=
  argFast x fun th tl => powerFast th tl fun n h l => forceInt (n/64) fun k => f k h l

theorem coreF_sound {x : W} {f : Int → W → W → Bool} (h : coreF x f = true) :
    f (asif_exp_df_scaled ⟨x, 0#32⟩).2.toInt (asif_exp_df_scaled ⟨x, 0#32⟩).1.hi
      (asif_exp_df_scaled ⟨x, 0#32⟩).1.lo = true := by
  unfold coreF at h
  rw [argFast_eq] at h
  obtain ⟨n, -, e, ok⟩ := powerFast_sound h
  rw [forceInt_eq] at ok
  rw [core_eq, e]
  exact ok

end AsIf.Hyp
