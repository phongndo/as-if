import AsIf.MathCore.Exp10m1Link
import AsIf.MathCore.Exp2m1Far

/-!
The last step of `as_if_exp10m1f_cr` for `|x| > 1/8`, `v*2^k - 1`. As in `exp2m1f`, but `x > -8` allows
`k = -27`, one below the `exp2m1f` lemmas.
-/

namespace AsIf.Exp10m1
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

local instance (w : W) : Decidable (finite w) := inferInstanceAs (Decidable (_ < _))

/-- The word `2^k` for `-27 ≤ k ≤ 49`. -/
theorem power_val {k : W} (k1 : -27 ≤ k.toInt) (k2 : k.toInt ≤ 49) :
    finite ((k + 127#32) <<< 23) ∧ val ((k + 127#32) <<< 23) = 2^(k.toInt + 149).toNat := by
  have all : ((List.range 77).all fun i => decide (finite ((BitVec.ofInt 32 ((i:Int) - 27) + 127#32) <<< 23) ∧
      val ((BitVec.ofInt 32 ((i:Int) - 27) + 127#32) <<< 23) = 2^(122 + i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all (k.toInt + 27).toNat (List.mem_range.mpr (by omega)))
  rw [show (((k.toInt + 27).toNat : Nat) : Int) - 27 = k.toInt by omega, BitVec.ofInt_toInt,
    show 122 + (k.toInt + 27).toNat = (k.toInt + 149).toNat by omega] at h
  exact h

/-- A word between `1/2` and `4` times `2^(e-149)`, for `122 ≤ e ≤ 198`, is exact. -/
theorem hi_exact {a w : W} {e : Nat} (fa : finite a) (fw : finite w) (vw : val w = 2^e) (e1 : 122 ≤ e)
    (e2 : e ≤ 198) (lo : 1/2 ≤ rv a) (hi : rv a ≤ 4) : finite (fmul a w) ∧ rv (fmul a w) = rv a * rv w := by
  obtain ⟨m, s, ea, m1, m2, s1⟩ := mantissa fa
  have big : 2^148 ≤ (val a).natAbs := by
    have := le_natAbs (w := a) (B := 1/2) (.inl lo)
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have small : (val a).natAbs ≤ 2^151 := by
    have := natAbs_le (w := a) (B := 4) (by unfold Within; constructor <;> grind)
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have pos : 0 < val a := by
    have : (0:Rat) < val a := by unfold rv at lo; grind
    exact_mod_cast this
  have s2 : 125 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ (2^24-1)*2^124 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have m3 : 2^23 ≤ m := by
    rcases m2 with z | b
    · omega
    · exact b
  have s3 : s ≤ 128 := by
    apply Nat.le_of_not_lt
    intro lt
    have : 2^23*2^129 ≤ m*2^s := Nat.mul_le_mul m3 (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have va : val a = ((m*2^s : Nat) : Int) := by rw [← ea]; omega
  have eq : m*2^s*2^e = m*2^(s+e-149)*2^149 := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.mul_assoc, ← Nat.pow_add, show s+e-149+149 = s+e by omega]
  obtain ⟨g, v⟩ := mul_exact (y := ((m*2^(s+e-149) : Nat) : Int)) fa fw
    (by rw [va, vw]; exact_mod_cast eq) (fits_of m (s+e-149) rfl (by omega) (by omega))
  have v' : val (fmul a w) = ((m*2^(s+e-149) : Nat) : Int) := v
  refine ⟨g, ?_⟩
  have eqR : ((m*2^s*2^e : Nat) : Rat) = ((m*2^(s+e-149)*2^149 : Nat) : Rat) := by rw [eq]
  push_cast at eqR
  unfold rv
  rw [v', va, vw]
  push_cast
  generalize (2:Rat)^(s+e-149) = A at *
  generalize (2:Rat)^s = B at *
  generalize (2:Rat)^e = C at *
  grind

/-- A pair near 1 times `2^k`. The high word is exact, the low one up to `2^-48` of the high one. -/
theorem scale_hi {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -27 ≤ k.toInt) (k2 : k.toInt ≤ 49)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) :
    finite (fmul v.hi ((k + 127#32) <<< 23)) ∧ finite (fmul v.lo ((k + 127#32) <<< 23)) ∧
      rv (fmul v.hi ((k + 127#32) <<< 23)) = rv v.hi * rv ((k + 127#32) <<< 23) ∧
      Within (rv (fmul v.lo ((k + 127#32) <<< 23)) - rv v.lo * rv ((k + 127#32) <<< 23))
        (rv v.hi * rv ((k + 127#32) <<< 23) * (101/100)/2^48) ∧
      rv ((k + 127#32) <<< 23) = ((2^(k.toInt + 27).toNat : Nat) : Rat)/2^27 := by
  obtain ⟨fw, vw⟩ := power_val k1 k2
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny = 1/2^149 := rfl
  have hu : u = 8388609 / 140737488355328 := rfl
  have ew : rv ((k + 127#32) <<< 23) = ((2^(k.toInt + 27).toNat : Nat) : Rat)/2^27 := by
    unfold rv
    rw [vw, show (k.toInt + 149).toNat = (k.toInt + 27).toNat + 122 by omega, Int.pow_add]
    push_cast
    generalize (2:Rat)^(k.toInt + 27).toNat = A
    grind
  have P1 : 1/2^27 ≤ rv ((k + 127#32) <<< 23) := by
    rw [ew]
    have : ((1:Nat):Rat) ≤ ((2^(k.toInt + 27).toNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 27).toNat = A at *
    grind
  have P2 : rv ((k + 127#32) <<< 23) ≤ 2^49 := by
    rw [ew]
    have : ((2^(k.toInt + 27).toNat : Nat) : Rat) ≤ ((2^76 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 27).toNat = A at *
    grind
  generalize (k + 127#32) <<< 23 = w at *
  obtain ⟨g1, e1⟩ := hi_exact p.hi fw vw (by omega) (by omega) (by grind) (by grind)
  have wl : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; unfold Within; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have HQ := Rat.mul_le_mul_of_nonneg_left P2 (show (0:Rat) ≤ rv v.hi by grind)
  have HP := Rat.mul_le_mul_of_nonneg_left P1 (show (0:Rat) ≤ rv v.hi by grind)
  obtain ⟨g2, n2⟩ := mul_near (B := rv v.hi * rv w/2^24) p.lo fw
    (by
      have := wl.mul (show Within (rv w) (rv w) by unfold Within; constructor <;> grind)
      unfold Within at *; constructor <;> grind)
    (by grind)
  refine ⟨g1, g2, e1, ?_, ew⟩
  rw [hu, t1] at n2
  unfold Within at *
  constructor <;> grind

/-- **`v*2^k - 1`** for a pair `v` between 0.97 and 2.03 and `-27 ≤ k < 50`, with `v*2^k` away from 1:
one rounding of a sum within `(4.04*v.hi*2^k + 1.01)/2^48`. -/
theorem less_value {v : DF} {k : W} (p : Exp.Pair v.hi v.lo) (k1 : -27 ≤ k.toInt) (k2 : k.toInt < 50)
    (h1 : 97/100 ≤ rv v.hi) (h2 : rv v.hi ≤ 203/100) {P : Rat}
    (hP : P = ((2^(k.toInt + 27).toNat : Nat) : Rat)/2^27)
    (away : 1 + 1/2^10 ≤ rv v.hi*P ∨ rv v.hi*P ≤ 1 - 1/2^10) :
    ∃ S : Int, S ≠ 0 ∧
      (fadd (Power.less v k).hi (Power.less v k).lo).toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
      Within ((S : Rat)/2^149 - ((rv v.hi + rv v.lo)*P - 1)) ((404/100*(rv v.hi*P) + 101/100)/2^48) := by
  obtain ⟨g1, g2, e1, n2, ew⟩ := scale_hi p k1 (by omega) h1 h2
  have P1 : 1/2^27 ≤ P := by
    rw [hP]
    have : ((1:Nat):Rat) ≤ ((2^(k.toInt + 27).toNat : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 27).toNat = A at *
    grind
  have P2 : P ≤ 2^49 := by
    rw [hP]
    have : ((2^(k.toInt + 27).toNat : Nat) : Rat) ≤ ((2^76 : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide) (by omega))
    push_cast at this ⊢
    generalize (2:Rat)^(k.toInt + 27).toNat = A at *
    grind
  rw [← hP] at ew
  unfold Power.less
  generalize (k + 127#32) <<< 23 = w at *
  rw [ew] at e1 n2
  clear ew hP
  have one : rv (fneg 0x3f800000#32) = -1 := by decide +kernel
  have fo : finite (fneg 0x3f800000#32) := by unfold finite; decide
  have wl0 : Within (rv v.lo) (rv v.hi/2^24) := by
    have := thin_word p.ratio 1 (B := rv v.hi) (by rw [Rat.one_mul]; unfold Within; constructor <;> grind)
    rwa [Rat.one_mul] at this
  have HP := Rat.mul_le_mul_of_nonneg_left P1 (show (0:Rat) ≤ rv v.hi by grind)
  have HQ := Rat.mul_le_mul_of_nonneg_left P2 (show (0:Rat) ≤ rv v.hi by grind)
  have lo : Within (rv v.lo * P) (rv v.hi * P/2^24) := by
    have := wl0.mul (show Within P P by unfold Within; constructor <;> grind)
    unfold Within at *; constructor <;> grind
  have r := Exp2m1.addf_wide (H := rv v.hi * P) (B := 1) (Z := (rv v.hi * P + 1)/2^20) g1 g2 fo
    (by rw [e1]; unfold Within; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
    (by rw [one]; unfold Within; constructor <;> grind) (by grind) (by grind) (by grind)
    (by
      rw [e1, one]
      rcases away with a | a
      · left; grind
      · right; grind) (by grind)
  dsimp only at r
  generalize asif_df_add_f ⟨fmul v.hi w, fmul v.lo w⟩ (fneg 0x3f800000#32) = q at *
  obtain ⟨⟨q1, q2, q3⟩, err⟩ := r
  rw [e1, one] at err
  have sum : ((val q.hi + val q.lo : Int) : Rat)/2^149 = rv q.hi + rv q.lo := by unfold rv; push_cast; grind
  have ne : val q.hi + val q.lo ≠ 0 := by
    intro z
    have c : ((val q.hi + val q.lo : Int) : Rat) = 0 := by rw [z]; rfl
    rw [c] at sum
    unfold Within at err n2 lo
    rcases away with a | a <;> grind
  refine ⟨val q.hi + val q.lo, ne, add_code q1 q2 ne, ?_⟩
  rw [sum]
  unfold Within at err n2 ⊢
  constructor <;> grind

end AsIf.Exp10m1
