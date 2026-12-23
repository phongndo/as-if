import AsIf.MathCore.Exp10m1Main
import AsIf.MathCore.Exp10Main
import AsIf.MathCore.ExpPoints
import AsIf.MathCore.Expm1Main

/-! The branch of `as_if_exp10m1f_cr` with the table is the core of `exp10f`; the kernel versions of the branches. -/

namespace AsIf.Exp10m1
open MathCore EFT EFT.Lane Grid Alg Hyp Power Program
open AsIf.Exp (wordOf)

/-- The pair and the exponent of the table branch are those of `exp10f`. -/
theorem far_eq (x : W) :
    far x = ending (Exp.power (Exp10.product x)) (Exp.scaleOf (Exp10.product x)) := by
  unfold far core whole prod
  rw [Exp10.product_eq]
  generalize Exp10.product x = t
  rw [show fmul (fneg (rintf (fmul t.hi 0x42800000#32))) 0x3c800000#32 = Exp.back t.hi from rfl, Exp.rest_eq]
  refine congr (congrArg ending (Exp.power_eq ⟨get (Exp.rest t) 6, get (Exp.rest t) 8⟩
    ⟨at1 ASIF_EXP2_HI (toInt (Exp.whole t.hi) &&& 63#32), at1 ASIF_EXP2_LO (toInt (Exp.whole t.hi) &&& 63#32)⟩)) ?_
  exact (Exp10.shift_eq (toInt (Exp.whole t.hi))).symm

/-! The same branch for the kernel. -/

noncomputable def farF (x : W) (f : W → Bool) : Bool :=
  Exp10.argFast x fun th tl => Exp.powerFast th tl fun n h l => endingF ⟨h, l⟩ (n/64) f

theorem farF_sound {x : W} {f : W → Bool} (h : farF x f = true) : f (far x) = true := by
  unfold farF at h
  rw [Exp10.argFast_eq] at h
  obtain ⟨n, -, hk, ok⟩ := Exp.powerFast_sound h
  rw [far_eq]
  generalize Exp.scaleOf (Exp10.product x) = k at hk ⊢
  generalize Exp.power (Exp10.product x) = v at ok ⊢
  obtain ⟨a, b⟩ := v
  apply endingF_sound
  rw [hk]
  exact ok

noncomputable def fast (x : W) (f : W → Bool) : Bool :=
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x25000000#32) (tinyF ln10 x f) <|
  cond (BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32) (nearF ln10 x f) (farF x f)

theorem fast_sound {x : W} {f : W → Bool} (h : fast x f = true) : f (outcome x) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ult (x &&& 0x7fffffff#32) 0x25000000#32 with
  | true => rw [c, cond_t] at h; rw [cond_t]; exact tinyF_sound h
  | false =>
    rw [c, cond_f] at h; rw [cond_f]
    cases d : BitVec.ule (x &&& 0x7fffffff#32) 0x3e000000#32 with
    | true => rw [d, cond_t, nearF_eq] at h; rw [cond_t]; exact h
    | false => rw [d, cond_f] at h; rw [cond_f]; exact farF_sound h

/-! The comparisons for single inputs. The sign of the input selects `10^x - 1` or `1 - 10^x`. -/

/-- `ln 10` in units of `2^-100`. -/
def rate : Nat := 2918873375210475425442079017697

def checkNear (g : Nat) (s : Int) (y : Nat) : Bool := betweenNear rate (Expm1.mixOf (decide (s < 0))) g s y
def checkFar (g : Nat) (s : Int) (y : Nat) : Bool := between rate (Expm1.mixOf (decide (s < 0))) g s y

/-- **What a point check proves.** -/
theorem point_sound {ok : Nat → Int → Nat → Bool} {hard : List W} {g : Nat} {s : Int} {x : W}
    (hx : wordOf g s = x) (soft : x ∉ hard) (h : Power.pointOk ok hard fast g s = true) :
    ok g s ((outcome x).toNat % 2^31) = true := by
  unfold Power.pointOk at h
  rw [forceWord_eq, hx, Bool.or_eq_true] at h
  exact fast_sound (h.resolve_left fun m => soft (List.contains_iff_mem.mp m))

/-! The table. -/

/-- `y` is the rounded value at the word `x`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat % 2^31 / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let neg := decide (2^31 ≤ x.toNat)
  let s : Int := cond neg (-m) m
  decide (val x = s*2^(149-g)) && decide (17 ≤ g) && decide (g ≤ 149) && (decide (2^31 ≤ y.toNat) == neg) &&
    cond (Nat.ble 27 g) (checkNear g s (y.toNat % 2^31)) (checkFar g s (y.toNat % 2^31))

theorem entries_ok : (hardWords.all fun x => hardOk x (as_if_exp10m1f_cr x)) = true := by decide +kernel

end AsIf.Exp10m1
