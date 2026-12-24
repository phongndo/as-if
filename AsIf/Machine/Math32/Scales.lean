import AsIf.MathCore.Source
import AsIf.Machine.Math32.Bound

/-!
The result of `asif_mc_scale_df_pow2` is no NaN if both floats of the pair are finite, for every
exponent `k`. The compiled callers use the result in operations that would keep the bits of a NaN.
`scaleNumber` is the rule for `word_cases`: it takes the bounds of both floats from `Bound`.
-/

namespace AsIf.Machine.Math32.Exps

open AsIf.MathCore

/-- `w` is no NaN. -/
def Num (w : W) : Prop := w.toNat % 2^31 ≤ 0x7f800000

theorem num_cond {c : Bool} {a b : W} (h : c = true → Num a) (g : c = false → Num b) :
    Num (cond c a b) := by
  cases c
  · exact g rfl
  · exact h rfl

theorem magnitude (w : W) : (w &&& 0x7fffffff#32).toNat = w.toNat % 2^31 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod w.toNat 31

/-- The sign does not matter. -/
theorem num_sign (h : W) {q : W} (le : q.toNat ≤ 0x7f800000) :
    Num ((h &&& 0x80000000#32) ||| q) := by
  unfold Num
  have z : (h &&& 0x80000000#32).toNat % 2^31 = 0 := by
    rw [BitVec.toNat_and, Nat.and_mod_two_pow]
    exact Nat.and_zero _
  rw [BitVec.toNat_or, Nat.or_mod_two_pow, z, Nat.zero_or]
  omega

theorem num_zero {h : W} (z : h.toNat % 2^31 = 0) (l : W) : Num (h &&& l) := by
  unfold Num
  rw [BitVec.toNat_and, Nat.and_mod_two_pow, z, Nat.zero_and]
  omega

/-- The last part of `asif_mc_scale_df_pow2`: `h` has the exponent `e`, and `l` decides a tie. -/
def last (h l k e : W) : W :=
  let sign : W := (h &&& 0x80000000#32)
  cond (BitVec.sle (255#32 - e) k)
      ((sign ||| 0x7f800000#32))
    <|
  cond (BitVec.sle k ((-24#32) - e))
      (sign)
    <|
  let e := (e + k)
  let frac : W := (h &&& 0x7fffff#32)
  cond (BitVec.slt 0#32 e)
      (((sign ||| (e <<< 23)) ||| frac))
    <|
  let m : W := (0x800000#32 ||| frac)
  let shift : W := (1#32 - e)
  let q : W := (m >>> shift.toNat)
  let rem : W := (m - (q <<< shift.toNat))
  let mid : W := (1#32 <<< (shift - 1#32).toNat)
  let up : W := (cond ((l &&& 0x7fffffff#32) == 0#32) (q &&& 1#32) (1#32 ^^^ ((l ^^^ h) >>> 31)))
  let q :=
    cond ((BitVec.ult mid rem) || ((rem == mid) && (up != 0)))
      (let q := (q + 1#32)
      q)
      (q)
  (sign ||| q)

theorem last_num (h l k e : W) : Num (last h l k e) := by
  have fr : (h &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have lk := k.isLt
  have le := e.isLt
  unfold last
  refine num_cond (fun _ => num_sign h (Nat.le_refl _)) fun top => ?_
  refine num_cond (fun _ => ?_) fun low => ?_
  · have := num_sign h (q := 0#32) (Nat.zero_le _)
    rwa [BitVec.or_zero] at this
  have sum : -24 < (e + k).toInt ∧ (e + k).toInt < 255 := by
    rw [BitVec.sle_eq_decide] at top low
    replace top := of_decide_eq_false top
    replace low := of_decide_eq_false low
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub,
      BitVec.toNat_ofNat] at top
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub,
      show (-24#32 : W).toNat = 4294967272 from rfl] at low
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add]
    omega
  refine num_cond (fun pos => ?_) fun neg => ?_
  · have pos := of_decide_eq_true pos
    rw [show (0#32 : W).toInt = 0 from rfl] at pos
    have small : (e + k).toNat < 255 := by
      have := (e + k).isLt
      rw [BitVec.toInt_eq_toNat_cond] at pos sum
      omega
    rw [BitVec.or_assoc]
    refine num_sign h ?_
    have up : (e + k).toNat <<< 23 % 2^32 = (e + k).toNat <<< 23 := by
      rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, up, ← Nat.shiftLeft_add_eq_or_of_lt fr,
      Nat.shiftLeft_eq]
    omega
  · have neg := of_decide_eq_false neg
    rw [show (0#32 : W).toInt = 0 from rfl] at neg
    have shift : 1 ≤ (1#32 - (e + k)).toNat := by
      have := (e + k).isLt
      rw [BitVec.toInt_eq_toNat_cond] at neg sum
      rw [BitVec.toNat_sub, show (1#32 : W).toNat = 1 from rfl]
      omega
    have m : (0x800000#32 ||| h &&& 0x7fffff#32).toNat < 2^24 := by
      rw [BitVec.toNat_or]
      exact Nat.or_lt_two_pow (by decide) (Nat.lt_trans fr (by decide))
    have q : ((0x800000#32 ||| h &&& 0x7fffff#32) >>> (1#32 - (e + k)).toNat).toNat < 2^23 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      refine Nat.lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) shift)
        (by decide)) ?_
      omega
    refine num_sign h ?_
    generalize (0x800000#32 ||| h &&& 0x7fffff#32) >>> (1#32 - (e + k)).toNat = w at q ⊢
    dsimp only
    cases (BitVec.ult _ _ || _ : Bool)
    · exact Nat.le_of_lt (Nat.lt_trans q (by decide))
    · change (w + 1#32).toNat ≤ _
      rw [BitVec.toNat_add, show (1#32 : W).toNat = 1 from rfl]
      omega

theorem field (h : W) : ((h &&& 0x7fffffff#32) >>> 23).toNat = h.toNat % 2^31 / 2^23 := by
  rw [BitVec.toNat_ushiftRight, magnitude, Nat.shiftRight_eq_div_pow]

theorem magnitude_zero {h : W} (z : ((h &&& 0x7fffffff#32) == 0#32) = true) :
    h.toNat % 2^31 = 0 := by
  rw [← magnitude, eq_of_beq z]; rfl

theorem scale_num {v : DF} (hi : v.hi.toNat % 2^31 < 0x7f800000)
    (lo : v.lo.toNat % 2^31 < 0x7f800000) (k : W) : Num (asif_mc_scale_df_pow2 v k) := by
  have far := last_num
  unfold last at far
  dsimp only at far
  have near (h l k e : W) := num_cond (c := (h &&& 0x7fffffff#32) == 0#32) (a := h)
    (fun z => by have := magnitude_zero z; unfold Num; omega) fun _ => far h l k e
  unfold asif_mc_scale_df_pow2
  dsimp only
  have top (h : W) (fin : h.toNat % 2^31 < 0x7f800000)
      (t : ((h &&& 0x7fffffff#32) >>> 23 == 255#32) = true) : False := by
    have := congrArg BitVec.toNat (eq_of_beq t)
    rw [field h, show (255#32 : W).toNat = 255 from rfl] at this
    omega
  cases BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32) <;>
    dsimp only [Bool.cond_true, Bool.cond_false]
  · refine num_cond (fun t => (top _ hi t).elim) fun _ => ?_
    refine num_cond (fun z => num_zero (magnitude_zero z) _) fun _ => ?_
    refine num_cond (fun _ => ?_) fun _ => far ..
    cases BitVec.slt ((v.hi &&& 0x7fffffff#32) >>> 23) 50#32 <;>
      dsimp only [Bool.cond_true, Bool.cond_false]
    · cases ((v.hi &&& 0x7fffffff#32) >>> 23 == 254#32 : Bool) <;>
        dsimp only [Bool.cond_true, Bool.cond_false]
      · exact near ..
      · exact near ..
    · exact near ..
  · refine num_cond (fun t => (top _ lo t).elim) fun _ => ?_
    refine num_cond (fun z => num_zero (magnitude_zero z) _) fun _ => ?_
    refine num_cond (fun _ => ?_) fun _ => far ..
    cases BitVec.slt ((v.lo &&& 0x7fffffff#32) >>> 23) 50#32 <;>
      dsimp only [Bool.cond_true, Bool.cond_false]
    · cases ((v.lo &&& 0x7fffffff#32) >>> 23 == 254#32 : Bool) <;>
        dsimp only [Bool.cond_true, Bool.cond_false]
      · exact near ..
      · exact near ..
    · exact near ..

theorem scale_not_nan {v : DF} (hi : v.hi.toNat % 2^31 < 0x7f800000)
    (lo : v.lo.toNat % 2^31 < 0x7f800000) (k : W) : isNaN32 (asif_mc_scale_df_pow2 v k) = false :=
  decide_eq_false (Nat.not_lt.mpr (scale_num hi lo k))

open Lean Meta Cases in
/-- A proof that `a` is finite, from its interval. -/
def finite? (a : Expr) : BoundM (Option Expr) := do
  let some (h, A) ← bound a | return none
  let some ends := A.inner | return none
  let inner ← mkEq (← mkAppM ``Range32.Abs.inner #[toExpr A]) (toExpr (some ends))
  let e ← mkExpectedTypeHint (← mkEqRefl (toExpr (some ends))) inner
  return some (← mkAppM ``And.left #[← mkAppM ``Range32.Abs.Has.inner #[h, e]])

open Lean Meta Cases in
simproc_decl scaleNumber (isNaN32 (asif_mc_scale_df_pow2 _ _)) := fun e => do
  let #[v, k] := e.appArg!.getAppArgs | return .continue
  if e.hasLooseBVars then return .continue
  let some (hi, lo) ← find do
    let some p ← pair v | return none
    let some hi ← finite? (p.getArg! 0) | return none
    let some lo ← finite? (p.getArg! 1) | return none
    return some (hi, lo) | return .continue
  let h ← mkAppOptM ``scale_not_nan #[some v]
  let .forallE _ s t _ ← inferType h | return .continue
  let .forallE _ t _ _ := t | return .continue
  let h := mkApp3 h (← mkExpectedTypeHint hi s) (← mkExpectedTypeHint lo t) k
  return .done { expr := mkConst ``Bool.false, proof? := h }

end AsIf.Machine.Math32.Exps
