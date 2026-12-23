import AsIf.MathCore.TrigammaParts
import AsIf.MathCore.TrigammaModel
import AsIf.MathCore.Expm1Eval

/-! The branches of `as_if_trigammaf_cr`, the same arithmetic for the kernel, and the check of one input. -/

namespace AsIf.Trigamma
open MathCore EFT EFT.Lane Alg Grid
open Sweep (forceNat forceNat_eq)

set_option Elab.async false

theorem mag_ule_t {x n : W} (h : x.toNat % 2^31 ≤ n.toNat) : BitVec.ule (x &&& 0x7fffffff#32) n = true := by
  rw [BitVec.ule, mag_eq]; exact decide_eq_true h
theorem mag_ule_f {x n : W} (h : n.toNat < x.toNat % 2^31) : BitVec.ule (x &&& 0x7fffffff#32) n = false := by
  rw [BitVec.ule, mag_eq]; exact decide_eq_false (by omega)
theorem ule_t {a b : W} (h : a.toNat ≤ b.toNat) : BitVec.ule a b = true := decide_eq_true h
theorem ule_f {a b : W} (h : b.toNat < a.toNat) : BitVec.ule a b = false := decide_eq_false (by omega)

def hardWords : List W := ASIF_HARD_TRIGAMMA.map fun l => at1 l 0#32

/-- The magnitude, its exponent and its significand. -/
def mag (x : W) : W := x &&& 0x7fffffff#32
def expo (x : W) : W := (mag x >>> 23) - 127#32
def sig (x : W) : W := (127#32 <<< 23) ||| (mag x &&& 0x7fffff#32)

/-- `1/s^2`, and `1/s^2 + zeta(2)*2^(2*k)`. -/
def square (x : W) : DF := asif_df_div ⟨0x3f800000#32, 0#32⟩ (asif_df_2prod (sig x) (sig x))
def zeta (x : W) : DF := asif_df_mul_f ⟨0x3fd28d33#32, 0x322582c3#32⟩ (((2#32 * expo x) + 127#32) <<< 23)
def small (x : W) : DF := cond (BitVec.ule 0x33000000#32 (mag x)) (asif_df_add (square x) (zeta x)) (square x)

set_option linter.unusedVariables false in
/-- The function without the table and the special inputs: `next1` of the source, word for word. -/
def next (x : W) : W :=
  let ax : W := (x &&& 0x7fffffff#32)
  let sgn : W := (x &&& 0x80000000#32)
  cond (BitVec.ult ax 0x34800000#32)
      (let k_shift : W := ((ax >>> 23) - 127#32)
      let sx : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
      let s2 : DF := (asif_df_2prod sx sx)
      let invs2 : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) s2)
      let invs2 :=
        cond (BitVec.ule 0x33000000#32 ax)
          (let sc : W := (((2#32 * k_shift) + 127#32) <<< 23)
          let zeta2 : DF := (DF.mk 0x3fd28d33#32 0x322582c3#32)
          let invs2 := (asif_df_add invs2 (asif_df_mul_f zeta2 sc))
          invs2)
          (invs2)
      (asif_mc_scale_df_pow2 invs2 ((-2#32) * k_shift)))
    <|
  cond (!(sgn != 0))
      (cond (BitVec.ule 0x50000000#32 x)
          ((asif_mc_trigamma_tail x (fdiv 0x3f800000#32 x)))
        <|
      let r : DF := (asif_trigamma_pos_df (DF.mk x 0x00000000#32))
      (fadd r.hi r.lo))
    <|
  let nf : W := (rintf x)
  let r : W := (fsub x nf)
  cond (feq r 0x00000000#32)
      (0x7f800000#32)
    <|
  let pi_df : DF := (DF.mk 0x40490fdb#32 0xb3bbbd2e#32)
  let ar : W := (fabsf r)
  let sv : DF := default
  let cv : DF := default
  let (sv, cv) :=
    cond (fle ar 0x3e800000#32)
      (let th : DF := (asif_df_mul_f pi_df ar)
      let (sv, cv) := (asif_mc_sincos_reduced th)
      (sv, cv))
      (let th : DF := (asif_df_mul_f pi_df (fsub 0x3f000000#32 ar))
      let (cv, sv) := (asif_mc_sincos_reduced th)
      (sv, cv))
  let p_over_s : DF := (asif_df_div pi_df sv)
  let csc2 : DF := (asif_df_mul p_over_s p_over_s)
  let p1mx : DF := (asif_trigamma_ge1_df (asif_df_2sum 0x3f800000#32 (fneg x)))
  let res : DF := (asif_df_add csc2 (DF.mk (fneg p1mx.hi) (fneg p1mx.lo)))
  (fadd res.hi res.lo)

/-- The inputs that reach the table. -/
structure Regular (x : W) : Prop where
  lo : 0x1f800000 < x.toNat % 2^31
  hi : x.toNat % 2^31 < 0x7f800000
  neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x4b000000

theorem left_f {x : W} (h : Regular x) :
    ((x &&& 0x80000000#32 != 0) && BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32)) = false := by
  rw [sign_test]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ule_mag_f (by have := h.neg s; simp; omega), Bool.and_false]
  · rw [decide_eq_false s, Bool.false_and]

theorem next_eq {x : W} (h : Regular x) (soft : x ∉ hardWords) : as_if_trigammaf_cr x = next x := by
  have none := table_none 61 soft (by decide +kernel)
  have := h.lo
  have := h.hi
  unfold as_if_trigammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f,
    left_f h, cond_f, mag_ule_f (by simp; omega), cond_f, none]
  exact Bool.cond_self _ (next x)

/-! The other branches. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_trigammaf_cr x = fadd x x := by
  unfold as_if_trigammaf_cr
  dsimp only
  rw [ult_mag_t (by simp; omega), cond_t]

theorem of_left {x : W} (s : 2^31 ≤ x.toNat) (lo : 0x4b000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_trigammaf_cr x = 0x7f800000#32 := by
  unfold as_if_trigammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f, mag_beq_f (by simp; omega), cond_f,
    sign_test, decide_eq_true s, Bool.true_and, ule_mag_t (by simp; omega), cond_t]

theorem of_tiny {x : W} (h : x.toNat % 2^31 ≤ 0x1f800000) : as_if_trigammaf_cr x = 0x7f800000#32 := by
  unfold as_if_trigammaf_cr
  dsimp only
  rw [ult_mag_f (by simp; omega), cond_f]
  by_cases z : x.toNat % 2^31 = 0
  · rw [mag_beq_t (by simpa using z), cond_t]
  · rw [mag_beq_f (by simpa using z), cond_f, mag_beq_f (by simp; omega), cond_f, ule_mag_f (by simp; omega),
      Bool.and_false, cond_f, mag_ule_t (by simp; omega), cond_t]

theorem of_infinity : as_if_trigammaf_cr 0x7f800000#32 = 0#32 ∧ as_if_trigammaf_cr 0xff800000#32 = 0x7fc00000#32 := by
  decide +kernel

/-! The same arithmetic for the kernel. -/

variable {α : Type}

noncomputable def loopF : Nat → DF × DF → (DF × DF → α) → α
  | 0, s, f => f ((whileLoop more step 0 s).getD default)
  | n+1, s, f => cond (flt s.2.hi 0x41200000#32) (dfMulF s.2 s.2 fun q => dfDivF ⟨0x3f800000#32, 0#32⟩ q fun q =>
      dfAddF s.1 q fun a => dfAddWordF s.2 0x3f800000#32 fun x => loopF n (a, x) f) (f s)

theorem loopF_eq (n : Nat) (s : DF × DF) (f : DF × DF → α) :
    loopF n s f = f ((whileLoop more step n s).getD default) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [loopF, dfMulF_eq, dfDivF_eq, dfAddF_eq, dfAddWordF_eq, ih, whileLoop, more, step]
    cases flt s.2.hi 0x41200000#32 <;> rfl

noncomputable def seriesF (x : DF) (f : DF → α) : α :=
  dfDivF ⟨0x3f800000#32, 0#32⟩ x fun i => dfMulF i i fun q =>
  fmaF q.hi 0x3f955555#32 0xbe819608#32 fun t => fmaF q.hi t 0x3d9b13b1#32 fun t => fmaF q.hi t 0xbd088889#32 fun t =>
  mulF q.hi t fun t => dfAddWordF ⟨0x3cc30c31#32, 0xb073cf3d#32⟩ t fun p => dfMulF p q fun p =>
  dfAddF ⟨0xbd088889#32, 0x30888889#32⟩ p fun p => dfMulF p q fun p => dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ p fun p =>
  dfMulWordF q 0x3f000000#32 fun h => dfAddF i h fun a => dfMulF q i fun c => dfMulF c p fun b => dfAddF a b f

theorem seriesF_eq (x : DF) (f : DF → α) : seriesF x f = f (series x) := by
  simp only [seriesF, dfMulF_eq, dfDivF_eq, dfAddF_eq, dfAddWordF_eq, fmaF_eq, mulF_eq, dfMulWordF_eq]
  rfl

noncomputable def ge1F (x : DF) (f : DF → α) : α :=
  loopF 64 (⟨0#32, 0#32⟩, x) fun s => seriesF s.2 fun t => dfAddF s.1 t f

theorem ge1F_eq (x : DF) (f : DF → α) : ge1F x f = f (asif_trigamma_ge1_df x) := by
  simp only [ge1F, loopF_eq, seriesF_eq, dfAddF_eq]
  rfl

noncomputable def posF (x : W) (f : DF → α) : α :=
  cond (flt x 0x3f800000#32) (dfMulF ⟨x, 0#32⟩ ⟨x, 0#32⟩ fun q => dfDivF ⟨0x3f800000#32, 0#32⟩ q fun i =>
    dfAddWordF ⟨x, 0#32⟩ 0x3f800000#32 fun y => ge1F y fun g => dfAddF g i f) (ge1F ⟨x, 0#32⟩ f)

theorem posF_eq (x : W) (f : DF → α) : posF x f = f (asif_trigamma_pos_df ⟨x, 0#32⟩) := by
  simp only [posF, ge1F_eq, dfMulF_eq, dfDivF_eq, dfAddF_eq, dfAddWordF_eq]
  unfold asif_trigamma_pos_df
  cases flt x 0x3f800000#32 <;> rfl

/-- The result for a positive input, from `2^-22` to `2^33`. -/
noncomputable def rightF (x : W) (f : W → α) : α :=
  cond (hardWords.contains x) (forceWord (as_if_trigammaf_cr x) f) (posF x fun p => addF p.hi p.lo f)

theorem rightF_eq {x : W} (lo : 0x34800000 ≤ x.toNat) (hi : x.toNat < 0x50000000) (f : W → α) :
    rightF x f = f (as_if_trigammaf_cr x) := by
  have r : Regular x := ⟨by omega, by omega, fun _ => by omega⟩
  simp only [rightF, posF_eq, addF_eq, forceWord_eq]
  cases c : hardWords.contains x with
  | true => rfl
  | false =>
    rw [cond_f, next_eq r fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c]
    unfold next
    dsimp only
    rw [mag_ult_f (by simp; omega), cond_f, sign_test, decide_eq_false (by omega), Bool.not_false, cond_t,
      ule_f (by change x.toNat < 0x50000000; omega), cond_f]

/-- The result of the scaled reciprocal square. -/
noncomputable def smallF (x : W) (f : W → Bool) : Bool :=
  forceWord (sig x) fun s => twoProdF s s fun q => dfDivF ⟨0x3f800000#32, 0#32⟩ q fun r =>
  forceWord ((-2#32) * expo x) fun k => forceInt k.toInt fun k => cond (BitVec.ule 0x33000000#32 (mag x))
    (forceWord (((2#32 * expo x) + 127#32) <<< 23) fun c => dfMulWordF ⟨0x3fd28d33#32, 0x322582c3#32⟩ c fun z =>
      dfAddF r z fun p => Hyp.scaleF p.hi p.lo k f) (Hyp.scaleF r.hi r.lo k f)

/-- The result below `2^-22` in magnitude. -/
noncomputable def tinyF (x : W) (f : W → Bool) : Bool :=
  cond (hardWords.contains x) (forceWord (as_if_trigammaf_cr x) f)
    (cond (Nat.ble (x.toNat % 2^31) 0x1f800000) (f 0x7f800000#32) (smallF x f))

theorem next_small {x : W} (h : x.toNat % 2^31 < 0x34800000) :
    next x = asif_mc_scale_df_pow2 (small x) ((-2#32) * expo x) := by
  unfold next
  dsimp only
  rw [mag_ult_t (by simp; omega), cond_t]
  all_goals rfl

theorem tinyF_sound {x : W} (h : x.toNat % 2^31 < 0x34800000) {f : W → Bool} (H : tinyF x f = true) :
    f (as_if_trigammaf_cr x) = true := by
  simp only [tinyF, forceWord_eq] at H
  cases c : hardWords.contains x with
  | true => rwa [c] at H
  | false =>
    rw [c, cond_f] at H
    cases t : Nat.ble (x.toNat % 2^31) 0x1f800000 with
    | true => rw [t, cond_t] at H; rwa [of_tiny (Nat.ble_eq.mp t)]
    | false =>
      rw [t, cond_f] at H
      have t : ¬ x.toNat % 2^31 ≤ 0x1f800000 := by rw [← Nat.ble_eq, t]; simp
      have soft : x ∉ hardWords := fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c
      have reg : Regular x := ⟨by omega, by omega, fun _ => by omega⟩
      rw [next_eq reg soft, next_small h]
      simp only [smallF, forceWord_eq, forceInt_eq, twoProdF_eq, dfDivF_eq, dfMulWordF_eq, dfAddF_eq] at H
      unfold small
      cases m : BitVec.ule 0x33000000#32 (mag x) with
      | true => rw [m, cond_t] at H; exact Hyp.scaleF_sound H
      | false => rw [m, cond_f] at H; exact Hyp.scaleF_sound H

/-! One input of a binade. -/

/-- The word of input `i`. -/
def Binade.word (u : Binade) (i : Nat) : W := BitVec.ofNat 32 ((bif u.neg then 2^31 else 0) + (u.b+63)*2^23 + i)

/-- The value and the bounds of its error lie between the two midpoints next to the result. -/
noncomputable def Binade.point (u : Binade) (fast : W → (W → Bool) → Bool) (i : Nat) : Bool :=
  forceNat ((2^23+i)*u.s) fun A => forceNat u.N fun N => forceNat (2^u.shape.P) fun M =>
  cond u.neg (Nat.blt A N) true && modelF M 1 u.neg N 0 u.n A fun m => forceInt m.lo fun lo => forceNat m.hi fun hi =>
  fast (u.word i) fun r => forceNat r.toNat fun c => Nat.blt 0 c && Nat.ble c 0x7f800000 &&
  decide (((mid (c-1)*M : Nat) : Int) < lo*2^150) && Nat.blt (hi*2^150) (mid c*M)

noncomputable def Binade.points (u : Binade) (fast : W → (W → Bool) → Bool) : Bool := u.skip.all (u.point fast)

end AsIf.Trigamma
