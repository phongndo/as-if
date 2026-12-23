import AsIf.MathCore.SoftplusMain
import AsIf.MathCore.SiluMain
import AsIf.MathCore.SinpiTiny

/-! The branches of the C function `as_if_mishf_cr`, and `x*tanh(log(1 + e^x))` as a maker. -/

namespace AsIf.Mish
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open Softplus (scaled)
open Silu (signed)

/-- `3/5` as a pair. -/
def slope : DF := ⟨0x3f19999a#32, 0xb2cccccd#32⟩

/-- The result for `|x| < 2^-31`: `3*x/5`, rounded once. -/
def tiny (x : W) : W :=
  (x &&& 0x80000000#32) ||| asif_mc_scale_df_pow2 (asif_df_mul_f slope (Sincos.splitOf (x &&& 0x7fffffff#32)).1)
    (Sincos.splitOf (x &&& 0x7fffffff#32)).2

/-- `e*(e + 2)`. -/
def square (e : DF) : DF := asif_df_mul e (asif_df_add_f e 0x40000000#32)

/-- `x*w/(w + 2)`. -/
def near (x : W) (w : DF) : DF := asif_df_mul_f (asif_df_div w (asif_df_add_f w 0x40000000#32)) x

/-- `e/2 + 1`. -/
def half (e : DF) : DF := asif_df_add_f ⟨fmul 0x3f000000#32 e.hi, fmul 0x3f000000#32 e.lo⟩ 0x3f800000#32

/-- `e + e^2/2 + 1`. -/
def farDen (e : DF) : DF :=
  asif_df_add_f (asif_df_add e ⟨fmul (fmul 0x3f000000#32 e.hi) e.hi, 0x00000000#32⟩) 0x3f800000#32

/-- `x*v*(1 + e/2)/(1 + e + e^2/2)`. -/
def far (x : W) (v e : DF) : DF := asif_df_mul_f (asif_df_div (asif_df_mul v (half e)) (farDen e)) x

/-- The power `v*2^k`, or 0 if it is tiny. -/
def smallPower (v : DF) (k : W) : DF := cond (BitVec.sle (-55#32) k) (scaled v k) ⟨0x00000000#32, 0x00000000#32⟩

/-- The result from the exponential `v*2^k`. -/
def last (x : W) (v : DF) (k : W) : W :=
  cond (BitVec.sle (-25#32) k) (fadd (near x (square (scaled v k))).hi (near x (square (scaled v k))).lo)
    (asif_mc_scale_df_pow2 (far x v (smallPower v k)) k)

def outcome (x : W) : W := last x (asif_exp_df_scaled ⟨x, 0#32⟩).1 (asif_exp_df_scaled ⟨x, 0#32⟩).2

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_MISH.map fun l => at1 l 0#32

/-- The function of `x`. `o` is the result of the ordinary branch, and `t` that of the tiny one. -/
def body (x t o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) x <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x80000000#32 x) <|
  cond (fle 0x41280000#32 x) x <|
  cond (fle x (fneg 0x42de0000#32)) 0x80000000#32 <|
  cond ((((ASIF_BLOOM1_MISH >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_MISH >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 k)) 1#32)) none) 25 with
      | some r => r
      | none => cond (BitVec.ult (x &&& 0x7fffffff#32) 0x30000000#32) t o)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x30000000#32) t o)

theorem unfolded (x : W) : as_if_mishf_cr x = body x (tiny x) (outcome x) := by
  unfold as_if_mishf_cr body tiny outcome last near square far half farDen smallPower scaled scaleWord slope Sincos.splitOf
  first
  | rfl
  | (cases BitVec.ult (x &&& 0x7fffffff#32) 0x800000#32 <;> rfl)

/-- The first tests fail. -/
theorem of_number {x : W} (h : x.toNat % 2^31 < 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x41280000#32 x = false)
    (lo : fle x (fneg 0x42de0000#32) = false) (soft : x ∉ hardWords) (t o : W) : body x t o =
    cond (decide (x.toNat % 2^31 < 0x30000000)) t o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 k)) 1#32)) none) 25 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 25).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_MISH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, hi, cond_f, lo, cond_f, none, mag_below]
  exact Bool.cond_self _ _

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (t o : W) : body x t o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (t o : W) : body x t o = x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem of_high {x : W} (h : x.toNat % 2^31 < 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x41280000#32 x = true)
    (t o : W) : body x t o = x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, hi, cond_t]

theorem of_low {x : W} (h : x.toNat % 2^31 < 0x7f800000) (h0 : x.toNat % 2^31 ≠ 0) (hi : fle 0x41280000#32 x = false)
    (lo : fle x (fneg 0x42de0000#32) = true) (t o : W) : body x t o = 0x80000000#32 := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, hi, cond_f, lo, cond_t]

/-! Fast versions for the kernel. -/

noncomputable def nearF (x : W) (e : DF) (f : DF → Bool) : Bool :=
  dfAddWordF e 0x40000000#32 fun p => dfMulF e p fun w => dfAddWordF w 0x40000000#32 fun d => dfDivF w d fun q => dfMulWordF q x f

theorem nearF_eq (x : W) (e : DF) (f : DF → Bool) : nearF x e f = f (near x (square e)) := by
  simp only [nearF, dfAddWordF_eq, dfMulF_eq, dfDivF_eq, dfMulWordF_eq]; rfl

noncomputable def farF (x : W) (v e : DF) (f : DF → Bool) : Bool :=
  mulF 0x3f000000#32 e.hi fun a => mulF 0x3f000000#32 e.lo fun b => dfAddWordF ⟨a, b⟩ 0x3f800000#32 fun h => dfMulF v h fun n =>
  mulF a e.hi fun s => dfAddF e ⟨s, 0x00000000#32⟩ fun t => dfAddWordF t 0x3f800000#32 fun d => dfDivF n d fun q => dfMulWordF q x f

theorem farF_eq (x : W) (v e : DF) (f : DF → Bool) : farF x v e f = f (far x v e) := by
  simp only [farF, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq, dfDivF_eq, dfMulWordF_eq]; rfl

noncomputable def scaledF (h l : W) (k : Int) (f : DF → Bool) : Bool :=
  forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b => f ⟨a, b⟩

theorem scaledF_eq (v : DF) (k : W) (f : DF → Bool) : scaledF v.hi v.lo k.toInt f = f (scaled v k) := by
  simp only [scaledF, forceWord_eq, mulF_eq, BitVec.ofInt_toInt]; rfl

noncomputable def lastF (x : W) (k : Int) (h l : W) (f : W → Bool) : Bool :=
  cond (decide (-25 ≤ k)) (scaledF h l k fun e => nearF x e fun r => addF r.hi r.lo f)
    (cond (decide (-55 ≤ k)) (scaledF h l k fun e => farF x ⟨h, l⟩ e fun r => scaleF r.hi r.lo k f)
      (farF x ⟨h, l⟩ ⟨0x00000000#32, 0x00000000#32⟩ fun r => scaleF r.hi r.lo k f))

theorem lastF_sound {x : W} {v : DF} {k : W} {f : W → Bool} (h : lastF x k.toInt v.hi v.lo f = true) :
    f (last x v k) = true := by
  unfold lastF at h
  unfold last smallPower
  rw [show BitVec.sle (-25#32) k = decide (-25 ≤ k.toInt) from rfl, show BitVec.sle (-55#32) k = decide (-55 ≤ k.toInt) from rfl]
  cases c : decide (-25 ≤ k.toInt)
  · rw [c, cond_f] at h
    rw [cond_f]
    cases c : decide (-55 ≤ k.toInt)
    · rw [c, cond_f, farF_eq] at h
      rw [cond_f]
      exact scaleF_sound h
    · rw [c, cond_t, scaledF_eq, farF_eq] at h
      rw [cond_t]
      exact scaleF_sound h
  · rw [c, cond_t, scaledF_eq, nearF_eq, addF_eq] at h
    rw [cond_t]
    exact h

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool :=
  AsIf.Exp.argFast x fun a b => AsIf.Exp.powerFast a b fun m h l => forceInt (m/64) fun k => lastF x k h l f

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  rw [outcomeF, AsIf.Exp.argFast_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, ← e] at ok
  unfold outcome
  rw [AsIf.Exp.core_eq]
  exact lastF_sound ok

/-- The check of a magnitude `f`, for a result with the sign `neg`. -/
noncomputable def ordinaryF (neg : Bool) (x : W) (f : Nat → Bool) : Bool := outcomeF x (signed neg f)

theorem ordinaryF_sound {neg : Bool} {x : W} {f : Nat → Bool} (h : ordinaryF neg x f = true) : signed neg f (outcome x) = true :=
  outcomeF_sound h

/-! The magnitude of the real function, as a maker. -/

/-- `tanh(log(1 + u))` as `u*(2 + u)/(2 + 2*u + u^2)`, relative to the power of 2 in `u = e^x`, for `x < 0`; and as
`(1 + 2*u)/(1 + 2*u + 2*u^2)` with `u = e^-x` otherwise. -/
noncomputable def ratioAt (n d : Nat) : Make := fun R z f =>
  cond (decide (z < 0))
    (Near.exp R n d (argumentAt z) fun U k => decide (k ≤ 0) &&
      Near.hold (Softplus.shift k U) fun u => Near.mul R n u u fun s => Near.mul R n U u fun p =>
      Near.add U U fun t => Near.add t p fun N =>
      Near.add u u fun t => Near.add t s fun t => Near.add (const ((2^101 : Nat) : Int)) t fun D =>
      Near.div R n N D fun q => f q k)
    (Near.exp R n d ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ fun U k => decide (k ≤ 0) &&
      Near.hold (Softplus.shift k U) fun u => Near.mul R n u u fun s =>
      Near.add u u fun t => Near.add (const ((2^100 : Nat) : Int)) t fun N => Near.add s s fun t => Near.add N t fun D =>
      Near.div R n N D fun q => f q 0)

/-- `|x|*tanh(log(1 + e^x))`, for the sign `neg` of `x`. -/
noncomputable def mishAt (neg : Bool) (n d : Nat) : Make := fun R z f =>
  ratioAt n d R z fun S k =>
  Near.mul R n (cond neg ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ (argumentAt z)) S fun F => f F k

end AsIf.Mish
