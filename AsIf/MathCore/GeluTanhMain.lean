import AsIf.MathCore.SoftplusMain
import AsIf.MathCore.SiluMain

/-! The branches of the C function `as_if_gelu_tanhf_cr`, and `x/(1 + e^(-2*z))`, `z = √(2/π)*(x + 0.044715*x^3)`, as a
maker. -/

namespace AsIf.GeluTanh
open MathCore EFT EFT.Lane Grid Alg Hyp Sigmoid1
open Softplus (scaled)
open Silu (signed halved)

/-- `√(2/π)` as a pair. -/
def root : DF := ⟨0x3f4c422a#32, 0xb2c2bc9b#32⟩

/-- `0.044715` as a pair. -/
def cubic : DF := ⟨0x3d372713#32, 0x30d4801f#32⟩

/-- `√(2/π)*x^2/2`. -/
def halfSquare (x : W) : DF :=
  asif_df_mul root ⟨fmul 0x3f000000#32 (asif_df_2prod x x).hi, fmul 0x3f000000#32 (asif_df_2prod x x).lo⟩

def halfSum (x : W) : DF := asif_df_2sum (fmul 0x3f000000#32 x) (halfSquare x).hi

/-- The result for `|x| < 2^-13`: `x/2 + √(2/π)*x^2/2`, rounded once. -/
def small (x : W) : W := asif_mc_rto_add3 (halfSum x).hi (halfSum x).lo (halfSquare x).lo

/-- `1 + 0.044715*x^2`. -/
def inner (x : W) : DF := asif_df_add_f (asif_df_mul cubic (asif_df_2prod x x)) 0x3f800000#32

def angle (x : W) : DF := asif_df_mul root (asif_df_mul_f (inner x) x)

/-- `-2*z`. -/
def argument (x : W) : DF := ⟨fmul (fneg 0x40000000#32) (angle x).hi, fmul (fneg 0x40000000#32) (angle x).lo⟩

/-- `x/(1 + v*2^k)`. -/
def near (x : W) (v : DF) (k : W) : DF := asif_df_div ⟨x, 0x00000000#32⟩ (asif_df_add_f (scaled v k) 0x3f800000#32)

/-- The result from the exponential `v*2^k`; for a large one the 1 is left out. -/
def last (x : W) (v : DF) (k : W) : W :=
  cond ((x &&& 0x80000000#32 != 0) && BitVec.sle 55#32 k)
    (asif_mc_scale_df_pow2 (asif_df_div ⟨x, 0x00000000#32⟩ v) (-k)) (fadd (near x v k).hi (near x v k).lo)

def outcome (x : W) : W := last x (asif_exp_df_scaled (argument x)).1 (asif_exp_df_scaled (argument x)).2

/-- The inputs in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_GELU_TANH.map fun l => at1 l 0#32

/-- The function of `x`. `s` is the result for `|x| < 2^-13`, and `o` the ordinary one. -/
def body (x s o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) x <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x80000000#32 x) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x1000000#32)
    (cond (!((x &&& 0x80000000#32) != 0)) (((x &&& 0x7fffffff#32) >>> 1) + ((x &&& 0x7fffffff#32) &&& 1#32))
      (0x80000000#32 ||| ((x &&& 0x7fffffff#32) >>> 1))) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32) (fmul 0x3f000000#32 x) <|
  cond ((!((x &&& 0x80000000#32) != 0)) && (fle 0x40e00000#32 x)) x <|
  cond (((x &&& 0x80000000#32) != 0) && (fle x (fneg 0x41400000#32))) 0x80000000#32 <|
  cond (((((at1 ASIF_BLOOM1_GELU_TANH (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_GELU_TANH (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
      1#32) != 0#32)
    (match search (fun k => cond (x == at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 0#32)
        (some (at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 1#32)) none) 52 with
      | some r => r
      | none => cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32) s o)
    (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32) s o)

theorem unfolded (x : W) : as_if_gelu_tanhf_cr x = body x (small x) (outcome x) := by
  unfold as_if_gelu_tanhf_cr body small halfSum halfSquare outcome last near argument angle inner root cubic scaled scaleWord
  rfl

/-- The code for `|x| < 2^-125` is that of `siluf`. -/
theorem halved_eq (x : W) : cond (!((x &&& 0x80000000#32) != 0)) (((x &&& 0x7fffffff#32) >>> 1) + ((x &&& 0x7fffffff#32) &&& 1#32))
    (0x80000000#32 ||| ((x &&& 0x7fffffff#32) >>> 1)) = halved x := by
  have low (a : W) : a &&& 1#32 = 0#32 ∨ a &&& 1#32 = 1#32 := by
    have e : (a &&& 1#32).toNat = a.toNat % 2 := and_low a (k := 1) (m := 1#32) (by decide)
    rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [e, h]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [e, h]; rfl))
  have sg : x &&& 0x80000000#32 = 0#32 ∨ x &&& 0x80000000#32 = 0x80000000#32 := by
    have e := sign_eq x
    have := x.isLt
    rcases Nat.lt_or_ge x.toNat (2^31) with h | h
    · exact .inl (BitVec.eq_of_toNat_eq (by rw [e, Nat.div_eq_of_lt h]; rfl))
    · exact .inr (BitVec.eq_of_toNat_eq (by rw [e, show x.toNat/2^31 = 1 by omega]; rfl))
  unfold halved
  dsimp only
  generalize x &&& 0x7fffffff#32 = a
  rcases sg with s | s <;> rw [s] <;> rcases low a with l | l <;> rw [l]
  · rw [show (0#32 != 0) = false by decide, show (0#32 != 0#32 && (0#32 == 0#32)) = false by decide, Bool.not_false, cond_t, cond_f,
      BitVec.add_zero, BitVec.zero_or]
  · rw [show (0#32 != 0) = false by decide, show (1#32 != 0#32 && (0#32 == 0#32)) = true by decide, Bool.not_false, cond_t, cond_t,
      BitVec.zero_or]
  · rw [show (0x80000000#32 != 0) = true by decide, show (0#32 != 0#32 && (0x80000000#32 == 0#32)) = false by decide, Bool.not_true,
      cond_f, cond_f]
  · rw [show (0x80000000#32 != 0) = true by decide, show (1#32 != 0#32 && (0x80000000#32 == 0#32)) = false by decide, Bool.not_true,
      cond_f, cond_f]

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) (s o : W) : body x s o = fadd x x := by
  rw [body, nan_test, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) (s o : W) : body x s o = x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_true h, cond_t]

theorem of_halved {x : W} (h : x.toNat % 2^31 < 0x1000000) (h0 : x.toNat % 2^31 ≠ 0) (s o : W) : body x s o = halved x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false h0, cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, mag_below, decide_eq_true (by exact h), cond_t, halved_eq]

theorem of_half {x : W} (h0 : 0x1000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x33000000) (s o : W) :
    body x s o = fmul 0x3f000000#32 x := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, mag_below, decide_eq_false (by change ¬ _ < 0x1000000; omega), cond_f, mag_below,
    decide_eq_true (by exact h), cond_t]

/-- The tests on the size pass. -/
theorem of_number {x : W} (h0 : 0x33000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x7f800000) (s o : W) : body x s o =
    cond ((!decide (2^31 ≤ x.toNat)) && (fle 0x40e00000#32 x)) x (cond ((decide (2^31 ≤ x.toNat)) && (fle x (fneg 0x41400000#32)))
      0x80000000#32 <|
      cond (((((at1 ASIF_BLOOM1_GELU_TANH (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
          ((at1 ASIF_BLOOM2_GELU_TANH (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
          1#32) != 0#32)
        (match search (fun k => cond (x == at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 0#32)
            (some (at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 1#32)) none) 52 with
          | some r => r
          | none => cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32) s o)
        (cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39000000#32) s o)) := by
  rw [body, nan_test, decide_eq_false (by omega), cond_f, mag_zero, decide_eq_false (by omega), cond_f, Silu.mag_inf,
    decide_eq_false (by omega), cond_f, mag_below, decide_eq_false (by change ¬ _ < 0x1000000; omega), cond_f, mag_below,
    decide_eq_false (by change ¬ _ < 0x33000000; omega), cond_f, sign_test]

theorem of_high {x : W} (h0 : 0x33000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x7f800000) (pos : x.toNat < 2^31)
    (hi : fle 0x40e00000#32 x = true) (s o : W) : body x s o = x := by
  rw [of_number h0 h, decide_eq_false (by omega), hi]; rfl

theorem of_low {x : W} (h0 : 0x33000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x7f800000) (neg : 2^31 ≤ x.toNat)
    (lo : fle x (fneg 0x41400000#32) = true) (s o : W) : body x s o = 0x80000000#32 := by
  rw [of_number h0 h, decide_eq_true neg, lo]; rfl

/-- The inputs outside the table. -/
theorem of_ordinary {x : W} (h0 : 0x33000000 ≤ x.toNat % 2^31) (h : x.toNat % 2^31 < 0x7f800000)
    (hi : x.toNat < 2^31 → fle 0x40e00000#32 x = false) (lo : 2^31 ≤ x.toNat → fle x (fneg 0x41400000#32) = false)
    (soft : x ∉ hardWords) (s o : W) : body x s o = cond (decide (x.toNat % 2^31 < 0x39000000)) s o := by
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 k)) 1#32)) none) 52 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 52).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_GELU_TANH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  have a : ((!decide (2^31 ≤ x.toNat)) && (fle 0x40e00000#32 x)) = false := by
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c]; rfl
    · rw [hi (by omega), Bool.and_false]
  have b : ((decide (2^31 ≤ x.toNat)) && (fle x (fneg 0x41400000#32))) = false := by
    by_cases c : 2^31 ≤ x.toNat
    · rw [lo c, Bool.and_false]
    · rw [decide_eq_false c]; rfl
  rw [of_number h0 h, a, cond_f, b, cond_f, none, mag_below]
  exact Bool.cond_self _ _

/-! Fast versions for the kernel. -/

noncomputable def smallF (neg : Bool) (x : W) (f : Nat → Bool) : Bool :=
  twoProdF x x fun p => mulF 0x3f000000#32 p.hi fun a => mulF 0x3f000000#32 p.lo fun b => dfMulF root ⟨a, b⟩ fun q =>
  mulF 0x3f000000#32 x fun h => twoSumF h q.hi fun s => rtoF s.hi s.lo q.lo (signed neg f)

theorem smallF_eq (neg : Bool) (x : W) (f : Nat → Bool) : smallF neg x f = signed neg f (small x) := by
  simp only [smallF, twoProdF_eq, mulF_eq, dfMulF_eq, twoSumF_eq, rtoF_eq]
  rfl

noncomputable def lastF (x : W) (k : Int) (h l : W) (f : W → Bool) : Bool :=
  cond ((x &&& 0x80000000#32 != 0) && decide (55 ≤ k))
    (dfDivF ⟨x, 0x00000000#32⟩ ⟨h, l⟩ fun q => scaleF q.hi q.lo (-k) f)
    (forceWord (scaleWord (BitVec.ofInt 32 k)) fun w => mulF h w fun a => mulF l w fun b =>
      dfAddWordF ⟨a, b⟩ 0x3f800000#32 fun d => dfDivF ⟨x, 0x00000000#32⟩ d fun q => addF q.hi q.lo f)

/-- The product of `1/ln 2` and the argument. -/
noncomputable def productF (x : W) (f : DF → Bool) : Bool :=
  twoProdF x x fun p => dfMulF cubic p fun c => dfAddWordF c 0x3f800000#32 fun i => dfMulWordF i x fun m =>
  dfMulF root m fun z => mulF (fneg 0x40000000#32) z.hi fun a => mulF (fneg 0x40000000#32) z.lo fun b =>
  dfMulF ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨a, b⟩ f

theorem productF_eq (x : W) (f : DF → Bool) : productF x f = f (AsIf.Exp.product (argument x)) := by
  simp only [productF, twoProdF_eq, dfMulF_eq, dfAddWordF_eq, dfMulWordF_eq, mulF_eq, ← AsIf.Exp.product_eq]
  rfl

noncomputable def outcomeF (x : W) (f : W → Bool) : Bool :=
  productF x fun t => AsIf.Exp.powerFast t.hi t.lo fun m h l => forceInt (m/64) fun k => lastF x k h l f

theorem lastF_sound {x : W} {v : DF} {k : W} {f : W → Bool} (h : lastF x k.toInt v.hi v.lo f = true) :
    f (last x v k) = true := by
  unfold lastF at h
  unfold last
  rw [show BitVec.sle 55#32 k = decide (55 ≤ k.toInt) from rfl]
  cases c : ((x &&& 0x80000000#32 != 0) && decide (55 ≤ k.toInt))
  · rw [c, cond_f, forceWord_eq, mulF_eq, mulF_eq, dfAddWordF_eq, dfDivF_eq, addF_eq, BitVec.ofInt_toInt] at h
    rw [cond_f]
    exact h
  · rw [c, cond_t, dfDivF_eq] at h
    rw [cond_t]
    exact scaleF_neg h

theorem outcomeF_sound {x : W} {f : W → Bool} (h : outcomeF x f = true) : f (outcome x) = true := by
  rw [outcomeF, productF_eq] at h
  obtain ⟨m, -, e, ok⟩ := AsIf.Exp.powerFast_sound h
  rw [forceInt_eq, ← e] at ok
  unfold outcome
  rw [AsIf.Exp.core_eq]
  exact lastF_sound ok

noncomputable def ordinaryF (neg : Bool) (x : W) (f : Nat → Bool) : Bool := outcomeF x (signed neg f)

theorem ordinaryF_sound {neg : Bool} {x : W} {f : Nat → Bool} (h : ordinaryF neg x f = true) : signed neg f (outcome x) = true :=
  outcomeF_sound h

/-- The check of either branch: `|x| < 2^-13` when `low` is set. -/
noncomputable def branchF (low neg : Bool) (x : W) (f : Nat → Bool) : Bool := cond low (smallF neg x f) (ordinaryF neg x f)

theorem branchF_sound {low neg : Bool} {x : W} {f : Nat → Bool} (h : branchF low neg x f = true) :
    signed neg f (cond low (small x) (outcome x)) = true := by
  cases low
  · exact ordinaryF_sound h
  · rw [branchF, cond_t, smallF_eq] at h; exact h

/-! The magnitude of the real function, as a maker. -/

/-- `2*√(2/π)` in units of `2^-100`, with an error below 1. -/
def rootN : Nat := 2022877684829178931751713263627

/-- `x + 0.044715*x^3` for the argument `m = x`. -/
noncomputable def innerAt (R n : Nat) (a : Near) (f : Near → Bool) : Bool :=
  Near.mul R n a a fun s => Near.mul R n s a fun c =>
  Near.hold ⟨addP a.p (divP 1000000 (scaleP 44715 c.p)), a.e + (c.e + 1 + c.p.length)⟩ f

/-- `1/(1 + e^(-2*z))`, relative to the power of 2 in `e^(2*z)` for `x < 0`. -/
noncomputable def gateAt (n d : Nat) : Make := fun R z f =>
  innerAt R n (argumentAt z) fun w =>
  cond (decide (z < 0))
    (Near.mul R n ⟨[(rootN : Int)], 1⟩ w fun t => Near.exp R n d t fun U k => decide (k ≤ 0) &&
      Near.hold (Softplus.shift k U) fun u => Near.add (const ((2^100 : Nat) : Int)) u fun D => Near.div R n U D fun q => f q k)
    (Near.mul R n ⟨[-(rootN : Int)], 1⟩ w fun t => Near.exp R n d t fun U k => decide (k ≤ 0) &&
      Near.hold (Softplus.shift k U) fun u => Near.add (const ((2^100 : Nat) : Int)) u fun D =>
      Near.div R n (const ((2^100 : Nat) : Int)) D fun q => f q 0)

/-- `|x|/(1 + e^(-2*z))`, for the sign `neg` of `x`. -/
noncomputable def geluAt (neg : Bool) (n d : Nat) : Make := fun R z f =>
  gateAt n d R z fun S k =>
  Near.mul R n (cond neg ⟨[-(z*((2^20 : Nat) : Int)), -((2^100 : Nat) : Int)], 0⟩ (argumentAt z)) S fun F => f F k

end AsIf.GeluTanh
