import AsIf.MathCore.LogerfcMain
import AsIf.MathCore.NormcdfMain

/-! `as_if_logndtrf_cr`: its branches, and a fast form for the kernel. -/

namespace AsIf.Logndtr
open MathCore EFT.Lane Alg Erf Mills Erfc Sweep Logerfc
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Erfcx (negPair)
open Ncdf (arg)
open Grid (value)

set_option maxRecDepth 10000

variable {x : W} {α : Type}

/-! ### The parts. `a` is the magnitude of the input, and `arg a` is `a/√2`. -/

/-- `-a^2/2`. -/
def sqProd (a : W) : DF := asif_df_2prod (fmul (fneg 0x3f000000#32) a) a
/-- The part of `erf` from the low word of the argument. -/
def corr (a : W) : W := fmul (fmul 0x3f906eba#32 (asif_mc_scale_df_pow2 (asif_exp_df_scaled (sqProd a)).1 (asif_exp_df_scaled (sqProd a)).2)) (arg a).lo
def erfSum (a : W) : DF := asif_df_add_f (erfPair (arg a).hi) (corr a)
/-- The probability below -/
def probPair (neg : Bool) (a : W) : DF :=
  asif_df_mul_f (cond neg (asif_df_add onePair (negPair (erfSum a))) (asif_df_add_f (erfSum a) 0x3f800000#32)) 0x3f000000#32
def midLog (neg : Bool) (a : W) : DF := asif_log_df (probPair neg a) 0#32

/-- The part of `erfcx` from the low word of the argument. -/
def slip (a : W) : W := fmul (fmaf (fmul 0x40000000#32 (arg a).hi) (ratioPair (arg a).hi).hi (fneg 0x3f906eba#32)) (arg a).lo
def ratioSum (a : W) : DF := asif_df_add_f (ratioPair (arg a).hi) (slip a)
def lossLn2 : DF := DF.mk 0xbf317218#32 0x3102e308#32
def fallLog (a : W) : DF := asif_df_add (sqProd a) (asif_df_add lossLn2 (asif_log_df (ratioSum a) 0#32))
/-- The tail without its power of two. -/
def restPair (a : W) : DF := asif_df_mul_f (asif_df_mul (ratioSum a) (asif_exp_df_scaled (sqProd a)).1) 0x3f000000#32
def goneOut (a : W) : W := asif_mc_scale_df_pow2 (negPair (restPair a)) (asif_exp_df_scaled (sqProd a)).2
def lossPair (a : W) : DF := DF.mk (fmul (restPair a).hi (((asif_exp_df_scaled (sqProd a)).2 + 127#32) <<< 23))
  (fmul (restPair a).lo (((asif_exp_df_scaled (sqProd a)).2 + 127#32) <<< 23))
def lossLog (a : W) : DF := asif_lgamma_log1p_df (negPair (lossPair a))

/-- The value before the table of hard inputs is consulted. -/
def main (neg : Bool) (x a : W) : W :=
  cond (flt a 0x400ccccd#32) (word (midLog neg a))
    (cond neg (word (fallLog a)) (cond (fle 0x40f00000#32 x) (goneOut a) (word (lossLog a))))

/-- The text of the C function after its table. -/
def raw (sgn x : W) : W :=
  let inv_sq2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
  let two_over_sqrtpi : DF := (DF.mk 0x3f906eba#32 0x3282265e#32)
  let neg_ln2 : DF := (DF.mk 0xbf317218#32 0x3102e308#32)
  let a : W := (fabsf x)
  cond (flt a 0x400ccccd#32)
      (let z : DF := (asif_df_mul_f inv_sq2 a)
      let e0 : DF := (asif_eval_erf_pos_df z.hi)
      let _ek : W := 0#32
      let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
      let (r2, ek) := (asif_exp_df_scaled nz2)
      let exp_nz2 : DF := r2
      let exp_f : W := (asif_mc_scale_df_pow2 exp_nz2 ek)
      let corr : W := (fmul (fmul two_over_sqrtpi.hi exp_f) z.lo)
      let erf_z : DF := (asif_df_add_f e0 corr)
      cond (!(sgn != 0))
          (let p : DF := (asif_df_mul_f (asif_df_add_f erf_z 0x3f800000#32) 0x3f000000#32)
          let r : DF := (asif_log_df p 0#32)
          (fadd r.hi r.lo))
        <|
      let p : DF := (asif_df_mul_f (asif_df_add (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (fneg erf_z.hi) (fneg erf_z.lo))) 0x3f000000#32)
      let r : DF := (asif_log_df p 0#32)
      (fadd r.hi r.lo))
    <|
  let z : DF := (asif_df_mul_f inv_sq2 a)
  let ecx0 : DF := (asif_eval_erfcx_pos_df z.hi)
  let d_ecx : W := (fmul (fmaf (fmul 0x40000000#32 z.hi) ecx0.hi (fneg two_over_sqrtpi.hi)) z.lo)
  let ecx : DF := (asif_df_add_f ecx0 d_ecx)
  cond (sgn != 0)
      (let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
      let l_ecx : DF := (asif_log_df ecx 0#32)
      let res : DF := (asif_df_add nz2 (asif_df_add neg_ln2 l_ecx))
      (fadd res.hi res.lo))
    <|
  let _ek : W := 0#32
  let nz2 : DF := (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a)
  let (r3, ek) := (asif_exp_df_scaled nz2)
  let exp_nz2 : DF := r3
  let u : DF := (asif_df_mul_f (asif_df_mul ecx exp_nz2) 0x3f000000#32)
  cond (fle 0x40f00000#32 x)
      (let neg_u : DF := (DF.mk (fneg u.hi) (fneg u.lo))
      (asif_mc_scale_df_pow2 neg_u ek))
    <|
  let sc : W := ((ek + 127#32) <<< 23)
  let us : DF := (DF.mk (fmul u.hi sc) (fmul u.lo sc))
  let res : DF := (asif_lgamma_log1p_df (DF.mk (fneg us.hi) (fneg us.lo)))
  (fadd res.hi res.lo)

def bloom (x : W) : Bool :=
  ((((at1 ASIF_BLOOM1_LOGNDTR (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_LOGNDTR (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGNDTR (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_LOGNDTR (BitVec.ofNat 32 k)) 1#32)) none) 32

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv ofInt asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f
  asif_df_2prod asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 toInt flt fle asif_log_df asif_lgamma_log1p_df

theorem raw_eq (s x : W) : raw s x = main (s != 0) x (mag x) := by
  unfold raw main midLog fallLog lossLog goneOut probPair ratioSum erfSum slip corr lossPair restPair sqProd arg word
  rw [show fabsf x = mag x from rfl]
  dsimp only
  rw [erf_eq, ratio_eq]
  generalize mag x = a
  generalize asif_exp_df_scaled (asif_df_2prod (fmul (fneg 0x3f000000#32) a) a) = r
  generalize asif_mc_scale_df_pow2 = f
  generalize asif_log_df = g
  generalize asif_lgamma_log1p_df = l
  obtain ⟨v, k⟩ := r
  dsimp only
  cases flt a 0x400ccccd#32 with
  | true =>
    rw [Bool.cond_true, Bool.cond_true]
    cases s != 0 <;> rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases s != 0 with
    | true => rw [Bool.cond_true, Bool.cond_true]; rfl
    | false =>
      rw [Bool.cond_false, Bool.cond_false]
      cases fle 0x40f00000#32 x <;> rfl

theorem shape (x : W) : as_if_logndtrf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) 0xbf317218#32
    (cond (mag x == 0x7f800000#32) (cond (sign x != 0) 0xff800000#32 0x80000000#32)
    (cond ((!(sign x != 0)) && fle 0x4164cccd#32 x) 0x80000000#32
    (cond ((sign x != 0) && BitVec.ule 0x4b000000#32 (mag x)) (fmaf (fmul (fneg 0x3f000000#32) x) x (fneg 0x41880000#32))
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (sign x != 0) x (mag x)) (main (sign x != 0) x (mag x))))))) := by
  rw [← raw_eq]
  unfold as_if_logndtrf_cr raw
  generalize asif_exp_df_scaled = f
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and])

theorem sign_ne (x : W) : (sign x != 0) = decide (2^31 ≤ x.toNat) := sign_test x

theorem fin (h : x.toNat % 2^31 < 0x7f800000) : finite x := by unfold finite; rwa [F_sign, F_inf]

theorem mag_ne {c : W} (h : x.toNat % 2^31 ≠ c.toNat) : (mag x == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_logndtrf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_logndtrf_cr x = 0xbf317218#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), show mag x = 0#32 from BitVec.eq_of_toNat_eq h]
  rfl

/-- The comparison with a positive constant is a comparison of words. -/
theorem fle_code {c : W} (hc : c.toNat < 0x7f800000) (s : x.toNat < 2^31) (hi : x.toNat < 0x7f800000) : fle c x = decide (c.toNat ≤ x.toNat) := by
  have k := fle_iff (a := c) (b := x) (fin (by omega)) (fin (by omega))
  rw [val_signed x, val_signed c, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt s, Nat.mod_eq_of_lt (show c.toNat < 2^31 by omega),
    Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

theorem eq_gone (s : x.toNat < 2^31) (lo : 0x4164cccd ≤ x.toNat) (hi : x.toNat < 0x7f800000) : as_if_logndtrf_cr x = 0x80000000#32 := by
  have m := mag_toNat x
  rw [Nat.mod_eq_of_lt s] at m
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, sign_ne, decide_eq_false (show ¬2^31 ≤ x.toNat by omega),
    fle_code (by decide) s hi, decide_eq_true (show (0x4164cccd#32 : W).toNat ≤ x.toNat from lo)]
  rfl

theorem eq_big (s : 2^31 ≤ x.toNat) (lo : 0x4b000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_logndtrf_cr x = fmaf (fmul (fneg 0x3f000000#32) x) x (fneg 0x41880000#32) := by
  have m := mag_toNat x
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, sign_ne, decide_eq_true s, ule_t (by change 0x4b000000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_LOGNDTR, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_LOGNDTR.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 32).all fun i => (ASIF_HARD_LOGNDTR.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_LOGNDTR (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_LOGNDTR (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x4b000000) (pos : x.toNat < 2^31 → x.toNat < 0x4164cccd) :
    (∃ l ∈ ASIF_HARD_LOGNDTR, x = at1 l 0#32 ∧ as_if_logndtrf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_LOGNDTR.map fun l => at1 l 0#32) ∧ as_if_logndtrf_cr x = main (decide (2^31 ≤ x.toNat)) x (mag x)) := by
  have m := mag_toNat x
  have z0 : (mag x == 0#32) = false := mag_ne lo
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  have b : ((!(sign x != 0)) && fle 0x4164cccd#32 x) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s]; rfl
    · have := pos (by omega)
      rw [fle_code (by decide) (by omega) (by omega), decide_eq_false (show ¬(0x4164cccd#32 : W).toNat ≤ x.toNat by change ¬0x4164cccd ≤ _; omega),
        Bool.and_false]
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, ule_f (by change _ < 0x4b000000; omega), Bool.and_false, b, sign_ne]
  conds
  generalize main (decide (2^31 ≤ x.toNat)) x (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_LOGNDTR.map fun l => at1 l 0#32
  · left
    obtain ⟨l, hl, e⟩ := List.mem_map.mp hx
    obtain ⟨b, k⟩ := lookup_hit l hl
    refine ⟨l, hl, e.symm, ?_⟩
    rw [← e, b, k]
    conds <;> rfl
  · right
    refine ⟨hx, ?_⟩
    rw [lookup_miss hx]
    cases bloom x <;> conds <;> rfl

/-! ### The fast form for the kernel -/

/-- `erfcx` of the argument, with the correction. -/
noncomputable def ratioF (z : DF) (k : DF → Bool) : Bool :=
  ratioPairF z.hi fun r => mulF 0x40000000#32 z.hi fun t => fmaF t r.hi (fneg 0x3f906eba#32) fun t => mulF t z.lo fun d => dfAddWordF r d k

theorem ratioF_eq (a : W) (k : DF → Bool) : ratioF (arg a) k = k (ratioSum a) := by
  simp only [ratioF, ratioPairF_eq, mulF_eq, fmaF_eq, dfAddWordF_eq]
  rfl

noncomputable def out (f : Nat → Bool) (y : W) : Bool := forceNat (y ^^^ 0x80000000#32).toNat f

noncomputable def midF (neg : Bool) (a : W) (f : Nat → Bool) : Bool :=
  dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun z => mulF (fneg 0x3f000000#32) a fun h => twoProdF h a fun q =>
  expF q fun n h l => Hyp.scaleF h l n fun t => mulF 0x3f906eba#32 t fun t => mulF t z.lo fun c => erfF z.hi fun e => dfAddWordF e c fun e =>
  cond neg
    (dfNegF e fun e => dfAddF onePair e fun p => dfMulWordF p 0x3f000000#32 fun p => Asinh.logF p 0#32 fun r => addF r.hi r.lo (out f))
    (dfAddWordF e 0x3f800000#32 fun p => dfMulWordF p 0x3f000000#32 fun p => Asinh.logF p 0#32 fun r => addF r.hi r.lo (out f))

theorem midF_sound {neg : Bool} {a : W} {f : Nat → Bool} (h : midF neg a f = true) : f (word (midLog neg a) ^^^ 0x80000000#32).toNat = true := by
  unfold midF at h
  rw [dfMulWordF_eq, mulF_eq, twoProdF_eq] at h
  change expF (sqProd a) _ = true at h
  have h := Hyp.scaleF_sound (expF_sound h)
  rw [mulF_eq, mulF_eq] at h
  have h := erfF_sound h
  rw [dfAddWordF_eq] at h
  change cond neg (dfNegF (erfSum a) _) (dfAddWordF (erfSum a) _ _) = true at h
  unfold midLog probPair word
  cases neg with
  | true => rw [Bool.cond_true, dfNegF_eq, dfAddF_eq, dfMulWordF_eq, Asinh.logF_eq, addF_eq, out, forceNat_eq] at h; exact h
  | false => rw [Bool.cond_false, dfAddWordF_eq, dfMulWordF_eq, Asinh.logF_eq, addF_eq, out, forceNat_eq] at h; exact h

noncomputable def fallF (a : W) (f : Nat → Bool) : Bool :=
  dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun z => mulF (fneg 0x3f000000#32) a fun h => twoProdF h a fun q =>
  ratioF z fun e => Asinh.logF e 0#32 fun g => dfAddF lossLn2 g fun g => dfAddF q g fun r => addF r.hi r.lo (out f)

theorem fallF_eq (a : W) (f : Nat → Bool) : fallF a f = f (word (fallLog a) ^^^ 0x80000000#32).toNat := by
  unfold fallF
  rw [dfMulWordF_eq]
  change (mulF _ _ fun h => twoProdF h a fun q => ratioF (arg a) _) = _
  simp only [mulF_eq, twoProdF_eq, ratioF_eq, Asinh.logF_eq, dfAddF_eq, addF_eq, out, forceNat_eq]
  rfl

/-- The tail for positive inputs. From 7.5 on it is the result. -/
noncomputable def lossF (a : W) (f : Nat → Bool) : Bool :=
  dfMulWordF (DF.mk 0x3f3504f3#32 0x324fe77a#32) a fun z => mulF (fneg 0x3f000000#32) a fun h => twoProdF h a fun q =>
  ratioF z fun e => expF q fun n h l => dfMulF e ⟨h, l⟩ fun u => dfMulWordF u 0x3f000000#32 fun u =>
  cond (fle 0x40f00000#32 a) (dfNegF u fun u => Hyp.scaleF u.hi u.lo n (out f))
    (forceWord ((BitVec.ofInt 32 n + 127#32) <<< 23) fun s => mulF u.hi s fun h => mulF u.lo s fun l => dfNegF ⟨h, l⟩ fun p =>
      log1pF p fun r => addF r.hi r.lo (out f))

theorem lossF_sound {a : W} {f : Nat → Bool} (h : lossF a f = true) :
    f (cond (fle 0x40f00000#32 a) (goneOut a) (word (lossLog a)) ^^^ 0x80000000#32).toNat = true := by
  unfold lossF at h
  rw [dfMulWordF_eq, mulF_eq, twoProdF_eq] at h
  change ratioF (arg a) _ = true at h
  rw [ratioF_eq] at h
  change expF (sqProd a) _ = true at h
  have h := expF_sound h
  rw [dfMulF_eq, dfMulWordF_eq] at h
  change cond (fle 0x40f00000#32 a) (dfNegF (restPair a) _) _ = true at h
  cases c : fle 0x40f00000#32 a with
  | true =>
    rw [c, Bool.cond_true, dfNegF_eq] at h
    have h := Hyp.scaleF_sound h
    rw [out, forceNat_eq] at h
    exact h
  | false =>
    rw [c, Bool.cond_false, forceWord_eq, mulF_eq, mulF_eq, dfNegF_eq, BitVec.ofInt_toInt] at h
    have h := log1pF_sound h
    rw [addF_eq, out, forceNat_eq] at h
    exact h

/-- The magnitude of the value. The results are not positive. -/
def outcome (neg : Bool) (a : W) : W := main neg (a ||| cond neg 0x80000000#32 0#32) a ^^^ 0x80000000#32

noncomputable def mainF (neg : Bool) (a : W) (f : Nat → Bool) : Bool :=
  cond (flt a 0x400ccccd#32) (midF neg a f) (cond neg (fallF a f) (lossF a f))

theorem mainF_sound {neg : Bool} {a : W} {f : Nat → Bool} (h : mainF neg a f = true) : f (outcome neg a).toNat = true := by
  unfold mainF at h
  unfold outcome main
  cases c : flt a 0x400ccccd#32 with
  | true => rw [c, Bool.cond_true] at h; rw [Bool.cond_true]; exact midF_sound h
  | false =>
    rw [c, Bool.cond_false] at h
    rw [Bool.cond_false]
    cases neg with
    | true => rw [Bool.cond_true, fallF_eq] at h; rw [Bool.cond_true]; exact h
    | false =>
      rw [Bool.cond_false] at h
      have h := lossF_sound h
      rw [Bool.cond_false, Bool.cond_false, BitVec.or_zero]
      exact h

end AsIf.Logndtr
