import AsIf.MathCore.ErfcxMain
import AsIf.MathCore.ErfcfPatch
import AsIf.MathCore.LogerfcLog
import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.AsinhLog

/-! `as_if_logerfcf_cr`: its branches, and a fast form for the kernel. The parts also serve `logndtrf`. -/

namespace AsIf.Logerfc
open MathCore EFT.Lane Alg Erf Mills Erfc Sweep
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Grid (value)
open Erfcx (fracPair levels levelPair fracDen invSpi negPair)

set_option maxRecDepth 10000

variable {x : W} {α : Type}

/-! ### The parts -/

/-- `erf a`. -/
def erfPair (a : W) : DF := cond (flt a 0x3f000000#32) (headSum a) (segSum (segNo a) a)
/-- `erfcx a`. -/
def ratioPair (a : W) : DF := cond (flt a 0x41200000#32) (tailRatio a) (fracPair a)
def word (r : DF) : W := fadd r.hi r.lo
def onePair : DF := DF.mk 0x3f800000#32 0x00000000#32
def ln2Pair : DF := DF.mk 0x3f317218#32 0xb102e308#32
def slopePair : DF := DF.mk 0x3f906ebb#32 0xb37bd649#32

/-- The factor of a small input. -/
def coeffOf (x a : W) : DF := cond (BitVec.ule 0x20000000#32 a) (asif_df_add_f slopePair (fmul 0x3f22f983#32 x)) slopePair
def tinyMag (x a : W) : W := asif_mc_scale_df_pow2 (asif_df_mul_f (coeffOf x a) (Sincos.splitOf a).1) (Sincos.splitOf a).2

/-- `log (1 ± e)` for small and for other values. -/
def nearLog (neg : Bool) (e : DF) : DF := asif_lgamma_log1p_df (cond neg e (negPair e))
def midLog (neg : Bool) (e : DF) : DF := asif_log_df (cond neg (asif_df_add_f e 0x3f800000#32) (asif_df_add onePair (negPair e))) 0#32

/-- `-a^2`. -/
def minusProd (a : W) : DF := asif_df_2prod (fneg a) a
def fallLog (a : W) : DF := asif_df_add (minusProd a) (asif_log_df (ratioPair a) 0#32)
/-- `erfc a/2`. -/
def restPair (a : W) : DF := asif_df_mul_f (asif_df_mul (ratioPair a) (asif_exp_df_scaled (minusProd a)).1)
  (fmul 0x3f000000#32 (((asif_exp_df_scaled (minusProd a)).2 + 127#32) <<< 23))
def riseLog (a : W) : DF := asif_df_add ln2Pair (asif_lgamma_log1p_df (negPair (restPair a)))

/-- The value before the table of hard inputs is consulted. `s` is the sign bit and `a` the magnitude of `x`. -/
def main (s x a : W) : W :=
  cond (BitVec.ult a 0x32800000#32) (tinyMag x a ^^^ (s ^^^ 0x80000000#32))
  (cond (flt a 0x3fc00000#32)
    (cond (flt a 0x3e800000#32) (word (nearLog (s != 0) (erfPair a))) (word (midLog (s != 0) (erfPair a))))
    (cond (s != 0) (word (riseLog a)) (word (fallLog a))))

/-- The text of the C function after its table. -/
def raw (ax sgn x : W) : W :=
  cond (BitVec.ult ax 0x32800000#32)
      (let c1 : DF := (DF.mk 0x3f906ebb#32 0xb37bd649#32)
      let _k_shift : W := default
      let _sx : W := default
      let (sx, k_shift) :=
        cond (BitVec.ult ax 0x800000#32)
          (let lz : W := ((clz ax) - 8#32)
          let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
          let k_shift := ((-126#32) - lz)
          (sx, k_shift))
          (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
          let k_shift := ((ax >>> 23) - 127#32)
          (sx, k_shift))
      let coeff : DF := (cond (BitVec.ule 0x20000000#32 ax) (asif_df_add_f c1 (fmul 0x3f22f983#32 x)) c1)
      let p : DF := (asif_df_mul_f coeff sx)
      let v : W := (asif_mc_scale_df_pow2 p k_shift)
      (v ^^^ (sgn ^^^ 0x80000000#32)))
    <|
  let ln2 : DF := (DF.mk 0x3f317218#32 0xb102e308#32)
  let a : W := ax
  cond (flt a 0x3fc00000#32)
      (let e : DF := (asif_eval_erf_pos_df a)
      cond (!(sgn != 0))
          (cond (flt a 0x3e800000#32)
              (let r : DF := (asif_lgamma_log1p_df (DF.mk (fneg e.hi) (fneg e.lo)))
              (fadd r.hi r.lo))
            <|
          let ec : DF := (asif_df_add (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk (fneg e.hi) (fneg e.lo)))
          let r : DF := (asif_log_df ec 0#32)
          (fadd r.hi r.lo))
        <|
      cond (flt a 0x3e800000#32)
          (let r : DF := (asif_lgamma_log1p_df e)
          (fadd r.hi r.lo))
        <|
      let ec : DF := (asif_df_add_f e 0x3f800000#32)
      let r : DF := (asif_log_df ec 0#32)
      (fadd r.hi r.lo))
    <|
  let ecx : DF := (asif_eval_erfcx_pos_df a)
  cond (!(sgn != 0))
      (let nx2 : DF := (asif_df_2prod (fneg a) a)
      let l_ecx : DF := (asif_log_df ecx 0#32)
      let res : DF := (asif_df_add nx2 l_ecx)
      (fadd res.hi res.lo))
    <|
  let _ek : W := 0#32
  let nx2 : DF := (asif_df_2prod (fneg a) a)
  let (r2, ek) := (asif_exp_df_scaled nx2)
  let exp_nx2 : DF := r2
  let sc : W := ((ek + 127#32) <<< 23)
  let u : DF := (asif_df_mul_f (asif_df_mul ecx exp_nx2) (fmul 0x3f000000#32 sc))
  let res : DF := (asif_df_add ln2 (asif_lgamma_log1p_df (DF.mk (fneg u.hi) (fneg u.lo))))
  (fadd res.hi res.lo)

def bloom (x : W) : Bool :=
  ((((at1 ASIF_BLOOM1_LOGERFC (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_LOGERFC (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_LOGERFC (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_LOGERFC (BitVec.ofNat 32 k)) 1#32)) none) 45

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv ofInt asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f
  asif_df_2prod asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 toInt flt fle asif_log_df asif_lgamma_log1p_df

theorem erf_eq (a : W) : asif_eval_erf_pos_df a = erfPair a := by
  unfold asif_eval_erf_pos_df erfPair
  dsimp only
  cases flt a 0x3f000000#32 with
  | true => rw [Bool.cond_true, Bool.cond_true, head_loop]; rfl
  | false => rw [Bool.cond_false, Bool.cond_false]; rfl

theorem ratio_eq (a : W) : asif_eval_erfcx_pos_df a = ratioPair a := by
  unfold asif_eval_erfcx_pos_df ratioPair
  dsimp only
  cases flt a 0x41200000#32 with
  | true => rw [Bool.cond_true, Bool.cond_true, tail_loop]; rfl
  | false => rw [Bool.cond_false, Bool.cond_false]; rfl

/-- The branches one by one. No step may leave `cond true X Y` against `X` to the kernel. -/
theorem tiny_eq (a s x : W) (h : BitVec.ult a 0x32800000#32 = true) : raw a s x = main s x a := by
  unfold raw main tinyMag coeffOf slopePair Sincos.splitOf
  dsimp only
  rw [h, Bool.cond_true, Bool.cond_true]

theorem head_eq (a s x : W) (h : BitVec.ult a 0x32800000#32 = false) (h' : flt a 0x3fc00000#32 = true) : raw a s x = main s x a := by
  unfold raw main
  dsimp only
  rw [h, h', erf_eq, Bool.cond_false, Bool.cond_false, Bool.cond_true, Bool.cond_true]
  unfold nearLog midLog word negPair onePair
  generalize asif_log_df = g
  generalize asif_lgamma_log1p_df = l
  generalize erfPair a = e
  cases s != 0 with
  | true =>
    rw [Bool.not_true]
    cases flt a 0x3e800000#32 with
    | true => repeat rw [Bool.cond_false]
              repeat rw [Bool.cond_true]
    | false => repeat rw [Bool.cond_false]
               repeat rw [Bool.cond_true]
  | false =>
    rw [Bool.not_false]
    cases flt a 0x3e800000#32 with
    | true => repeat rw [Bool.cond_false]
              repeat rw [Bool.cond_true]
    | false => repeat rw [Bool.cond_false]
               repeat rw [Bool.cond_true]

theorem fall_eq (a s x : W) (h : BitVec.ult a 0x32800000#32 = false) (h' : flt a 0x3fc00000#32 = false) (hs : (s != 0) = false) :
    raw a s x = main s x a := by
  unfold raw main
  dsimp only
  rw [h, h', hs, ratio_eq, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.not_false, Bool.cond_true]
  unfold fallLog minusProd word
  generalize asif_log_df = g
  generalize ratioPair a = q
  rfl

theorem rise_eq (a s x : W) (h : BitVec.ult a 0x32800000#32 = false) (h' : flt a 0x3fc00000#32 = false) (hs : (s != 0) = true) :
    raw a s x = main s x a := by
  unfold raw main
  dsimp only
  rw [h, h', hs, ratio_eq, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.cond_false, Bool.not_true, Bool.cond_false, Bool.cond_true]
  unfold riseLog restPair minusProd word negPair ln2Pair
  generalize asif_exp_df_scaled (asif_df_2prod (fneg a) a) = r
  generalize asif_lgamma_log1p_df = l
  generalize ratioPair a = q
  obtain ⟨v, k⟩ := r
  rfl

theorem raw_eq (a s x : W) : raw a s x = main s x a := by
  cases h : BitVec.ult a 0x32800000#32 with
  | true => exact tiny_eq a s x h
  | false =>
    cases h' : flt a 0x3fc00000#32 with
    | true => exact head_eq a s x h h'
    | false =>
      cases hs : s != 0 with
      | true => exact rise_eq a s x h h' hs
      | false => exact fall_eq a s x h h' hs

theorem shape (x : W) : as_if_logerfcf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) 0x00000000#32
    (cond (mag x == 0x7f800000#32) (cond (sign x != 0) 0x3f317218#32 0xff800000#32)
    (cond ((!(sign x != 0)) && BitVec.ule 0x4b000000#32 (mag x)) (fmaf (fneg x) x (fneg 0x41880000#32))
    (cond ((sign x != 0) && fle x (fneg 0x40a00000#32)) 0x3f317218#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (sign x) x (mag x)) (main (sign x) x (mag x))))))) := by
  rw [← raw_eq]
  unfold as_if_logerfcf_cr raw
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

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_logerfcf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_logerfcf_cr x = 0x00000000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), show mag x = 0#32 from BitVec.eq_of_toNat_eq h]
  rfl

/-- `-5` and below. -/
theorem five (s : 2^31 ≤ x.toNat) (hi : x.toNat % 2^31 < 0x7f800000) :
    fle x (fneg 0x40a00000#32) = decide (0x40a00000 ≤ x.toNat % 2^31) := by
  have k := fle_iff (a := x) (b := fneg 0x40a00000#32) (fin hi) (by unfold finite; decide +kernel)
  rw [val_signed x, ite_eq_left s, show val (fneg 0x40a00000#32) = -(value F.n 0x40a00000 : Int) by decide +kernel, Int.neg_le_neg_iff,
    Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

theorem eq_ln2 (s : 2^31 ≤ x.toNat) (lo : 0x40a00000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_logerfcf_cr x = 0x3f317218#32 := by
  have m := mag_toNat x
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, sign_ne, decide_eq_true s, five s hi, decide_eq_true lo]
  rfl

theorem eq_big (s : x.toNat < 2^31) (lo : 0x4b000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_logerfcf_cr x = fmaf (fneg x) x (fneg 0x41880000#32) := by
  have m := mag_toNat x
  rw [Nat.mod_eq_of_lt s] at m
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, sign_ne, decide_eq_false (show ¬2^31 ≤ x.toNat by omega),
    ule_t (by change 0x4b000000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_LOGERFC, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_LOGERFC.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 45).all fun i => (ASIF_HARD_LOGERFC.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_LOGERFC (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_LOGERFC (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x4b000000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40a00000) :
    (∃ l ∈ ASIF_HARD_LOGERFC, x = at1 l 0#32 ∧ as_if_logerfcf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_LOGERFC.map fun l => at1 l 0#32) ∧ as_if_logerfcf_cr x = main (sign x) x (mag x)) := by
  have m := mag_toNat x
  have z0 : (mag x == 0#32) = false := mag_ne lo
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  have b : ((sign x != 0) && fle x (fneg 0x40a00000#32)) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s
      rw [five s (by omega), decide_eq_false (show ¬0x40a00000 ≤ x.toNat % 2^31 by omega), Bool.and_false]
    · rw [decide_eq_false s]; rfl
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z0, z, ule_f (by change _ < 0x4b000000; omega), Bool.and_false, b]
  conds
  generalize main (sign x) x (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_LOGERFC.map fun l => at1 l 0#32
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

noncomputable def erfF (a : W) (k : DF → Bool) : Bool :=
  cond (flt a 0x3f000000#32) (twoProdF a a fun q => hornerF (fun p k => dfMulF p q k) headT fun p => dfMulWordF p a k)
    (forceNat (segNo a).toNat fun s => Nat.ble s 6 && forceWord (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)) fun c => subF a c fun u =>
      hornerF (fun p k => dfMulWordF p u k) (segT s) k)

theorem erfF_sound {a : W} {k : DF → Bool} (h : erfF a k = true) : k (erfPair a) = true := by
  unfold erfF at h
  unfold erfPair
  cases c : flt a 0x3f000000#32 with
  | true =>
    simp only [c, Bool.cond_true, twoProdF_eq, dfMulWordF_eq,
      hornerF_eq (g := fun p => asif_df_mul p (asif_df_2prod a a)) fun p k => dfMulF_eq p _ k] at h
    exact h
  | false =>
    rw [c, Bool.cond_false, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨s6, h⟩ := h
    rw [Bool.cond_false]
    have e : segNo a = BitVec.ofNat 32 (segNo a).toNat := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt (segNo a).isLt).symm
    generalize (segNo a).toNat = s at *
    rw [e, segSum, row_eq s6]
    simp only [forceWord_eq, subF_eq,
      hornerF_eq (g := fun p => asif_df_mul_f p (fsub a (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)))) fun p k => dfMulWordF_eq p _ k] at h
    exact h

noncomputable def levelsF (z : W) : Nat → W → (W → Bool) → Bool
  | 0, v, f => f v
  | n+1, v, f => forceWord (Erfcx.level z (BitVec.ofNat 32 (n+3)) v) fun v => levelsF z n v f

theorem levelsF_eq (z : W) (f : W → Bool) : levelsF z 6 0x00000000#32 f = f (levels z) := by
  simp only [levelsF, forceWord_eq]
  rfl

noncomputable def levelPairF (z : DF) (h c : W) (v : DF) (k : DF → Bool) : Bool :=
  dfAddWordF v 0x3f800000#32 fun d => dfDivF (DF.mk c 0x00000000#32) d fun d => dfAddF z d fun d =>
  dfDivF (DF.mk h 0x00000000#32) d k

noncomputable def ratioPairF (a : W) (k : DF → Bool) : Bool :=
  cond (flt a 0x41200000#32)
    (twoSumF a 0x40000000#32 fun s => dfDivF (DF.mk 0x3f800000#32 0x00000000#32) s fun w => negF 0x3e400000#32 fun c =>
      dfAddWordF w c fun u => hornerF (fun p k => dfMulF p u k) tailT fun p => dfDivF p (DF.mk a 0x00000000#32) k)
    (twoProdF a a fun z => levelsF z.hi 6 0x00000000#32 fun v =>
      levelPairF z 0x3fc00000#32 0x40000000#32 (DF.mk v 0x00000000#32) fun v => levelPairF z 0x3f000000#32 0x3f800000#32 v fun v =>
      dfAddWordF v 0x3f800000#32 fun v => dfMulWordF v a fun d => dfDivF invSpi d k)

theorem ratioPairF_eq (a : W) (k : DF → Bool) : ratioPairF a k = k (ratioPair a) := by
  unfold ratioPairF ratioPair
  cases flt a 0x41200000#32 with
  | true =>
    simp only [Bool.cond_true, twoSumF_eq, dfDivF_eq, negF_eq, dfAddWordF_eq,
      hornerF_eq (g := fun p => asif_df_mul p (asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32)
        (asif_df_2sum a 0x40000000#32)) (fneg 0x3e400000#32))) fun p k => dfMulF_eq p _ k]
    rfl
  | false =>
    simp only [Bool.cond_false, twoProdF_eq, levelsF_eq, levelPairF, dfAddWordF_eq, dfDivF_eq, dfAddF_eq, dfMulWordF_eq]
    rfl

/-- `asif_lgamma_log1p_df`, for the exponents 0 and -1 of `1 + t`. -/
noncomputable def tableF (y : DF) (f : DF → Bool) : Bool := cond (Nat.beq (y.hi.toNat/2^23) 126)
  (mulF y.hi 0x40000000#32 fun h => mulF y.lo 0x40000000#32 fun l => forceNat (y.hi.toNat%2^23) fun m =>
    Nat.beq h.toNat (127*2^23 + m) && forceNat ((m+2^16)/2^17) fun j => forceWord (ASIF_LOG2_INVC.getD j 0) fun c =>
    dfMulWordF ⟨h, l⟩ c fun z => dfAddWordF z (fneg 0x3f800000#32) fun z => Logcosh.logBodyF z fun p =>
    leadF j 0xbf800000#32 fun s => dfAddF s p f)
  (Logcosh.byTableF y f)

theorem tableF_sound {y : DF} {f : DF → Bool} (h : tableF y f = true) : f (asif_lgamma_log_df_pos y) = true := by
  unfold tableF at h
  cases c : Nat.beq (y.hi.toNat/2^23) 126 with
  | false => rw [c, Bool.cond_false] at h; exact Logcosh.byTableF_sound h
  | true =>
    rw [Nat.beq_eq] at c
    rw [c, show Nat.beq 126 126 = true from rfl, Bool.cond_true, mulF_eq, mulF_eq, forceNat_eq, Bool.and_eq_true, Nat.beq_eq, forceNat_eq,
      forceWord_eq, dfMulWordF_eq, dfAddWordF_eq, Logcosh.logBodyF_eq, leadF_eq, dfAddF_eq] at h
    rw [below_one (m := y.hi.toNat%2^23) (by omega) (Nat.mod_lt _ (by decide)) _ rfl h.1]
    exact h.2

noncomputable def log1pF (t : DF) (f : DF → Bool) : Bool := cond (flt (fabsf t.hi) 0x3c800000#32) (Logcosh.bySeriesF t f)
  (dfAddWordF t 0x3f800000#32 fun y => tableF y f)

theorem log1pF_sound {t : DF} {f : DF → Bool} (h : log1pF t f = true) : f (asif_lgamma_log1p_df t) = true := by
  rw [Logcosh.log_part]
  unfold log1pF at h
  unfold Logcosh.logPart
  cases c : flt (fabsf t.hi) 0x3c800000#32
  · rw [c, cond_f, dfAddWordF_eq] at h
    rw [cond_f]
    exact tableF_sound h
  · rw [c, cond_t, Logcosh.bySeriesF_eq] at h
    rwa [cond_t]

noncomputable def tinyF (x a : W) (k : W → Bool) : Bool :=
  cond (BitVec.ule 0x20000000#32 a) (mulF 0x3f22f983#32 x fun q => dfAddWordF slopePair q fun c =>
    forceWord (Sincos.splitOf a).1 fun s => dfMulWordF c s fun p => Hyp.scaleF p.hi p.lo (Sincos.splitOf a).2.toInt k) false

theorem tinyF_sound {x a : W} {k : W → Bool} (h : tinyF x a k = true) : k (tinyMag x a) = true := by
  unfold tinyF at h
  unfold tinyMag coeffOf
  cases c : BitVec.ule 0x20000000#32 a with
  | false => rw [c, Bool.cond_false] at h; exact absurd h (by decide)
  | true =>
    rw [c, Bool.cond_true, mulF_eq, dfAddWordF_eq, forceWord_eq, dfMulWordF_eq] at h
    rw [Bool.cond_true]
    exact Hyp.scaleF_sound h

noncomputable def fallF (a : W) (k : W → Bool) : Bool := negF a fun m => twoProdF m a fun q => ratioPairF a fun r =>
  Asinh.logF r 0#32 fun l => dfAddF q l fun r => addF r.hi r.lo k

noncomputable def riseF (a : W) (k : W → Bool) : Bool := negF a fun m => twoProdF m a fun q => ratioPairF a fun r =>
  expF q fun n h l => forceWord (fmul 0x3f000000#32 ((BitVec.ofInt 32 n + 127#32) <<< 23)) fun s =>
  dfMulF r ⟨h, l⟩ fun p => dfMulWordF p s fun p => dfNegF p fun p => log1pF p fun l => dfAddF ln2Pair l fun r => addF r.hi r.lo k

/-- The value without its sign. `neg` tells the sign of `x`. -/
noncomputable def mainF (neg : Bool) (a : W) (f : Nat → Bool) : Bool :=
  forceWord (cond neg 0#32 0x80000000#32) fun s =>
  cond (BitVec.ult a 0x32800000#32) (forceWord (a ||| cond neg 0x80000000#32 0#32) fun x => tinyF x a fun y => f y.toNat)
  (cond (flt a 0x3fc00000#32) (erfF a fun e =>
      cond (flt a 0x3e800000#32) (cond neg (log1pF e fun r => addF r.hi r.lo fun y => forceNat (y ^^^ s).toNat f)
          (dfNegF e fun e => log1pF e fun r => addF r.hi r.lo fun y => forceNat (y ^^^ s).toNat f))
        (cond neg (dfAddWordF e 0x3f800000#32 fun e => Asinh.logF e 0#32 fun r => addF r.hi r.lo fun y => forceNat (y ^^^ s).toNat f)
          (dfNegF e fun e => dfAddF onePair e fun e => Asinh.logF e 0#32 fun r => addF r.hi r.lo fun y => forceNat (y ^^^ s).toNat f)))
    (cond neg (riseF a fun y => forceNat (y ^^^ s).toNat f) (fallF a fun y => forceNat (y ^^^ s).toNat f)))

theorem fallF_eq (a : W) (k : W → Bool) : fallF a k = k (word (fallLog a)) := by
  simp only [fallF, negF_eq, twoProdF_eq, ratioPairF_eq, Asinh.logF_eq, dfAddF_eq, addF_eq]
  rfl

theorem riseF_sound {a : W} {k : W → Bool} (h : riseF a k = true) : k (word (riseLog a)) = true := by
  simp only [riseF, negF_eq, twoProdF_eq, ratioPairF_eq] at h
  change expF (minusProd a) _ = true at h
  have h := expF_sound h
  simp only [forceWord_eq, dfMulF_eq, dfMulWordF_eq, dfNegF_eq, BitVec.ofInt_toInt] at h
  have h := log1pF_sound h
  rw [dfAddF_eq, addF_eq] at h
  exact h

theorem flip_twice (y : W) : (y ^^^ (0#32 ^^^ 0x80000000#32)) ^^^ 0x80000000#32 = y := by
  rw [BitVec.zero_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The magnitude of the value. -/
def outcome (neg : Bool) (a : W) : W := main (cond neg 0x80000000#32 0#32) (a ||| cond neg 0x80000000#32 0#32) a ^^^ cond neg 0#32 0x80000000#32

theorem mainF_sound {neg : Bool} {a : W} {f : Nat → Bool} (h : mainF neg a f = true) : f (outcome neg a).toNat = true := by
  have sg : ((cond neg 0x80000000#32 0#32 : W) != 0) = neg := by cases neg <;> decide
  unfold mainF at h
  rw [forceWord_eq] at h
  unfold outcome main
  rw [sg]
  cases c0 : BitVec.ult a 0x32800000#32 with
  | true =>
    rw [c0, Bool.cond_true, forceWord_eq] at h
    have h := tinyF_sound h
    rw [Bool.cond_true]
    have e : (tinyMag (a ||| cond neg 0x80000000#32 0#32) a ^^^ (cond neg 0x80000000#32 0#32 ^^^ 0x80000000#32)) ^^^ cond neg 0#32 0x80000000#32 =
        tinyMag (a ||| cond neg 0x80000000#32 0#32) a := by
      cases neg
      · exact flip_twice _
      · rw [Bool.cond_true, Bool.cond_true, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_zero]
    rw [e]; exact h
  | false =>
    rw [c0, Bool.cond_false] at h
    rw [Bool.cond_false]
    cases c1 : flt a 0x3fc00000#32 with
    | true =>
      rw [c1, Bool.cond_true] at h
      have h := erfF_sound h
      rw [Bool.cond_true]
      cases c2 : flt a 0x3e800000#32 with
      | true =>
        rw [c2, Bool.cond_true] at h
        rw [Bool.cond_true]
        cases neg with
        | true =>
          rw [Bool.cond_true] at h
          have h := log1pF_sound h
          rwa [addF_eq, forceNat_eq] at h
        | false =>
          rw [Bool.cond_false, dfNegF_eq] at h
          have h := log1pF_sound h
          rwa [addF_eq, forceNat_eq] at h
      | false =>
        rw [c2, Bool.cond_false] at h
        rw [Bool.cond_false]
        cases neg with
        | true => rwa [Bool.cond_true, dfAddWordF_eq, Asinh.logF_eq, addF_eq, forceNat_eq] at h
        | false => rwa [Bool.cond_false, dfNegF_eq, dfAddF_eq, Asinh.logF_eq, addF_eq, forceNat_eq] at h
    | false =>
      rw [c1, Bool.cond_false] at h
      rw [Bool.cond_false]
      cases neg with
      | true =>
        rw [Bool.cond_true] at h
        have h := riseF_sound h
        rwa [forceNat_eq] at h
      | false => rwa [Bool.cond_false, fallF_eq, forceNat_eq] at h

end AsIf.Logerfc
