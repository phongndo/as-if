import AsIf.MathCore.ErffMain
import AsIf.MathCore.ErfcfFit
import AsIf.MathCore.ExpPoints
import AsIf.MathCore.Expm1Eval

/-! `as_if_erfcf_cr`: its branches. -/

namespace AsIf.Erfc
open MathCore EFT.Lane Alg Erf Mills
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W} {α : Type}

/-- `1 - x*P(a^2)`, for `a = |x| < 1/2`. -/
def headProd (x a : W) : DF := asif_df_mul_f (horner (fun p => asif_df_mul p (asif_df_2prod a a)) headT) x
def headOut (x a : W) : W :=
  asif_mc_rto_add3 (asif_df_2sum 0x3f800000#32 (fneg (headProd x a).hi)).hi
    (asif_df_2sum 0x3f800000#32 (fneg (headProd x a).hi)).lo (fneg (headProd x a).lo)

/-- `1 ∓ P(a - c)`. -/
def segPair (neg : Bool) (a : W) : DF :=
  cond neg (asif_df_add_f (segSum (segNo a) a) 0x3f800000#32)
    (asif_df_add_f (DF.mk (fneg (segSum (segNo a) a).hi) (fneg (segSum (segNo a) a).lo)) 0x3f800000#32)

/-- `1/(a+2) - 3/16`. -/
def tailArg (a : W) : DF :=
  asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_2sum a 0x40000000#32)) (fneg 0x3e400000#32)
/-- `erfcx a`. -/
def tailRatio (a : W) : DF :=
  asif_df_div (horner (fun p => asif_df_mul p (tailArg a)) tailT) (DF.mk a 0x00000000#32)
/-- `-a^2`. -/
def minusSq (a : W) : DF := DF.mk (fneg (asif_df_2prod a a).hi) (fneg (asif_df_2prod a a).lo)
def tailProd (a : W) : DF := asif_df_mul (tailRatio a) (asif_exp_df_scaled (minusSq a)).1
def tailOut (a : W) : W := asif_mc_scale_df_pow2 (tailProd a) (asif_exp_df_scaled (minusSq a)).2

/-- The value before the table of hard inputs is consulted. -/
def main (x : W) : W :=
  cond (BitVec.ult (mag x) 0x3f000000#32) (headOut x (mag x))
    (cond ((sign x != 0#32) || BitVec.ult (mag x) 0x3fc00000#32)
      (fadd (segPair (sign x != 0#32) (mag x)).hi (segPair (sign x != 0#32) (mag x)).lo) (tailOut (mag x)))

/-- The text of the C function after its table. -/
def raw (x ax sign : W) : W :=
  let fx : W := ax
  cond (BitVec.ult ax 0x3f000000#32)
      (let x2 : DF := (asif_df_2prod fx fx)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
          p
        ) 10 p
      let erf_x : DF := (asif_df_mul_f p x)
      let neg_erf : DF := (DF.mk (fneg erf_x.hi) (fneg erf_x.lo))
      let s : DF := (asif_df_2sum 0x3f800000#32 neg_erf.hi)
      (asif_mc_rto_add3 s.hi s.lo neg_erf.lo))
    <|
  cond ((sign != 0#32) || (BitVec.ult ax 0x3fc00000#32))
      (let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
      let seg :=
        cond (BitVec.slt seg 0#32)
          (let seg := 0#32
          seg)
          (seg)
      let seg :=
        cond (BitVec.slt 6#32 seg)
          (let seg := 6#32
          seg)
          (seg)
      let u : W := (fsub fx (at1 ASIF_ERF_SEG_M seg))
      let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
      let p := loop (fun k p =>
          let i : W := 10#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
          p
        ) 11 p
      let res : DF := (cond (sign != 0) (asif_df_add_f p 0x3f800000#32) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32))
      (fadd res.hi res.lo))
    <|
  let xp2 : DF := (asif_df_2sum fx 0x40000000#32)
  let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) xp2)
  let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
  let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
  let gp := loop (fun k gp =>
      let i : W := 12#32 - BitVec.ofNat 32 k
      let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
      gp
    ) 13 gp
  let erfcx_v : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
  let x2 : DF := (asif_df_2prod fx fx)
  let neg_x2 : DF := (DF.mk (fneg x2.hi) (fneg x2.lo))
  let (r2, k) := (asif_exp_df_scaled neg_x2)
  let em : DF := r2
  let mag : DF := (asif_df_mul erfcx_v em)
  (asif_mc_scale_df_pow2 mag k)

def bloom (x : W) : Bool :=
  (((ASIF_BLOOM1_ERFC >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ERFC >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_ERFC (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_ERFC (BitVec.ofNat 32 k)) 1#32)) none) 6

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt

theorem tail_loop (q : DF) : loop (fun k p => asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI (12#32 - BitVec.ofNat 32 k))
    (at1 ASIF_ZERFCX_LO (12#32 - BitVec.ofNat 32 k))) (asif_df_mul p q)) 13
    (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32)) = horner (fun p => asif_df_mul p q) tailT := by
  rfl

theorem raw_head {x : W} (h : BitVec.ult (mag x) 0x3f000000#32 = true) : raw x (mag x) (sign x) = headOut x (mag x) := by
  unfold raw headOut headProd
  dsimp only
  rw [h, Bool.cond_true, head_loop]

theorem raw_seg {x : W} (h : BitVec.ult (mag x) 0x3f000000#32 = false)
    (h' : ((sign x != 0#32) || BitVec.ult (mag x) 0x3fc00000#32) = true) : raw x (mag x) (sign x) =
    fadd (segPair (sign x != 0#32) (mag x)).hi (segPair (sign x != 0#32) (mag x)).lo := by
  unfold raw
  dsimp only
  rw [h, Bool.cond_false, h', Bool.cond_true]
  rfl

theorem raw_tail {x : W} (h : BitVec.ult (mag x) 0x3f000000#32 = false)
    (h' : ((sign x != 0#32) || BitVec.ult (mag x) 0x3fc00000#32) = false) : raw x (mag x) (sign x) = tailOut (mag x) := by
  unfold raw
  dsimp only
  rw [h, Bool.cond_false, h', Bool.cond_false, tail_loop]
  unfold tailOut tailProd minusSq
  generalize asif_exp_df_scaled (DF.mk (fneg (asif_df_2prod (mag x) (mag x)).hi) (fneg (asif_df_2prod (mag x) (mag x)).lo)) = r
  generalize asif_mc_scale_df_pow2 = f
  rfl

theorem raw_eq (x : W) : raw x (mag x) (sign x) = main x := by
  unfold main
  cases h : BitVec.ult (mag x) 0x3f000000#32 with
  | true => rw [Bool.cond_true]; exact raw_head h
  | false =>
    rw [Bool.cond_false]
    cases h' : (sign x != 0#32) || BitVec.ult (mag x) 0x3fc00000#32 with
    | true => rw [Bool.cond_true]; exact raw_seg h h'
    | false => rw [Bool.cond_false]; exact raw_tail h h'

theorem shape (x : W) : as_if_erfcf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) 0x3f800000#32
    (cond ((sign x != 0) && BitVec.ule 0x40800000#32 (mag x)) 0x40000000#32
    (cond ((!(sign x != 0)) && BitVec.ule 0x41220000#32 (mag x)) 0x00000000#32
    (cond (BitVec.ult (mag x) 0x32800000#32) 0x3f800000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main x) (main x)))))) := by
  rw [← raw_eq]
  unfold as_if_erfcf_cr raw
  generalize asif_exp_df_scaled = f
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and])


theorem sign_ne (x : W) : (sign x != 0) = decide (2^31 ≤ x.toNat) := sign_test x

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_erfcf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_one (h : x.toNat % 2^31 < 0x32800000) : as_if_erfcf_cr x = 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ule_f (by change _ < 0x40800000; omega),
    ule_f (by change _ < 0x41220000; omega), ult_t (by change _ < 0x32800000; omega), Bool.and_false, Bool.and_false]
  cases mag x == 0#32 <;> rfl

theorem mag_ne (h : x.toNat % 2^31 ≠ 0) : (mag x == 0#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_two (s : 2^31 ≤ x.toNat) (lo : 0x40800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_erfcf_cr x = 0x40000000#32 := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, sign_ne, decide_eq_true s, ule_t (by change 0x40800000 ≤ _; omega)]
  rfl

theorem eq_gone (s : x.toNat < 2^31) (lo : 0x41220000 ≤ x.toNat) (hi : x.toNat ≤ 0x7f800000) :
    as_if_erfcf_cr x = 0#32 := by
  have e : x.toNat % 2^31 = x.toNat := Nat.mod_eq_of_lt s
  have z := mag_ne (x := x) (by omega)
  rw [← e, ← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, sign_ne, decide_eq_false (by omega), Bool.false_and,
    ule_t (by change 0x41220000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ERFC, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_ERFC.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 6).all fun i => (ASIF_HARD_ERFC.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_ERFC (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_ERFC (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x32800000 ≤ x.toNat % 2^31) (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40800000)
    (pos : x.toNat < 2^31 → x.toNat < 0x41220000) :
    (∃ l ∈ ASIF_HARD_ERFC, x = at1 l 0#32 ∧ as_if_erfcf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_ERFC.map fun l => at1 l 0#32) ∧ as_if_erfcf_cr x = main x) := by
  have z := mag_ne (x := x) (by omega)
  have b1 : ((sign x != 0) && BitVec.ule 0x40800000#32 (mag x)) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · rw [ule_f (by change _ < 0x40800000; rw [mag_toNat]; exact neg s), Bool.and_false]
    · rw [decide_eq_false s]; rfl
  have b2 : ((!(sign x != 0)) && BitVec.ule 0x41220000#32 (mag x)) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s]; rfl
    · rw [ule_f (by change _ < 0x41220000; rw [mag_toNat]; have := pos (by omega); omega), Bool.and_false]
  have b3 : x.toNat % 2^31 ≤ 0x7f800000 := by
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s; omega
    · have := pos (by omega); omega
  rw [← mag_toNat] at lo b3
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, b1, b2, ult_f (by change 0x32800000 ≤ _; omega)]
  conds
  generalize main x = r
  by_cases h : x ∈ ASIF_HARD_ERFC.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    conds
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> conds <;> rfl

end AsIf.Erfc
