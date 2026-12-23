import AsIf.MathCore.ErfcfMain

/-! `as_if_normcdff_cr`: its branches. -/

namespace AsIf.Ncdf
open MathCore EFT.Lane Alg Erf Mills
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Grid (value)

variable {x : W} {α : Type}

/-- `a/√2`. -/
def arg (a : W) : DF := asif_df_mul_f (DF.mk 0x3f3504f3#32 0x324fe77a#32) a
/-- `±r/2`. -/
def halve (neg : Bool) (r : DF) : DF :=
  cond neg (DF.mk (fmul (fneg 0x3f000000#32) r.hi) (fmul (fneg 0x3f000000#32) r.lo))
    (DF.mk (fmul 0x3f000000#32 r.hi) (fmul 0x3f000000#32 r.lo))
/-- `1/2 + h`. -/
def around (h : DF) : W :=
  asif_mc_rto_add3 (asif_df_2sum 0x3f000000#32 h.hi).hi (asif_df_2sum 0x3f000000#32 h.hi).lo h.lo

/-- `erf t` for `t < 1/2`. -/
def headErf (t : DF) : DF := asif_df_mul (horner (fun p => asif_df_mul p (asif_df_mul t t)) headT) t

/-- The loop of the C code over row `s` of its table, for a pair. -/
def rowErf (s : W) (u : DF) : DF :=
  loop (fun k p =>
    let i : W := 10#32 - BitVec.ofNat 32 k
    asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI s) i) (at1 (at2 ASIF_ERF_SEG_LO s) i)) (asif_df_mul p u)) 11
    (DF.mk (at1 (at2 ASIF_ERF_SEG_HI s) 11#32) (at1 (at2 ASIF_ERF_SEG_LO s) 11#32))
/-- `erf t` from 1/2 on. -/
def segErf (t : DF) : DF := rowErf (segNo t.hi) (asif_df_add_f t (fneg (at1 ASIF_ERF_SEG_M (segNo t.hi))))

/-- `1/(t+2) - 3/16`. -/
def tailArg (t : DF) : DF :=
  asif_df_add_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_add_f t 0x40000000#32)) (fneg 0x3e400000#32)
/-- `erfcx t`. -/
def tailRatio (t : DF) : DF := asif_df_div (horner (fun p => asif_df_mul p (tailArg t)) tailT) t
/-- `-a^2/2`. -/
def halfSq (a : W) : DF := halve true (asif_df_2prod a a)
def tailProd (a : W) : DF := asif_df_mul (tailRatio (arg a)) (asif_exp_df_scaled (halfSq a)).1
def tailOut (a : W) : W := asif_mc_scale_df_pow2 (tailProd a) ((asif_exp_df_scaled (halfSq a)).2 - 1#32)

/-- The value before the table of hard inputs is consulted. `n` is the sign of the argument, and `a` its magnitude. -/
def main (n : Bool) (a : W) : W :=
  cond (flt (arg a).hi 0x3f000000#32) (around (halve n (headErf (arg a))))
    (cond (!n || flt (arg a).hi 0x3fc00000#32)
      (cond (fle 0x40800000#32 (arg a).hi) 0x3f800000#32 (around (halve n (segErf (arg a))))) (tailOut a))

/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
  let inv_s2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
  let fx : W := ax
  let t : DF := (asif_df_mul_f inv_s2 fx)
  cond (flt t.hi 0x3f000000#32)
      (let t2 : DF := (asif_df_mul t t)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p t2))
          p
        ) 10 p
      let et : DF := (asif_df_mul p t)
      let h_et : DF := (cond (sign != 0) (DF.mk (fmul (fneg 0x3f000000#32) et.hi) (fmul (fneg 0x3f000000#32) et.lo)) (DF.mk (fmul 0x3f000000#32 et.hi) (fmul 0x3f000000#32 et.lo)))
      let s : DF := (asif_df_2sum 0x3f000000#32 h_et.hi)
      (asif_mc_rto_add3 s.hi s.lo h_et.lo))
    <|
  cond ((!(sign != 0)) || (flt t.hi 0x3fc00000#32))
      (cond (fle 0x40800000#32 t.hi)
          (0x3f800000#32)
        <|
      let seg : W := ((toInt (fmul t.hi 0x40000000#32)) - 1#32)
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
      let u : DF := (asif_df_add_f t (fneg (at1 ASIF_ERF_SEG_M seg)))
      let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
      let p := loop (fun k p =>
          let i : W := 10#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul p u))
          p
        ) 11 p
      let h_p : DF := (cond (sign != 0) (DF.mk (fmul (fneg 0x3f000000#32) p.hi) (fmul (fneg 0x3f000000#32) p.lo)) (DF.mk (fmul 0x3f000000#32 p.hi) (fmul 0x3f000000#32 p.lo)))
      let s : DF := (asif_df_2sum 0x3f000000#32 h_p.hi)
      (asif_mc_rto_add3 s.hi s.lo h_p.lo))
    <|
  let tp2 : DF := (asif_df_add_f t 0x40000000#32)
  let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) tp2)
  let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
  let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
  let gp := loop (fun k gp =>
      let i : W := 12#32 - BitVec.ofNat 32 k
      let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
      gp
    ) 13 gp
  let erfcx_v : DF := (asif_df_div gp t)
  let x2 : DF := (asif_df_2prod fx fx)
  let neg_half_x2 : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi) (fmul (fneg 0x3f000000#32) x2.lo))
  let _k : W := 0#32
  let (r2, k) := (asif_exp_df_scaled neg_half_x2)
  let em : DF := r2
  let mag : DF := (asif_df_mul erfcx_v em)
  (asif_mc_scale_df_pow2 mag (k - 1#32))

def bloom (x : W) : Bool :=
  (((ASIF_BLOOM1_NORMCDF >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_NORMCDF >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_NORMCDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_NORMCDF (BitVec.ofNat 32 k)) 1#32)) none) 7

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt flt fle

theorem raw_eq (s a : W) : raw s a = main (s != 0) a := by
  unfold raw main tailOut tailProd halfSq halve arg
  dsimp only
  rw [Bool.cond_true]
  generalize asif_df_mul_f (DF.mk 0x3f3504f3#32 0x324fe77a#32) a = t
  cases flt t.hi 0x3f000000#32 with
  | true =>
    rw [Bool.cond_true, Bool.cond_true, Erf.head_loop]
    cases s != 0 <;> rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases !(s != 0) || flt t.hi 0x3fc00000#32 with
    | true =>
      rw [Bool.cond_true, Bool.cond_true]
      cases fle 0x40800000#32 t.hi with
      | true => rw [Bool.cond_true, Bool.cond_true]
      | false =>
        rw [Bool.cond_false, Bool.cond_false]
        cases s != 0 <;> rfl
    | false =>
      rw [Bool.cond_false, Bool.cond_false, Erfc.tail_loop]
      generalize asif_exp_df_scaled (DF.mk (fmul (fneg 0x3f000000#32) (asif_df_2prod a a).hi)
        (fmul (fneg 0x3f000000#32) (asif_df_2prod a a).lo)) = r
      generalize asif_mc_scale_df_pow2 = f
      rfl

theorem shape (x : W) : as_if_normcdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (BitVec.ult (mag x) 0x32800000#32) 0x3f000000#32
    (cond ((!(sign x != 0)) && fle 0x40c00000#32 x) 0x3f800000#32
    (cond ((sign x != 0) && fle x (fneg 0x41680000#32)) 0x00000000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (sign x != 0) (mag x)) (main (sign x != 0) (mag x)))))) := by
  rw [← raw_eq]
  unfold as_if_normcdff_cr raw
  generalize asif_exp_df_scaled = f
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and])

theorem sign_ne (x : W) : (sign x != 0) = decide (2^31 ≤ x.toNat) := sign_test x

theorem fin (h : x.toNat % 2^31 < 0x7f800000) : finite x := by unfold finite; rwa [F_sign, F_inf]

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_normcdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_half (h : x.toNat % 2^31 < 0x32800000) : as_if_normcdff_cr x = 0x3f000000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_t (by change _ < 0x32800000; omega)]
  rfl

theorem six (s : x.toNat < 2^31) (hi : x.toNat < 0x7f800000) : fle 0x40c00000#32 x = decide (0x40c00000 ≤ x.toNat) := by
  have m : x.toNat % 2^31 = x.toNat := Nat.mod_eq_of_lt s
  have k := fle_iff (a := 0x40c00000#32) (b := x) (by unfold finite; decide +kernel) (fin (by omega))
  rw [val_signed x, ite_eq_right (by omega), m, show val 0x40c00000#32 = (value F.n 0x40c00000 : Int) by decide +kernel, Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

theorem fourteen (s : 2^31 ≤ x.toNat) (hi : x.toNat % 2^31 < 0x7f800000) :
    fle x (fneg 0x41680000#32) = decide (0x41680000 ≤ x.toNat % 2^31) := by
  have k := fle_iff (a := x) (b := fneg 0x41680000#32) (fin hi) (by unfold finite; decide +kernel)
  rw [val_signed x, ite_eq_left s, show val (fneg 0x41680000#32) = -(value F.n 0x41680000 : Int) by decide +kernel, Int.neg_le_neg_iff,
    Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

theorem eq_one (s : x.toNat < 2^31) (lo : 0x40c00000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_normcdff_cr x = 0x3f800000#32 := by
  have e : x.toNat % 2^31 = x.toNat := Nat.mod_eq_of_lt s
  have m := mag_toNat x
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x32800000 ≤ _; omega), sign_ne, decide_eq_false (by omega),
    six s hi, decide_eq_true lo]
  rfl

theorem eq_zero (s : 2^31 ≤ x.toNat) (lo : 0x41680000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_normcdff_cr x = 0#32 := by
  have m := mag_toNat x
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x32800000 ≤ _; omega), sign_ne, decide_eq_true s,
    fourteen s hi, decide_eq_true lo]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_NORMCDF, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_NORMCDF.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 7).all fun i => (ASIF_HARD_NORMCDF.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_NORMCDF (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_NORMCDF (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x32800000 ≤ x.toNat % 2^31) (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41680000)
    (pos : x.toNat < 2^31 → x.toNat < 0x40c00000) :
    (∃ l ∈ ASIF_HARD_NORMCDF, x = at1 l 0#32 ∧ as_if_normcdff_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_NORMCDF.map fun l => at1 l 0#32) ∧ as_if_normcdff_cr x = main (decide (2^31 ≤ x.toNat)) (mag x)) := by
  have m := mag_toNat x
  have top : x.toNat % 2^31 < 0x7f800000 := by
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s; omega
    · have := pos (by omega); omega
  have b1 : ((!(sign x != 0)) && fle 0x40c00000#32 x) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · rw [decide_eq_true s]; rfl
    · have := pos (by omega)
      rw [six (by omega) (by omega), decide_eq_false (show ¬0x40c00000 ≤ x.toNat by omega), Bool.and_false]
  have b2 : ((sign x != 0) && fle x (fneg 0x41680000#32)) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s
      rw [fourteen s top, decide_eq_false (show ¬0x41680000 ≤ x.toNat % 2^31 by omega), Bool.and_false]
    · rw [decide_eq_false s]; rfl
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x32800000 ≤ _; omega), b1, b2, sign_ne]
  conds
  generalize main (decide (2^31 ≤ x.toNat)) (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_NORMCDF.map fun l => at1 l 0#32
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

end AsIf.Ncdf
