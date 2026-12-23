import AsIf.MathCore.NormcdfSide
import AsIf.MathCore.SinpiMain

/-! `as_if_geluf_cr`: its branches. The word of the result carries the sign of the input. -/

namespace AsIf.Gelu
open MathCore EFT.Lane Alg Erf Mills Ncdf
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Grid (value)

variable {x : W} {α : Type}

/-- The input with the sign `neg` and the magnitude `a`. -/
def signed (neg : Bool) (a : W) : W := cond neg (fneg a) a
/-- `(1 ± p)` for `p = erf t`. -/
def factor (neg : Bool) (p : DF) : DF :=
  cond neg (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32) (asif_df_add_f p 0x3f800000#32)
/-- The product with half of the input, added up. -/
def last (r : DF) : W := fadd r.hi r.lo

/-- `a/2*erf(a/√2)` for small `a`. -/
def headDelta (a : W) : DF := asif_df_mul_f (headErf (arg a)) (fmul a 0x3f000000#32)
/-- `h + d`, rounded once. -/
def headAdd (h : W) (d : DF) : W := asif_mc_rto_add3 (asif_df_2sum h d.hi).hi (asif_df_2sum h d.hi).lo d.lo
def segProd (neg : Bool) (a : W) : DF := asif_df_mul_f (factor neg (segErf (arg a))) (fmul (signed neg a) 0x3f000000#32)
/-- `t*erfcx t/√2`. -/
def tailQuot (a : W) : DF :=
  asif_df_mul (DF.mk 0x3f3504f3#32 0x324fe77a#32) (horner (fun p => asif_df_mul p (tailArg (arg a))) tailT)
def tailAll (a : W) : DF := asif_df_mul (tailQuot a) (asif_exp_df_scaled (halfSq a)).1
def negate (r : DF) : DF := DF.mk (fneg r.hi) (fneg r.lo)

/-- The word before the table of hard inputs is consulted. -/
def main (neg : Bool) (a : W) : W :=
  cond (BitVec.ult a 0x3f3504f3#32) (headAdd (fmul (signed neg a) 0x3f000000#32) (headDelta a))
    (cond (!neg || BitVec.ult a 0x4007c5db#32) (last (segProd neg a))
      (asif_mc_scale_df_pow2 (negate (tailAll a)) (asif_exp_df_scaled (halfSq a)).2))

/-- The text of the C function after its table. -/
def raw (x sign ax : W) : W :=
  let inv_s2 : DF := (DF.mk 0x3f3504f3#32 0x324fe77a#32)
  let fx : W := ax
  let z : DF := (asif_df_mul_f inv_s2 fx)
  cond (BitVec.ult ax 0x3f3504f3#32)
      (let z2 : DF := (asif_df_mul z z)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p z2))
          p
        ) 10 p
      let erf_z : DF := (asif_df_mul p z)
      let hx : W := (fmul x 0x3f000000#32)
      let delta : DF := (asif_df_mul_f erf_z (fmul fx 0x3f000000#32))
      let s : DF := (asif_df_2sum hx delta.hi)
      (asif_mc_rto_add3 s.hi s.lo delta.lo))
    <|
  cond ((sign == 0#32) || (BitVec.ult ax 0x4007c5db#32))
      (let seg : W := ((toInt (fmul z.hi 0x40000000#32)) - 1#32)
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
      let u : DF := (asif_df_add_f z (fneg (at1 ASIF_ERF_SEG_M seg)))
      let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
      let p := loop (fun k p =>
          let i : W := 10#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul p u))
          p
        ) 11 p
      let factor : DF := (cond (sign != 0) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32) (asif_df_add_f p 0x3f800000#32))
      let res : DF := (asif_df_mul_f factor (fmul x 0x3f000000#32))
      (fadd res.hi res.lo))
    <|
  let zp2 : DF := (asif_df_add_f z 0x40000000#32)
  let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) zp2)
  let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
  let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
  let gp := loop (fun k gp =>
      let i : W := 12#32 - BitVec.ofNat 32 k
      let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
      gp
    ) 13 gp
  let x2 : DF := (asif_df_2prod fx fx)
  let neg_half_x2 : DF := (DF.mk (fmul (fneg 0x3f000000#32) x2.hi) (fmul (fneg 0x3f000000#32) x2.lo))
  let _k : W := 0#32
  let (r2, k) := (asif_exp_df_scaled neg_half_x2)
  let em : DF := r2
  let mag : DF := (asif_df_mul (asif_df_mul inv_s2 gp) em)
  let signed_val : DF := (DF.mk (fneg mag.hi) (fneg mag.lo))
  (asif_mc_scale_df_pow2 signed_val k)

def bloom (x : W) : Bool :=
  (((ASIF_BLOOM1_GELU >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_GELU >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_GELU (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_GELU (BitVec.ofNat 32 k)) 1#32)) none) 11

/-- Half of a small magnitude. A positive tie goes up, because the function is above `x/2`. -/
def halved (sign ax : W) : W :=
  sign ||| cond (((ax &&& 1#32) != 0#32) && (sign == 0#32)) (ax >>> 1 + 1#32) (ax >>> 1)

theorem neg_code (w : W) : (fneg w).toNat = w.toNat % 2^31 + if 2^31 ≤ w.toNat then 0 else 2^31 := by
  have h := Sincos.flip_toNat w true
  rw [Bool.xor_true] at h
  refine (show (fneg w).toNat = (w ^^^ Sincos.signWord true).toNat from rfl).trans (h.trans ?_)
  by_cases c : 2^31 ≤ w.toNat <;> simp [c]

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt flt fle

theorem signed_mag (x : W) : signed (sign x != 0) (mag x) = x := by
  rw [show (sign x != 0) = decide (2^31 ≤ x.toNat) from sign_test x]
  have m := mag_toNat x
  have lt := x.isLt
  apply BitVec.eq_of_toNat_eq
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, signed, Bool.cond_true, neg_code, ite_eq_right (by omega)]; omega
  · rw [decide_eq_false h, signed, Bool.cond_false, m]; omega

theorem sign_zero (x : W) : (sign x == 0#32) = !(sign x != 0) := by
  change _ = !(!(sign x == 0#32)); rw [Bool.not_not]

theorem raw_eq (x : W) : raw x (sign x) (mag x) = main (sign x != 0) (mag x) := by
  unfold raw main headDelta segProd factor negate tailAll tailQuot halfSq halve arg
  rw [signed_mag, sign_zero]
  dsimp only
  rw [Bool.cond_true]
  generalize (sign x != 0) = n
  generalize asif_df_mul_f (DF.mk 0x3f3504f3#32 0x324fe77a#32) (mag x) = t
  cases BitVec.ult (mag x) 0x3f3504f3#32 with
  | true =>
    rw [Bool.cond_true, Bool.cond_true, Erf.head_loop]
    rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases !n || BitVec.ult (mag x) 0x4007c5db#32 with
    | true =>
      rw [Bool.cond_true, Bool.cond_true]
      cases n <;> rfl
    | false =>
      rw [Bool.cond_false, Bool.cond_false, Erfc.tail_loop]
      generalize asif_exp_df_scaled (DF.mk (fmul (fneg 0x3f000000#32) (asif_df_2prod (mag x) (mag x)).hi)
        (fmul (fneg 0x3f000000#32) (asif_df_2prod (mag x) (mag x)).lo)) = r
      generalize asif_mc_scale_df_pow2 = f
      rfl

theorem shape (x : W) : as_if_geluf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) x
    (cond (mag x == 0x7f800000#32) (cond (sign x != 0) 0x80000000#32 x)
    (cond (fle 0x40b00000#32 x) x
    (cond (fle x (fneg 0x4169999a#32)) 0x80000000#32
    (cond (BitVec.ult (mag x) 0x1000000#32) (halved (sign x) (mag x))
    (cond (BitVec.ult (mag x) 0x33000000#32) (fmul x 0x3f000000#32)
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (sign x != 0) (mag x)) (main (sign x != 0) (mag x))))))))) := by
  rw [← raw_eq]
  unfold as_if_geluf_cr raw
  generalize asif_exp_df_scaled = f
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and])

theorem fin (h : x.toNat % 2^31 < 0x7f800000) : finite x := by unfold finite; rwa [F_sign, F_inf]

theorem mag_ne {c : W} (h : x.toNat % 2^31 ≠ c.toNat) : (mag x == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem high_test (hi : x.toNat % 2^31 < 0x7f800000) :
    fle 0x40b00000#32 x = decide (x.toNat < 2^31 ∧ 0x40b00000 ≤ x.toNat) := by
  have k := fle_iff (a := 0x40b00000#32) (b := x) (by unfold finite; decide +kernel) (fin hi)
  rw [show val 0x40b00000#32 = (value F.n 0x40b00000 : Int) by decide +kernel, val_signed x] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ite_eq_left s]
    have p : 0 < value F.n 0x40b00000 := by decide +kernel
    omega
  · rw [ite_eq_right s, Int.ofNat_le, value_le, Nat.mod_eq_of_lt (by omega)]
    omega

theorem low_test (hi : x.toNat % 2^31 < 0x7f800000) :
    fle x (fneg 0x4169999a#32) = decide (2^31 ≤ x.toNat ∧ 0x4169999a ≤ x.toNat % 2^31) := by
  have k := fle_iff (a := x) (b := fneg 0x4169999a#32) (fin hi) (by unfold finite; decide +kernel)
  rw [show val (fneg 0x4169999a#32) = -(value F.n 0x4169999a : Int) by decide +kernel, val_signed x] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ite_eq_left s, Int.neg_le_neg_iff, Int.ofNat_le, value_le]
    omega
  · rw [ite_eq_right s]
    have p : 0 < value F.n 0x4169999a := by decide +kernel
    omega

theorem sign_ne (x : W) : (sign x != 0) = decide (2^31 ≤ x.toNat) := sign_test x

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_geluf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_geluf_cr x = x := by
  have m : mag x = 0#32 := BitVec.eq_of_toNat_eq (by rw [mag_toNat, h]; rfl)
  rw [shape, m]
  generalize main (sign x != 0) 0#32 = r
  rfl

/-- The tests before the small inputs. -/
theorem shape_low (h0 : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x7f800000) (pos : x.toNat < 2^31 → x.toNat < 0x40b00000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x4169999a) :
    as_if_geluf_cr x = cond (BitVec.ult (mag x) 0x1000000#32) (halved (sign x) (mag x))
      (cond (BitVec.ult (mag x) 0x33000000#32) (fmul x 0x3f000000#32)
      (cond (bloom x) (match lookup x with
        | some r => r
        | none => main (sign x != 0) (mag x)) (main (sign x != 0) (mag x)))) := by
  have m := mag_toNat x
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), mag_ne (by change _ ≠ 0; omega), mag_ne (by change _ ≠ 0x7f800000; omega),
    high_test hi, decide_eq_false (by omega), low_test hi, decide_eq_false (by omega)]
  conds

theorem eq_self (s : x.toNat < 2^31) (lo : 0x40b00000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) : as_if_geluf_cr x = x := by
  have e : x.toNat % 2^31 = x.toNat := Nat.mod_eq_of_lt s
  have m := mag_toNat x
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), mag_ne (by change _ ≠ 0; omega), mag_ne (by change _ ≠ 0x7f800000; omega),
    high_test (by omega), decide_eq_true ⟨s, lo⟩]
  rfl

theorem eq_gone (s : 2^31 ≤ x.toNat) (lo : 0x4169999a ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_geluf_cr x = 0x80000000#32 := by
  have m := mag_toNat x
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), mag_ne (by change _ ≠ 0; omega), mag_ne (by change _ ≠ 0x7f800000; omega),
    high_test hi, decide_eq_false (by omega), low_test hi, decide_eq_true ⟨s, lo⟩]
  rfl

theorem eq_halved (h0 : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000) : as_if_geluf_cr x = halved (sign x) (mag x) := by
  have m := mag_toNat x
  rw [shape_low h0 (by omega) (by omega) (by omega), ult_t (by change _ < 0x1000000; omega)]
  conds

theorem eq_half (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x33000000) :
    as_if_geluf_cr x = fmul x 0x3f000000#32 := by
  have m := mag_toNat x
  rw [shape_low (by omega) (by omega) (by omega) (by omega), ult_f (by change 0x1000000 ≤ _; omega),
    ult_t (by change _ < 0x33000000; omega)]
  conds

theorem lookup_hit : ∀ l ∈ ASIF_HARD_GELU, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_GELU.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 11).all fun i => (ASIF_HARD_GELU.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_GELU (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_GELU (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed word. -/
theorem eq_main (lo : 0x33000000 ≤ x.toNat % 2^31) (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x4169999a)
    (pos : x.toNat < 2^31 → x.toNat < 0x40b00000) :
    (∃ l ∈ ASIF_HARD_GELU, x = at1 l 0#32 ∧ as_if_geluf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_GELU.map fun l => at1 l 0#32) ∧ as_if_geluf_cr x = main (decide (2^31 ≤ x.toNat)) (mag x)) := by
  have m := mag_toNat x
  have top : x.toNat % 2^31 < 0x7f800000 := by
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s; omega
    · have := pos (by omega); omega
  rw [shape_low (by omega) top pos neg, ult_f (by change 0x1000000 ≤ _; omega), ult_f (by change 0x33000000 ≤ _; omega), sign_ne]
  conds
  generalize main (decide (2^31 ≤ x.toNat)) (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_GELU.map fun l => at1 l 0#32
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

end AsIf.Gelu
