import AsIf.MathCore.ErfcfMain

/-! `as_if_erfcxf_cr`: its branches. -/

namespace AsIf.Erfcx
open MathCore EFT.Lane Alg Erf Mills Erfc
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)
open Grid (value)

variable {x : W} {α : Type}

/-! ### From 10 on -/

/-- `1/√π`. -/
def invSpi : DF := DF.mk 0x3f106ebb#32 0xb2fbd649#32

/-- `1/(√π*m)` for the mantissa `m` of `a`. -/
def lastPair (a : W) : DF := asif_df_div invSpi (DF.mk ((a &&& 0x7fffff#32) ||| 0x3f800000#32) 0x00000000#32)
def lastOut (a : W) : W := asif_mc_scale_df_pow2 (lastPair a) (-((a >>> 23) - 127#32))

/-- One level of the continued fraction, `(k-1/2)/(z + k/(1+v))`. -/
def level (z : W) (k v : W) : W := fdiv (fsub (ofInt k) 0x3f000000#32) (fadd z (fdiv (ofInt k) (fadd 0x3f800000#32 v)))
/-- The levels 8 to 3. -/
def levels (z : W) : W := loop (fun k v => level z (8#32 - BitVec.ofNat 32 k) v) 6 0x00000000#32
/-- The same step on pairs: `h/(z + k/(1+v))`. -/
def levelPair (z : DF) (h k : W) (v : DF) : DF :=
  asif_df_div (DF.mk h 0x00000000#32) (asif_df_add z (asif_df_div (DF.mk k 0x00000000#32) (asif_df_add_f v 0x3f800000#32)))
/-- `x*(1+v)`. -/
def fracDen (a : W) : DF :=
  asif_df_mul_f (asif_df_add_f (levelPair (asif_df_2prod a a) 0x3f000000#32 0x3f800000#32
    (levelPair (asif_df_2prod a a) 0x3fc00000#32 0x40000000#32 (DF.mk (levels (asif_df_2prod a a).hi) 0x00000000#32))) 0x3f800000#32) a
def fracPair (a : W) : DF := asif_df_div invSpi (fracDen a)

/-! ### Below 3/2 -/

/-- `exp(a^2) - 1` near 0. -/
def growthPoly (q : DF) : DF :=
  asif_df_add_f (asif_df_mul q (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32)
    (asif_df_mul q (asif_df_add_f (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (fmul q.hi 0x3d2aaaab#32))))) 0x3f800000#32
def growth (a : W) : DF := asif_df_mul (asif_df_2prod a a) (growthPoly (asif_df_2prod a a))
def negPair (r : DF) : DF := DF.mk (fneg r.hi) (fneg r.lo)
/-- `(1+e)*(1-p) - 1` as `e - p - p*e`. -/
def smallTerm (p e : DF) : DF := asif_df_add (asif_df_add e (negPair p)) (asif_df_mul (negPair p) e)
def onePlus (r : DF) : W := asif_mc_rto_add3 (asif_df_2sum 0x3f800000#32 r.hi).hi (asif_df_2sum 0x3f800000#32 r.hi).lo r.lo
def smallOut (x a : W) : W := onePlus (smallTerm (headProd x a) (growth a))

/-- `erfc x` below 1/2. -/
def headPair (x a : W) : DF := asif_df_add_f (negPair (headProd x a)) 0x3f800000#32
/-- `p*exp(a^2)`. -/
def prodPair (p : DF) (a : W) : DF := asif_df_mul p (asif_exp_df_scaled (asif_df_2prod a a)).1
def prodOut (p : DF) (a : W) : W := asif_mc_scale_df_pow2 (prodPair p a) (asif_exp_df_scaled (asif_df_2prod a a)).2

/-! ### Negative inputs -/

/-- `m - r*2^-(k+1)`. -/
def mirrorPair (r m : DF) (k : W) : DF :=
  asif_df_add m (DF.mk (fmul (fneg r.hi) ((127#32 - (k + 1#32)) <<< 23)) (fmul (fneg r.lo) ((127#32 - (k + 1#32)) <<< 23)))
/-- `2*exp(a^2) - erfcx a`. -/
def mirrorOut (a : W) : W :=
  asif_mc_scale_df_pow2 (mirrorPair (tailRatio a) (asif_exp_df_scaled (asif_df_2prod a a)).1 (asif_exp_df_scaled (asif_df_2prod a a)).2)
    ((asif_exp_df_scaled (asif_df_2prod a a)).2 + 1#32)
def bigOut (a : W) : W :=
  asif_mc_scale_df_pow2 (asif_exp_df_scaled (asif_df_2prod a a)).1 ((asif_exp_df_scaled (asif_df_2prod a a)).2 + 1#32)

/-- The value before the table of hard inputs is consulted. `a` is the magnitude of `x`. -/
def main (neg : Bool) (x a : W) : W :=
  cond (!neg && BitVec.ule 0x41200000#32 a)
    (cond (BitVec.ule 0x4c000000#32 a) (lastOut a) (fadd (fracPair a).hi (fracPair a).lo))
  (cond (!neg && BitVec.ule 0x3fc00000#32 a) (fadd (tailRatio a).hi (tailRatio a).lo)
  (cond (BitVec.ult a 0x3fc00000#32)
    (cond (BitVec.ult a 0x3f000000#32)
      (cond (BitVec.ult a 0x3d800000#32) (smallOut x a) (prodOut (headPair x a) a))
      (prodOut (segPair neg a) a))
  (cond (fle 0x40c00000#32 a) (bigOut a) (mirrorOut a))))

/-- The text of the C function after its table. -/
def raw (x ax sign : W) : W :=
  let fx : W := ax
  cond ((!(sign != 0)) && (BitVec.ule 0x41200000#32 ax))
      (let inv_spi : DF := (DF.mk 0x3f106ebb#32 0xb2fbd649#32)
      cond (BitVec.ule 0x4c000000#32 ax)
          (let ex : W := ((ax >>> 23) - 127#32)
          let mx : W := ((ax &&& 0x7fffff#32) ||| 0x3f800000#32)
          let q : DF := (asif_df_div inv_spi (DF.mk mx 0x00000000#32))
          (asif_mc_scale_df_pow2 q (-ex)))
        <|
      let z : DF := (asif_df_2prod fx fx)
      let zf : W := z.hi
      let vf : W := 0x00000000#32
      let vf := loop (fun k vf =>
          let k : W := 8#32 - BitVec.ofNat 32 k
          let vf := (fdiv (fsub (ofInt k) 0x3f000000#32) (fadd zf (fdiv (ofInt k) (fadd 0x3f800000#32 vf))))
          vf
        ) 6 vf
      let d2 : DF := (asif_df_add z (asif_df_div (DF.mk 0x40000000#32 0x00000000#32) (asif_df_add_f (DF.mk vf 0x00000000#32) 0x3f800000#32)))
      let v2 : DF := (asif_df_div (DF.mk 0x3fc00000#32 0x00000000#32) d2)
      let d1 : DF := (asif_df_add z (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (asif_df_add_f v2 0x3f800000#32)))
      let v1 : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) d1)
      let denom : DF := (asif_df_mul_f (asif_df_add_f v1 0x3f800000#32) fx)
      let q : DF := (asif_df_div inv_spi denom)
      (fadd q.hi q.lo))
    <|
  cond ((!(sign != 0)) && (BitVec.ule 0x3fc00000#32 ax))
      (let xp2 : DF := (asif_df_2sum fx 0x40000000#32)
      let w : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) xp2)
      let u : DF := (asif_df_add_f w (fneg 0x3e400000#32))
      let gp : DF := (DF.mk (at1 ASIF_ZERFCX_HI 13#32) (at1 ASIF_ZERFCX_LO 13#32))
      let gp := loop (fun k gp =>
          let i : W := 12#32 - BitVec.ofNat 32 k
          let gp := (asif_df_add (DF.mk (at1 ASIF_ZERFCX_HI i) (at1 ASIF_ZERFCX_LO i)) (asif_df_mul gp u))
          gp
        ) 13 gp
      let q : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
      (fadd q.hi q.lo))
    <|
  cond (BitVec.ult ax 0x3fc00000#32)
      (let _erfc_x : DF := default
      let next2 := fun erfc_x =>
        let x2 : DF := (asif_df_2prod fx fx)
        let _k : W := 0#32
        let (r3, k) := (asif_exp_df_scaled x2)
        let em : DF := r3
        let prod : DF := (asif_df_mul erfc_x em)
        (asif_mc_scale_df_pow2 prod k)
      cond (BitVec.ult ax 0x3f000000#32)
          (let x2 : DF := (asif_df_2prod fx fx)
          let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
          let p := loop (fun k p =>
              let i : W := 9#32 - BitVec.ofNat 32 k
              let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
              p
            ) 10 p
          let ex_erf : DF := (asif_df_mul_f p x)
          cond (BitVec.ult ax 0x3d800000#32)
              (let c16 : DF := (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32)
              let ep : DF := (asif_df_add (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_mul x2 (asif_df_add_f c16 (fmul x2.hi 0x3d2aaaab#32))))
              let ep := (asif_df_add_f (asif_df_mul x2 ep) 0x3f800000#32)
              let em1 : DF := (asif_df_mul x2 ep)
              let term : DF := (asif_df_add em1 (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)))
              let term := (asif_df_add term (asif_df_mul (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)) em1))
              let s : DF := (asif_df_2sum 0x3f800000#32 term.hi)
              (asif_mc_rto_add3 s.hi s.lo term.lo))
            <|
          let erfc_x := (asif_df_add_f (DF.mk (fneg ex_erf.hi) (fneg ex_erf.lo)) 0x3f800000#32)
          next2 erfc_x)
        <|
      let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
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
      let erfc_x := (cond (sign != 0) (asif_df_add_f p 0x3f800000#32) (asif_df_add_f (DF.mk (fneg p.hi) (fneg p.lo)) 0x3f800000#32))
      next2 erfc_x)
    <|
  let x2 : DF := (asif_df_2prod fx fx)
  let _k : W := 0#32
  let (r4, k) := (asif_exp_df_scaled x2)
  let em : DF := r4
  cond (fle 0x40c00000#32 fx)
      ((asif_mc_scale_df_pow2 em (k + 1#32)))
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
  let erfcx_pos : DF := (asif_df_div gp (DF.mk fx 0x00000000#32))
  let inv_sc : W := ((127#32 - (k + 1#32)) <<< 23)
  let sub : DF := (DF.mk (fmul (fneg erfcx_pos.hi) inv_sc) (fmul (fneg erfcx_pos.lo) inv_sc))
  let res : DF := (asif_df_add em sub)
  (asif_mc_scale_df_pow2 res (k + 1#32))

def bloom (x : W) : Bool :=
  (((ASIF_BLOOM1_ERFCX >>> ((x * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ERFCX >>> ((x * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_ERFCX (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_ERFCX (BitVec.ofNat 32 k)) 1#32)) none) 21

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv ofInt asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f
  asif_df_2prod asif_df_2sum asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_mc_rto_add3 toInt flt fle

theorem raw_eq (x a s : W) : raw x a s = main (s != 0) x a := by
  unfold raw main bigOut mirrorOut prodOut prodPair
  dsimp only
  cases (!(s != 0)) && BitVec.ule 0x41200000#32 a with
  | true =>
    rw [Bool.cond_true, Bool.cond_true]
    cases BitVec.ule 0x4c000000#32 a with
    | true => rw [Bool.cond_true, Bool.cond_true]; unfold lastOut lastPair invSpi; rfl
    | false => rw [Bool.cond_false, Bool.cond_false]; unfold fracPair fracDen levelPair levels level invSpi; rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    generalize asif_exp_df_scaled (asif_df_2prod a a) = r
    generalize asif_mc_scale_df_pow2 = f
    obtain ⟨v, k⟩ := r
    dsimp only
    cases (!(s != 0)) && BitVec.ule 0x3fc00000#32 a with
    | true => rw [Bool.cond_true, Bool.cond_true, tail_loop]; unfold tailRatio tailArg; rfl
    | false =>
      rw [Bool.cond_false, Bool.cond_false]
      cases BitVec.ult a 0x3fc00000#32 with
      | true =>
        rw [Bool.cond_true, Bool.cond_true]
        cases BitVec.ult a 0x3f000000#32 with
        | true =>
          rw [Bool.cond_true, Bool.cond_true, Erf.head_loop]
          cases BitVec.ult a 0x3d800000#32 with
          | true =>
            rw [Bool.cond_true, Bool.cond_true]; unfold smallOut onePlus smallTerm growth growthPoly negPair headProd; rfl
          | false => rw [Bool.cond_false, Bool.cond_false]; unfold headPair negPair headProd; rfl
        | false =>
          rw [Bool.cond_false, Bool.cond_false]
          refine congrArg (fun p => f (asif_df_mul p v) k) ?_
          rfl
      | false =>
        rw [Bool.cond_false, Bool.cond_false]
        cases fle 0x40c00000#32 a with
        | true => rw [Bool.cond_true, Bool.cond_true]
        | false => rw [Bool.cond_false, Bool.cond_false, tail_loop]; unfold mirrorPair tailRatio tailArg; rfl

theorem shape (x : W) : as_if_erfcxf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) (cond (sign x != 0) 0x7f800000#32 0x00000000#32)
    (cond (BitVec.ult (mag x) 0x32800000#32) 0x3f800000#32
    (cond ((sign x != 0) && fle x (fneg 0x41166666#32)) 0x7f800000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (sign x != 0) x (mag x)) (main (sign x != 0) x (mag x)))))) := by
  rw [← raw_eq]
  unfold as_if_erfcxf_cr raw
  generalize asif_exp_df_scaled = f
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic|
  repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and] | rw [Bool.not_true] | rw [Bool.false_and])

theorem sign_ne (x : W) : (sign x != 0) = decide (2^31 ≤ x.toNat) := sign_test x

theorem fin (h : x.toNat % 2^31 < 0x7f800000) : finite x := by unfold finite; rwa [F_sign, F_inf]

theorem mag_ne {c : W} (h : x.toNat % 2^31 ≠ c.toNat) : (mag x == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_erfcxf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_one (h : x.toNat % 2^31 < 0x32800000) : as_if_erfcxf_cr x = 0x3f800000#32 := by
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_t (by change _ < 0x32800000; omega)]
  rfl

theorem nine (s : 2^31 ≤ x.toNat) (hi : x.toNat % 2^31 < 0x7f800000) :
    fle x (fneg 0x41166666#32) = decide (0x41166666 ≤ x.toNat % 2^31) := by
  have k := fle_iff (a := x) (b := fneg 0x41166666#32) (fin hi) (by unfold finite; decide +kernel)
  rw [val_signed x, ite_eq_left s, show val (fneg 0x41166666#32) = -(value F.n 0x41166666 : Int) by decide +kernel, Int.neg_le_neg_iff,
    Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

theorem eq_large (s : 2^31 ≤ x.toNat) (lo : 0x41166666 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_erfcxf_cr x = 0x7f800000#32 := by
  have m := mag_toNat x
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_f (by change 0x32800000 ≤ _; omega), sign_ne, decide_eq_true s,
    nine s hi, decide_eq_true lo]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ERFCX, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_ERFCX.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 21).all fun i => (ASIF_HARD_ERFCX.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_ERFCX (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_ERFCX (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x41166666) :
    (∃ l ∈ ASIF_HARD_ERFCX, x = at1 l 0#32 ∧ as_if_erfcxf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_ERFCX.map fun l => at1 l 0#32) ∧ as_if_erfcxf_cr x = main (decide (2^31 ≤ x.toNat)) x (mag x)) := by
  have m := mag_toNat x
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  have b : ((sign x != 0) && fle x (fneg 0x41166666#32)) = false := by
    rw [sign_ne]
    by_cases s : 2^31 ≤ x.toNat
    · have := neg s
      rw [nine s hi, decide_eq_false (show ¬0x41166666 ≤ x.toNat % 2^31 by omega), Bool.and_false]
    · rw [decide_eq_false s]; rfl
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_f (by change 0x32800000 ≤ _; omega), b, sign_ne]
  conds
  generalize main (decide (2^31 ≤ x.toNat)) x (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_ERFCX.map fun l => at1 l 0#32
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

/-- `main` on its ranges. -/
theorem main_last {a : W} (h : 0x4c000000 ≤ a.toNat) : main false x a = lastOut a := by
  unfold main
  rw [ule_t (by change 0x41200000 ≤ _; omega), ule_t (by change 0x4c000000 ≤ _; omega)]; conds
theorem main_frac {a : W} (h : 0x41200000 ≤ a.toNat) (h' : a.toNat < 0x4c000000) :
    main false x a = fadd (fracPair a).hi (fracPair a).lo := by
  unfold main
  rw [ule_t (by change 0x41200000 ≤ _; omega), ule_f (by change _ < 0x4c000000; omega)]; conds
theorem main_ratio {a : W} (h : 0x3fc00000 ≤ a.toNat) (h' : a.toNat < 0x41200000) :
    main false x a = fadd (tailRatio a).hi (tailRatio a).lo := by
  unfold main
  rw [ule_f (by change _ < 0x41200000; omega)]; conds
  rw [ule_t (by change 0x3fc00000 ≤ _; omega)]; conds
theorem main_low {neg : Bool} {a : W} (h : a.toNat < 0x3fc00000) : main neg x a =
    cond (BitVec.ult a 0x3f000000#32) (cond (BitVec.ult a 0x3d800000#32) (smallOut x a) (prodOut (headPair x a) a))
      (prodOut (segPair neg a) a) := by
  unfold main
  rw [ule_f (by change _ < 0x41200000; omega)]
  cases neg
  · conds
    rw [ule_f (by change _ < 0x3fc00000; omega)]; conds
    rw [ult_t (by change _ < 0x3fc00000; omega)]; conds
  · conds
    rw [ult_t (by change _ < 0x3fc00000; omega)]; conds
theorem main_small {neg : Bool} {a : W} (h : a.toNat < 0x3d800000) : main neg x a = smallOut x a := by
  rw [main_low (by omega), ult_t (by change _ < 0x3f000000; omega), ult_t (by change _ < 0x3d800000; omega)]; conds
theorem main_head {neg : Bool} {a : W} (h : 0x3d800000 ≤ a.toNat) (h' : a.toNat < 0x3f000000) :
    main neg x a = prodOut (headPair x a) a := by
  rw [main_low (by omega), ult_t (by change _ < 0x3f000000; omega), ult_f (by change 0x3d800000 ≤ _; omega)]; conds
theorem main_seg {neg : Bool} {a : W} (h : 0x3f000000 ≤ a.toNat) (h' : a.toNat < 0x3fc00000) :
    main neg x a = prodOut (segPair neg a) a := by
  rw [main_low (by omega), ult_f (by change 0x3f000000 ≤ _; omega)]; conds

theorem six {a : W} (h : a.toNat < 0x7f800000) : fle 0x40c00000#32 a = decide (0x40c00000 ≤ a.toNat) := by
  have m : a.toNat % 2^31 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have k := fle_iff (a := 0x40c00000#32) (b := a) (by unfold finite; decide +kernel) (fin (by omega))
  rw [val_signed a, ite_eq_right (by omega), m, show val 0x40c00000#32 = (value F.n 0x40c00000 : Int) by decide +kernel, Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]
theorem main_big {a : W} (h : 0x40c00000 ≤ a.toNat) (h' : a.toNat < 0x7f800000) : main true x a = bigOut a := by
  unfold main
  rw [ult_f (by change 0x3fc00000 ≤ _; omega), six h', decide_eq_true h]; conds
theorem main_mirror {a : W} (h : 0x3fc00000 ≤ a.toNat) (h' : a.toNat < 0x40c00000) : main true x a = mirrorOut a := by
  unfold main
  rw [ult_f (by change 0x3fc00000 ≤ _; omega), six (by omega), decide_eq_false (by omega)]; conds

end AsIf.Erfcx
