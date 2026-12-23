import AsIf.MathCore.BesselJNear

/-! `as_if_j0f_cr`: its branches. -/

namespace AsIf.J0
open MathCore EFT.Lane Alg Erf BesselI BesselJ
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-! ### The tables below 8 -/

def T0 : List DF := pairs ASIF_J0_S0_HI ASIF_J0_S0_LO
def T1 : List DF := pairs ASIF_J0_S1_HI ASIF_J0_S1_LO
def T2 : List DF := pairs ASIF_J0_S2_HI ASIF_J0_S2_LO

theorem eval0 : asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 = evalJ T0 := funext fun _ => rfl
theorem eval1 : asif_bessel_eval_df_poly ASIF_J0_S1_HI ASIF_J0_S1_LO 16#32 = evalJ T1 := funext fun _ => rfl
theorem eval2 : asif_bessel_eval_df_poly ASIF_J0_S2_HI ASIF_J0_S2_LO 20#32 = evalJ T2 := funext fun _ => rfl

/-- The unrounded result of the segment `s` below 8. -/
def part (s : Nat) (a : W) : DF :=
  match s with
  | 0 => evenOf T0 a
  | 1 => zeroOf T1 0x4019e8a9#32 0x33e971b4#32 0xa507a9cf#32 a
  | _ => zeroOf T2 0x40b0a47b#32 0xb39a7a37#32 0xa73a2beb#32 a

/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W :=
  cond (BitVec.ule a 0x40000000#32) (fadd (part 0 a).hi (part 0 a).lo)
    (cond (BitVec.ule a 0x40866666#32) (fadd (part 1 a).hi (part 1 a).lo)
      (cond (BitVec.ult a 0x41000000#32) (fadd (part 2 a).hi (part 2 a).lo) (farN false 0 a)))

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (ax : W) : W :=
    let xf : W := ax
    cond (BitVec.ule ax 0x40000000#32)
        (let x2 : DF := (asif_df_2prod xf xf)
        let r : DF := (asif_bessel_eval_df_poly ASIF_J0_S0_HI ASIF_J0_S0_LO 12#32 x2)
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ule ax 0x40866666#32)
        (let d : DF := (asif_df_2sum xf (fneg 0x4019e8a9#32))
        let d := (asif_df_add_f d (fneg 0x33e971b4#32))
        let d := (asif_df_add_f d (fneg 0xa507a9cf#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S1_HI ASIF_J0_S1_LO 16#32 d))
        (fadd r.hi r.lo))
      <|
    cond (BitVec.ult ax 0x41000000#32)
        (let d : DF := (asif_df_2sum xf (fneg 0x40b0a47b#32))
        let d := (asif_df_add_f d (fneg 0xb39a7a37#32))
        let d := (asif_df_add_f d (fneg 0xa73a2beb#32))
        let r : DF := (asif_df_mul d (asif_bessel_eval_df_poly ASIF_J0_S2_HI ASIF_J0_S2_LO 20#32 d))
        (fadd r.hi r.lo))
      <|
    let r : DF := default
    let sv : DF := default
    let cv : DF := default
    let (r2, r) := (asif_bessel_payne_hanek xf)
    let q : W := r2
    let (sv, cv) := (asif_mc_sincos_reduced r)
    let cchi : DF := default
    let schi : DF := default
    let (cchi, schi) :=
      cond (q == 0#32)
        (let cchi := cv
        let schi := sv
        (cchi, schi))
        (let (cchi, schi) :=
          cond (q == 1#32)
            (let cchi := (DF.mk (fneg sv.hi) (fneg sv.lo))
            let schi := cv
            (cchi, schi))
            (let (cchi, schi) :=
              cond (q == 2#32)
                (let cchi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                let schi := (DF.mk (fneg sv.hi) (fneg sv.lo))
                (cchi, schi))
                (let cchi := sv
                let schi := (DF.mk (fneg cv.hi) (fneg cv.lo))
                (cchi, schi))
            (cchi, schi))
        (cchi, schi))
    let invx : DF := default
    let invx :=
      cond (BitVec.ult ax 0x7e000000#32)
        (let invx := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xf 0x00000000#32))
        invx)
        (let xs : W := (fmul xf 0x1f800000#32)
        let invx := (asif_df_mul_f (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk xs 0x00000000#32)) 0x1f800000#32)
        invx)
    let P : DF := default
    let Q : DF := default
    let (P, Q) :=
      cond (BitVec.ult ax 0x5c000000#32)
        (let u : DF := (asif_df_mul_f (asif_df_mul invx invx) 0x42800000#32)
        let P := (asif_bessel_eval_df_poly ASIF_J0_P_HI ASIF_J0_P_LO 12#32 u)
        let Q := (asif_df_mul (asif_bessel_eval_df_poly ASIF_J0_Q_HI ASIF_J0_Q_LO 12#32 u) invx)
        (P, Q))
        (let P := (DF.mk 0x3f800000#32 0x00000000#32)
        let Q := (asif_df_mul_f invx (fneg 0x3e000000#32))
        (P, Q))
    let osc : DF := (asif_df_add (asif_df_mul P cchi) (asif_df_mul (DF.mk (fneg Q.hi) (fneg Q.lo)) schi))
    let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let res : DF := (asif_df_mul osc (asif_df_mul isq s2opi))
    (asif_mc_scale_df_pow2 res (-k))

def bloom (a : W) : Bool :=
  (((at64 ASIF_BLOOM1_J0 ((a * 0x9e3779b1#32) >>> 30)) >>> (((a * 0x9e3779b1#32) >>> 24) &&& 63#32).toNat) &&&
    ((at64 ASIF_BLOOM2_J0 ((a * 0x85ebca6b#32) >>> 30)) >>> (((a * 0x85ebca6b#32) >>> 24) &&& 63#32).toNat)) &&& 1#64 != 0#64

def lookup (a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_J0 (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_J0 (BitVec.ofNat 32 k)) 1#32)) none) 54

/-- The check of an input from 8 on that the sweep does not clear. -/
noncomputable abbrev deep : Nat → Nat → Bool := Run.deepN false 0 ASIF_HARD_J0

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_J0.map fun l => at1 l 0#32

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_2sum asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_div asif_mc_scale_df_pow2 asif_bessel_inv_sqrt_norm asif_bessel_eval_df_poly asif_bessel_payne_hanek asif_mc_sincos_reduced evalJ

theorem raw_eq (a : W) : raw a = main a := by
  unfold raw main part evenOf zeroOf zeroArg farN farOf outOf oscOf ampOf waveOf quad invOf argOf dneg mant halfExpo rootTwoPi
  rw [show Nat.beq 0 0 = true from rfl]
  dsimp only
  rw [eval0, eval1, eval2, evalP0, evalQ0]
  simp only [cond_t, cond_f]

theorem shape (x : W) : as_if_j0f_cr x =
    cond (BitVec.ule 0x7f800000#32 (mag x)) (cond (BitVec.ult 0x7f800000#32 (mag x)) 0x7fc00000#32 0x00000000#32)
    (cond (BitVec.ult (mag x) 0x39000000#32) 0x3f800000#32
    (cond (bloom (mag x)) (match lookup (mag x) with
      | some r => r
      | none => main (mag x)) (main (mag x)))) := by
  rw [← raw_eq]
  rfl

/-! ### The branches -/

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_j0f_cr x = 0x7fc00000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ule_t (by change 0x7f800000 ≤ _; omega), ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_inf (h : x.toNat % 2^31 = 0x7f800000) : as_if_j0f_cr x = 0x00000000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ule_t (by change 0x7f800000 ≤ _; omega), ult_f (by change _ ≤ 0x7f800000; omega)]
  rfl

theorem eq_one (h : x.toNat % 2^31 < 0x39000000) : as_if_j0f_cr x = 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_t (by change _ < 0x39000000; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_J0, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss {a : W} (h : a ∉ hardWords) : lookup a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 54).all fun i => hardWords.contains
      (at1 (at2 ASIF_HARD_J0 (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_J0 (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    (∃ l ∈ ASIF_HARD_J0, mag x = at1 l 0#32 ∧ as_if_j0f_cr x = at1 l 1#32) ∨
    (mag x ∉ hardWords ∧ as_if_j0f_cr x = main (mag x)) := by
  rw [← mag_toNat] at lo hi
  rw [shape, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x39000000 ≤ _; omega), cond_f]
  by_cases h : mag x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, by simp only [cond_t]⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> simp only [cond_t, cond_f]

end AsIf.J0
