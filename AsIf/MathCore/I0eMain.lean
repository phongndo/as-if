import AsIf.MathCore.I0Main
import AsIf.MathCore.BesselIScaledMain

/-! `as_if_i0ef_cr`: its branches, and a fast evaluation of them. -/

namespace AsIf.I0e
open MathCore EFT.Lane Alg Erf BesselI
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W := cond (flt a 0x41000000#32) (nearOut (I0.nearSum a) a) (wideOut (wideP 0 a) a)

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (ax : W) : W :=
    let fx : W := ax
    cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_ibessel_eval_df ASIF_I0_0_4_HI ASIF_I0_0_4_LO 12#32 u)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I0_4_6_HI ASIF_I0_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I0_6_8_HI ASIF_I0_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk (fneg fx) 0x00000000#32))
        let ev : DF := r2
        (asif_mc_scale_df_pow2 (asif_df_mul v ev) ke))
      <|
    let e : W := ((ax >>> 23) - 127#32)
    let k : W := (e.sshiftRight 1)
    let em : W := (e - (2#32 * k))
    let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
    let isq : DF := (asif_bessel_inv_sqrt_norm xm)
    let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
    let P : DF := default
    let P :=
      cond (flt fx 0x4c800000#32)
        (let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        let P :=
          cond (fle 0x41800000#32 fx)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
            let P := (asif_ibessel_eval_df ASIF_P0_0_16_HI ASIF_P0_0_16_LO 11#32 u)
            P)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
            let P := (asif_ibessel_eval_df ASIF_P0_16_8_HI ASIF_P0_16_8_LO 12#32 u)
            P)
        P)
        (let P :=
          cond (BitVec.ult ax 0x57800000#32)
            (let P := (asif_df_fast2sum 0x3f800000#32 (fdiv 0x3e000000#32 fx))
            P)
            (let P := (DF.mk 0x3f800000#32 0x00000000#32)
            P)
        P)
    (asif_mc_scale_df_pow2 (asif_df_mul P (asif_df_mul isq s2opi)) ((-k) - 1#32))

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_I0E >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_I0E >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_I0E (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_I0E (BitVec.ofNat 32 k)) 1#32)) none) 31

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_I0E.map fun l => at1 l 0#32

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_div asif_df_fast2sum asif_exp_df_scaled asif_mc_scale_df_pow2 asif_bessel_inv_sqrt_norm asif_ibessel_eval_df evalT

theorem raw_eq (a : W) : raw a = main a := by
  have b1 : Nat.beq 1 1 = true := rfl
  have b2 : Nat.beq 3 1 = false := rfl
  unfold raw main I0.nearSum nearOut wideOut wideP farBase mant halfExpo rootTwoPi farArg shiftOf nearArg segArg
  dsimp only
  generalize asif_exp_df_scaled (DF.mk (fneg a) 0x00000000#32) = q
  obtain ⟨r2, ke⟩ := q
  dsimp only
  (simp only [eval04, eval46, eval68, eval01, eval03, b1, b2, cond_t, cond_f] <;> rfl)

theorem shape (x : W) : as_if_i0ef_cr x =
    cond (BitVec.ule 0x7f800000#32 (mag x)) (cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x) 0#32)
    (cond (BitVec.ult (mag x) 0x32800000#32) 0x3f800000#32
    (cond (BitVec.ule 0x56800000#32 (mag x) && isClosest (mag x)) (closest (mag x))
    (cond (bloom (mag x)) (match lookup (mag x) with
      | some r => r
      | none => main (mag x)) (main (mag x))))) := by
  rw [← raw_eq]
  rfl

/-! ### The branches -/

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_i0ef_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ule_t (by change 0x7f800000 ≤ _; omega), ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_inf (h : x.toNat % 2^31 = 0x7f800000) : as_if_i0ef_cr x = 0#32 := by
  rw [← mag_toNat] at h
  rw [shape, ule_t (by change 0x7f800000 ≤ _; omega), ult_f (by change _ ≤ 0x7f800000; omega)]
  rfl

theorem eq_one (h : x.toNat % 2^31 < 0x32800000) : as_if_i0ef_cr x = 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_t (by change _ < 0x32800000; omega)]
  rfl

theorem eq_closest (lo : 0x56800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) (c : isClosest (mag x) = true) :
    as_if_i0ef_cr x = closest (mag x) := by
  rw [← mag_toNat] at lo hi
  rw [shape, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x32800000 ≤ _; omega), cond_f,
    ule_t (by change 0x56800000 ≤ _; omega), c]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_I0E, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) ∧
    ((BitVec.ule 0x56800000#32 (at1 l 0#32)) && isClosest (at1 l 0#32)) = false := by decide +kernel

theorem lookup_miss {a : W} (h : a ∉ hardWords) : lookup a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 31).all fun i => hardWords.contains
      (at1 (at2 ASIF_HARD_I0E (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_I0E (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x32800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (c : x.toNat % 2^31 < 0x56800000 ∨ isClosest (mag x) = false) :
    (∃ l ∈ ASIF_HARD_I0E, mag x = at1 l 0#32 ∧ as_if_i0ef_cr x = at1 l 1#32) ∨
    (mag x ∉ hardWords ∧ as_if_i0ef_cr x = main (mag x)) := by
  have g : (BitVec.ule 0x56800000#32 (mag x) && isClosest (mag x)) = false := by
    rcases c with c | c
    · rw [ule_f (by rw [mag_toNat]; change _ < 0x56800000; omega), Bool.false_and]
    · rw [c, Bool.and_false]
  rw [← mag_toNat] at lo hi
  rw [shape, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x32800000 ≤ _; omega), cond_f, g]
  by_cases h : mag x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f, -⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, by simp only [cond_t, cond_f]⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> simp only [cond_t, cond_f]

/-! ### The code for the kernel -/

/-- The result below 8. `s` is 0 below 4, 1 below 6 and 2 below 8. -/
noncomputable def nearF (s : Nat) (a : W) (k : W → Bool) : Bool :=
  match s with
  | 0 => nearArgF a fun u => polyF T04 u fun v => nearOutF v a k
  | 1 => segArgF 0x40a00000#32 a fun u => polyF T46 u fun v => nearOutF v a k
  | _ => segArgF 0x40e00000#32 a fun u => polyF T68 u fun v => nearOutF v a k

theorem nearF_sound {s : Nat} {a : W} {k : W → Bool} (h : nearF s a k = true) : k (nearOut (I0.nearPart s a) a) = true := by
  match s with
  | 0 => simp only [nearF, nearArgF_eq, polyF_eq] at h; exact nearOutF_sound h
  | 1 => simp only [nearF, segArgF_eq, polyF_eq] at h; exact nearOutF_sound h
  | _+2 => simp only [nearF, segArgF_eq, polyF_eq] at h; exact nearOutF_sound h

end AsIf.I0e
