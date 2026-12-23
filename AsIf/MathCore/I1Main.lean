import AsIf.MathCore.BesselIMain

/-! `as_if_i1f_cr`: its branches, and a fast evaluation of them. -/

namespace AsIf.I1
open MathCore EFT.Lane Alg Erf BesselI
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W} {α : Type}

/-- The unrounded result below 8. -/
def nearSum (a : W) : DF :=
  cond (flt a 0x40800000#32) (asif_df_mul_f (evalT U04 (nearArg a)) a)
    (cond (flt a 0x40c00000#32) (evalT U46 (segArg 0x40a00000#32 a)) (evalT U68 (segArg 0x40e00000#32 a)))

/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W :=
  cond (flt a 0x41000000#32) (fadd (nearSum a).hi (nearSum a).lo)
    (cond (fle 0x41800000#32 a) (farOut (evalT (farT 1 1) (farArg 1 a)) a) (farOut (evalT (farT 1 3) (farArg 3 a)) a))

/-- Half of a subnormal number or of the numbers up to `2^-125`, with a tie rounded up. -/
def tiny (s a : W) : W := cond (BitVec.ult a 0x800000#32) (s ||| ((a + 1#32) >>> 1))
  (s ||| (((0x800000#32 ||| (a &&& 0x7fffff#32)) + 1#32) >>> 1))

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
    let fx : W := ax
    let mag : W := default
    let mag :=
      cond (flt fx 0x41000000#32)
        (let v : DF := default
        let v :=
          cond (flt fx 0x40800000#32)
            (let t : DF := (asif_df_2prod fx fx)
            let u : DF := (asif_df_mul_f (asif_df_add_f t (fneg 0x41000000#32)) 0x3e000000#32)
            let v := (asif_df_mul_f (asif_ibessel_eval_df ASIF_I1X_0_4_HI ASIF_I1X_0_4_LO 12#32 u) fx)
            v)
            (let v :=
              cond (flt fx 0x40c00000#32)
                (let v := (asif_ibessel_eval_df ASIF_I1_4_6_HI ASIF_I1_4_6_LO 14#32 (DF.mk (fsub fx 0x40a00000#32) 0x00000000#32))
                v)
                (let v := (asif_ibessel_eval_df ASIF_I1_6_8_HI ASIF_I1_6_8_LO 14#32 (DF.mk (fsub fx 0x40e00000#32) 0x00000000#32))
                v)
            v)
        let mag := (fadd v.hi v.lo)
        mag)
        (let e : W := ((ax >>> 23) - 127#32)
        let k : W := (e.sshiftRight 1)
        let em : W := (e - (2#32 * k))
        let xm : W := (((em + 127#32) <<< 23) ||| (ax &&& 0x7fffff#32))
        let isq : DF := (asif_bessel_inv_sqrt_norm xm)
        let s2opi : DF := (DF.mk 0x3f4c422a#32 0xb2c2bc9b#32)
        let invx : DF := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
        let P : DF := default
        let P :=
          cond (fle 0x41800000#32 fx)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x3f800000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_0_16_HI ASIF_P1_0_16_LO 11#32 u)
            P)
            (let u : DF := (asif_df_add_f (asif_df_mul_f invx 0x42000000#32) (fneg 0x40400000#32))
            let P := (asif_ibessel_eval_df ASIF_P1_16_8_HI ASIF_P1_16_8_LO 12#32 u)
            P)
        let base : DF := (asif_df_mul P (asif_df_mul isq s2opi))
        let ke : W := 0#32
        let (r2, ke) := (asif_exp_df_scaled (DF.mk fx 0x00000000#32))
        let ev : DF := r2
        let mag := (asif_mc_scale_df_pow2 (asif_df_mul base ev) ((ke - k) - 1#32))
        mag)
    (sign ||| mag)

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_I1 >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_I1 >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (s a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_I1 (BitVec.ofNat 32 k)) 0#32)
    (some (s ||| at1 (at2 ASIF_HARD_I1 (BitVec.ofNat 32 k)) 1#32)) none) 6

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_I1.map fun l => at1 l 0#32

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f asif_df_2prod
  asif_df_div asif_exp_df_scaled asif_mc_scale_df_pow2 asif_bessel_inv_sqrt_norm asif_ibessel_eval_df evalT

theorem raw_eq (s a : W) : raw s a = s ||| main a := by
  have b1 : Nat.beq 1 1 = true := rfl
  have b2 : Nat.beq 3 1 = false := rfl
  unfold raw main nearSum farOut farProd farBase mant halfExpo rootTwoPi farArg shiftOf nearArg segArg
  dsimp only
  generalize asif_exp_df_scaled (DF.mk a 0x00000000#32) = q
  obtain ⟨r2, ke⟩ := q
  dsimp only
  cases flt a 0x41000000#32 <;> cases fle 0x41800000#32 a <;> (simp only [eval04', eval46', eval68', eval11, eval13, b1, b2, cond_t, cond_f] <;> rfl)

theorem shape (x : W) : as_if_i1f_cr x = cond (mag x == 0#32) x
    (cond (BitVec.ule 0x7f800000#32 (mag x)) (cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x) x)
    (cond (BitVec.ult (mag x) 0x1000000#32) (tiny (sign x) (mag x))
    (cond (BitVec.ult (mag x) 0x39800000#32) (fmul x 0x3f000000#32)
    (cond (BitVec.ule 0x42b80000#32 (mag x)) (sign x ||| 0x7f800000#32)
    (cond (bloom (mag x)) (match lookup (sign x) (mag x) with
      | some r => r
      | none => sign x ||| main (mag x)) (sign x ||| main (mag x))))))) := by
  rw [← raw_eq]
  rfl

/-! ### The branches -/

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_i1f_cr x = x := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0#32 from BitVec.eq_of_toNat_eq h]
  rfl

theorem mag_ne (h : x.toNat % 2^31 ≠ 0) : (mag x == 0#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_i1f_cr x = fadd x x := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at h
  rw [shape, z, cond_f, ule_t (by change 0x7f800000 ≤ _; omega), ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_inf (h : x.toNat % 2^31 = 0x7f800000) : as_if_i1f_cr x = x := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at h
  rw [shape, z, cond_f, ule_t (by change 0x7f800000 ≤ _; omega), ult_f (by change _ ≤ 0x7f800000; omega)]
  rfl

theorem tiny_eq {s a : W} (h : a.toNat < 0x1000000) : tiny s a = s ||| ((a + 1#32) >>> 1) := by
  unfold tiny
  rcases Nat.lt_or_ge a.toNat 0x800000 with c | c
  · rw [ult_t (by change _ < 0x800000; exact c)]; rfl
  · rw [ult_f (by change 0x800000 ≤ _; exact c)]
    have e : 0x800000#32 ||| (a &&& 0x7fffff#32) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_and]
      change 2^23 ||| (a.toNat &&& (2^23-1)) = a.toNat
      have o := Nat.two_pow_add_eq_or_of_lt (show a.toNat % 2^23 < 2^23 by omega) 1
      rw [Nat.mul_one] at o
      rw [Nat.and_two_pow_sub_one_eq_mod, ← o]
      omega
    change s ||| (((0x800000#32 ||| (a &&& 0x7fffff#32)) + 1#32) >>> 1) = _
    rw [e]

/-- The tiny numbers are halved, and a tie is rounded away from zero. -/
theorem eq_tiny (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x1000000) :
    ∃ y : W, y.toNat = (x.toNat % 2^31 + 1)/2 ∧ as_if_i1f_cr x = sign x ||| y := by
  have z := mag_ne lo
  rw [← mag_toNat] at hi ⊢
  refine ⟨(mag x + 1#32) >>> 1, ?_, ?_⟩
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    change ((mag x).toNat + 1) % 2^32 / 2^1 = _
    omega
  · rw [shape, z, cond_f, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_t (by change _ < 0x1000000; omega), ← tiny_eq hi]
    rfl

theorem eq_half (lo : 0x1000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x39800000) :
    as_if_i1f_cr x = fmul x 0x3f000000#32 := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, z, cond_f, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x1000000 ≤ _; omega), cond_f,
    ult_t (by change _ < 0x39800000; omega)]
  rfl

theorem eq_top (lo : 0x42b80000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_i1f_cr x = sign x ||| 0x7f800000#32 := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, z, cond_f, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x1000000 ≤ _; omega), cond_f,
    ult_f (by change 0x39800000 ≤ _; omega), cond_f, ule_t (by change 0x42b80000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_I1, ∀ s : W, bloom (at1 l 0#32) = true ∧
    lookup s (at1 l 0#32) = some (s ||| at1 l 1#32) := by
  simp only [ASIF_HARD_I1, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun s => ⟨by decide +kernel, rfl⟩

theorem lookup_miss {s a : W} (h : a ∉ hardWords) : lookup s a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 6).all fun i => hardWords.contains
      (at1 (at2 ASIF_HARD_I1 (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_I1 (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x42b80000) :
    (∃ l ∈ ASIF_HARD_I1, mag x = at1 l 0#32 ∧ as_if_i1f_cr x = sign x ||| at1 l 1#32) ∨
    (mag x ∉ hardWords ∧ as_if_i1f_cr x = sign x ||| main (mag x)) := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, z, cond_f, ule_f (by change _ < 0x7f800000; omega), cond_f, ult_f (by change 0x1000000 ≤ _; omega), cond_f,
    ult_f (by change 0x39800000 ≤ _; omega), cond_f, ule_f (by change _ < 0x42b80000; omega)]
  by_cases h : mag x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl (sign x)
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> rfl

/-! ### The code for the kernel -/

/-- The result below 8. `s` is 0 below 4, 1 below 6 and 2 below 8. -/
noncomputable def nearF (s : Nat) (a : W) (k : W → Bool) : Bool :=
  match s with
  | 0 => nearArgF a fun u => polyF U04 u fun v => dfMulWordF v a fun v => addF v.hi v.lo k
  | 1 => segArgF 0x40a00000#32 a fun u => polyF U46 u fun v => addF v.hi v.lo k
  | _ => segArgF 0x40e00000#32 a fun u => polyF U68 u fun v => addF v.hi v.lo k

def nearPart (s : Nat) (a : W) : DF :=
  match s with
  | 0 => asif_df_mul_f (evalT U04 (nearArg a)) a
  | 1 => evalT U46 (segArg 0x40a00000#32 a)
  | _ => evalT U68 (segArg 0x40e00000#32 a)

theorem nearF_eq (s : Nat) (a : W) (k : W → Bool) : nearF s a k = k (fadd (nearPart s a).hi (nearPart s a).lo) := by
  match s with
  | 0 => simp only [nearF, nearPart, nearArgF_eq, polyF_eq, dfMulWordF_eq, addF_eq]
  | 1 => simp only [nearF, nearPart, segArgF_eq, polyF_eq, addF_eq]
  | _+2 => simp only [nearF, nearPart, segArgF_eq, polyF_eq, addF_eq]

end AsIf.I1
