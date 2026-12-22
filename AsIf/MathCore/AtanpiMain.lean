import AsIf.MathCore.AtanMain
import AsIf.MathCore.SinpiTiny
import AsIf.MathCore.LogfOdd

/-! `as_if_atanpif_cr`: its branches. The arctangent is the core of `atanf`. -/

namespace AsIf.Atanpi
open MathCore EFT.Lane Alg Atan

variable {x : W}

/-- `1/π` as the C function stores it. -/
def invPair : DF := ⟨0x3ea2f983#32, 0x325c9c88#32⟩

/-- The arctangent of `min(a, 1/a)`, divided by `π`. -/
def ratio (a : W) : DF := asif_df_mul (core (cond (flt 0x3f800000#32 a) (inverse a) ⟨a, 0#32⟩)) invPair

/-- `1/2 - p`, rounded once. -/
def flip (p : DF) : W :=
  asif_mc_rto_add3 (asif_df_2sum 0x3f000000#32 (fneg p.hi)).hi (asif_df_2sum 0x3f000000#32 (fneg p.hi)).lo (fneg p.lo)

/-- The magnitude for `|x| ≥ 2^-25`. -/
def main (a : W) : W :=
  cond (flt 0x3f800000#32 a) (flip (ratio a)) (fadd (ratio a).hi (ratio a).lo)

/-- The magnitude for `|x| < 2^-25`. -/
def tinyOf (a : W) : W := asif_mc_scale_df_pow2 (asif_df_mul_f invPair (Sincos.splitOf a).1) (Sincos.splitOf a).2

def next (x : W) : W := cond (BitVec.ult (mag x) 0x33000000#32) (sign x ||| tinyOf (mag x)) (sign x ||| main (mag x))

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
  let inv_pi : DF := (DF.mk 0x3ea2f983#32 0x325c9c88#32)
  cond (BitVec.ult ax 0x33000000#32)
      (let k_shift : W := default
      let sx : W := default
      let (sx, k_shift) :=
        cond (BitVec.ult ax 0x800000#32)
          (let lz : W := ((clz ax) - 8#32)
          let sx := ((127#32 <<< 23) ||| ((ax <<< lz.toNat) &&& 0x7fffff#32))
          let k_shift := ((-126#32) - lz)
          (sx, k_shift))
          (let sx := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
          let k_shift := ((ax >>> 23) - 127#32)
          (sx, k_shift))
      let p : DF := (asif_df_mul_f inv_pi sx)
      (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
    <|
  let fx : W := ax
  let recip : W := 0#32
  let t : DF := default
  let (recip, t) :=
    cond (flt 0x3f800000#32 fx)
      (let recip := 1#32
      let t := (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk fx 0x00000000#32))
      (recip, t))
      (let t := (DF.mk fx 0x00000000#32)
      (recip, t))
  let k : W := (toInt (rintf (fmul t.hi 0x41000000#32)))
  let k :=
    cond (BitVec.slt k 0#32)
      (let k := 0#32
      k)
      (k)
  let k :=
    cond (BitVec.slt 8#32 k)
      (let k := 8#32
      k)
      (k)
  let ck : W := (fmul (ofInt k) 0x3e000000#32)
  let u : DF := default
  let u :=
    cond (k == 0#32)
      (let u := t
      u)
      (let num : DF := (asif_df_add_f t (fneg ck))
      let den : DF := (asif_df_add_f (asif_df_mul_f t ck) 0x3f800000#32)
      let u := (asif_df_div num den)
      u)
  let u2 : DF := (asif_df_mul u u)
  let u2h : W := u2.hi
  let pt : W := (fmaf u2h 0x3d9d89d9#32 0xbdba2e8c#32)
  let pt := (fmaf u2h pt 0x3de38e39#32)
  let p : DF := (asif_df_add_f (DF.mk 0xbe124925#32 0x31db6db7#32) (fmul u2h pt))
  let p := (asif_df_add (DF.mk 0x3e4ccccd#32 0xb14ccccd#32) (asif_df_mul p u2))
  let p := (asif_df_add (DF.mk 0xbeaaaaab#32 0x322aaaab#32) (asif_df_mul p u2))
  let at_u : DF := (asif_df_add u (asif_df_mul (asif_df_mul u u2) p))
  let at_t : DF := (cond (k == 0#32) at_u (asif_df_add (DF.mk (at1 ASIF_ATAN8_HI k) (at1 ASIF_ATAN8_LO k)) at_u))
  let at_pi : DF := (asif_df_mul at_t inv_pi)
  let out_mag : W := default
  let out_mag :=
    cond (recip != 0)
      (let s : DF := (asif_df_2sum 0x3f000000#32 (fneg at_pi.hi))
      let out_mag := (asif_mc_rto_add3 s.hi s.lo (fneg at_pi.lo))
      out_mag)
      (let out_mag := (fadd at_pi.hi at_pi.lo)
      out_mag)
  (sign ||| out_mag)

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_ATANPI >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ATANPI >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (s a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_ATANPI (BitVec.ofNat 32 k)) 0#32)
    (some (s ||| at1 (at2 ASIF_HARD_ATANPI (BitVec.ofNat 32 k)) 1#32)) none) 7

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg rintf toInt ofInt asif_df_add asif_df_add_f
  asif_df_mul asif_df_mul_f asif_df_div asif_df_2sum asif_mc_rto_add3 asif_mc_scale_df_pow2 in
theorem raw_eq (x : W) : raw (sign x) (mag x) = next x := by
  unfold raw next
  generalize sign x = s
  generalize mag x = a
  cases h : BitVec.ult a 0x33000000#32 with
  | true =>
    unfold tinyOf Sincos.splitOf invPair
    cases BitVec.ult a 0x800000#32 <;> dsimp only [Bool.cond_true, Bool.cond_false]
  | false =>
    unfold main ratio flip invPair
    dsimp only [Bool.cond_true, Bool.cond_false]
    cases flt 0x3f800000#32 a with
    | true =>
      dsimp only [Bool.cond_true, Bool.cond_false]
      rw [show ((1#32 : W) != 0) = true by decide]
      rfl
    | false =>
      dsimp only [Bool.cond_true, Bool.cond_false]
      rw [show ((0#32 : W) != 0) = false by decide]
      rfl

theorem shape (x : W) : as_if_atanpif_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) x
    (cond (BitVec.ule 0x4c000000#32 (mag x)) (sign x ||| 0x3f000000#32)
    (cond (bloom (mag x)) (match lookup (sign x) (mag x) with
      | some r => r
      | none => next x) (next x)))) := by
  rw [← raw_eq]
  rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_atanpif_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_atanpif_cr x = x := by
  rw [← mag_toNat] at h
  have z : mag x = 0#32 := BitVec.eq_of_toNat_eq h
  rw [shape, z]
  rfl

theorem eq_large (lo : 0x4c000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_atanpif_cr x = sign x ||| 0x3f000000#32 := by
  rw [← mag_toNat] at lo hi
  have z : (mag x == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at lo; exact absurd lo (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ule_t (by change 0x4c000000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ATANPI, ∀ s : W, bloom (at1 l 0#32) = true ∧
    lookup s (at1 l 0#32) = some (s ||| at1 l 1#32) := by
  simp only [ASIF_HARD_ATANPI, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun s => ⟨by decide +kernel, rfl⟩

theorem lookup_miss {s a : W} (h : a ∉ ASIF_HARD_ATANPI.map fun l => at1 l 0#32) : lookup s a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 7).all fun i => (ASIF_HARD_ATANPI.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_ATANPI (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_ATANPI (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0 < x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4c000000) :
    (∃ l ∈ ASIF_HARD_ATANPI, mag x = at1 l 0#32 ∧ as_if_atanpif_cr x = sign x ||| at1 l 1#32) ∨
    ((mag x ∉ ASIF_HARD_ATANPI.map fun l => at1 l 0#32) ∧ as_if_atanpif_cr x = next x) := by
  rw [← mag_toNat] at lo hi
  have z : (mag x == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at lo; exact absurd lo (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ule_f (by change _ < 0x4c000000; omega)]
  by_cases h : mag x ∈ ASIF_HARD_ATANPI.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl (sign x)
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> rfl

theorem next_tiny (h : x.toNat % 2^31 < 0x33000000) : next x = sign x ||| tinyOf (mag x) := by
  rw [← mag_toNat] at h
  unfold next
  rw [ult_t (by change _ < 0x33000000; omega)]
  rfl

theorem next_main (h : 0x33000000 ≤ x.toNat % 2^31) : next x = sign x ||| main (mag x) := by
  rw [← mag_toNat] at h
  unfold next
  rw [ult_f (by change 0x33000000 ≤ _; omega)]
  rfl

end AsIf.Atanpi
