import AsIf.MathCore.AtOverCore
import AsIf.MathCore.AtanMain
import AsIf.MathCore.AlgTools

/-! `as_if_atan_over_xf_cr`: its branches. -/

namespace AsIf.AtOver
open MathCore EFT.Lane Alg
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-- `π/2` as the C function stores it. -/
def halfPair : DF := ⟨0x3fc90fdb#32, 0xb33bbd2e#32⟩

/-- `p/a`, rounded. -/
def over (p : DF) (a : W) : W := fadd (asif_df_div p ⟨a, 0#32⟩).hi (asif_df_div p ⟨a, 0#32⟩).lo

/-- `|x| ≤ 1/8`. -/
def small (a : W) : W := fadd (tail (asif_df_2prod a a)).hi (tail (asif_df_2prod a a)).lo
/-- `1/8 < |x| < 2^25`. -/
def mid (a : W) : W := over (asif_atan_pos_df a) a
/-- `2^25 ≤ |x| < 2^57`. -/
def wide (a : W) : W := over (asif_df_add_f halfPair (fdiv (fneg 0x3f800000#32) a)) a
/-- `2^57 ≤ |x|`. -/
def far (a : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_div halfPair ⟨(127#32 <<< 23) ||| (a &&& 0x7fffff#32), 0#32⟩) (-((a >>> 23) - 127#32))

def next (a : W) : W :=
  cond (BitVec.ule 0x5c000000#32 a) (far a) <| cond (BitVec.ule 0x4c000000#32 a) (wide a) <|
    cond (fle a 0x3e000000#32) (small a) (mid a)

def bloom (x : W) : Bool :=
  let h1 := (x * 0x9e3779b1#32) >>> 24
  let h2 := (x * 0x85ebca6b#32) >>> 24
  (((at1 ASIF_BLOOM1_ATAN_OVER_X (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_ATAN_OVER_X (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32 != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_ATAN_OVER_X (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_ATAN_OVER_X (BitVec.ofNat 32 k)) 1#32)) none) 12

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg fle asif_df_add asif_df_add_f asif_df_mul
  asif_df_mul_f asif_df_div asif_df_2prod asif_mc_scale_df_pow2 asif_atan_pos_df in
theorem shape (x : W) : as_if_atan_over_xf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) 0#32
    (cond (BitVec.ult (mag x) 0x39000000#32) 0x3f800000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => next (mag x)) (next (mag x))))) := by
  rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_atan_over_xf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) : as_if_atan_over_xf_cr x = 0#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h]
  rfl

theorem eq_tiny (h : x.toNat % 2^31 < 0x39000000) : as_if_atan_over_xf_cr x = 0x3f800000#32 := by
  rw [← mag_toNat] at h
  have z : (mag x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_t (by change _ < 0x39000000; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ATAN_OVER_X, bloom (at1 l 0#32) = true ∧
    lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_ATAN_OVER_X.map fun l => at1 l 0#32) : lookup x = none :=
  Alg.table_none 12 h (by decide +kernel)

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    (∃ l ∈ ASIF_HARD_ATAN_OVER_X, x = at1 l 0#32 ∧ as_if_atan_over_xf_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_ATAN_OVER_X.map fun l => at1 l 0#32) ∧ as_if_atan_over_xf_cr x = next (mag x)) := by
  rw [← mag_toNat] at lo hi
  have z : (mag x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at hi; exact absurd hi (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_f (by change 0x39000000 ≤ _; omega)]
  by_cases h : x ∈ ASIF_HARD_ATAN_OVER_X.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> rfl

theorem next_far {a : W} (h : 0x5c000000 ≤ a.toNat) : next a = far a := by
  unfold next; rw [ule_t (by change 0x5c000000 ≤ _; omega)]; rfl
theorem next_wide {a : W} (lo : 0x4c000000 ≤ a.toNat) (hi : a.toNat < 0x5c000000) : next a = wide a := by
  unfold next
  rw [ule_f (by change _ < 0x5c000000; omega), ule_t (by change 0x4c000000 ≤ _; omega)]; rfl
theorem next_near {a : W} (hi : a.toNat < 0x4c000000) :
    next a = cond (fle a 0x3e000000#32) (small a) (mid a) := by
  unfold next
  rw [ule_f (by change _ < 0x5c000000; omega), ule_f (by change _ < 0x4c000000; omega)]; rfl

end AsIf.AtOver
