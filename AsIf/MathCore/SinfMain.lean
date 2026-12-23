import AsIf.MathCore.Source
import AsIf.MathCore.Word
import AsIf.MathCore.Compare

/-!
The branches of `as_if_sinf_cr` and `as_if_cosf_cr`: NaN and infinities, `|x| < 2^-12`, the table,
and the main path on the magnitude.
-/

namespace AsIf.Sinf
open MathCore Real32 EFT EFT.Lane Grid

def sinHard : List W := ASIF_HARD_SIN.map fun l => at1 l 0#32
def cosHard : List W := ASIF_HARD_COS.map fun l => at1 l 0#32

/-- The result on the magnitude `a`, before the sign. -/
def sinMag (a : W) : W :=
  match asif_mc_trig_reduce a with
  | (q, r) => match asif_mc_sincos_reduced r with
    | (sv, cv) =>
      let res := cond ((q &&& 1#32) != 0) cv sv
      let v := fadd res.hi res.lo
      cond ((q &&& 2#32) != 0) (fneg v) v

def cosMag (a : W) : W :=
  match asif_mc_trig_reduce a with
  | (q, r) => match asif_mc_sincos_reduced r with
    | (sv, cv) =>
      let res := cond ((q &&& 1#32) != 0) sv cv
      let v := fadd res.hi res.lo
      cond ((q == 1#32) || (q == 2#32)) (fneg v) v

theorem tests (x : W) :
    BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 ≤ x.toNat % 2^31) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = decide (x.toNat % 2^31 < 0x39800000) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.ule, mag_eq]; rfl
  · rw [BitVec.ult, mag_eq]; rfl

theorem sin_of_nan {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_sinf_cr x = fsub x x := by
  unfold as_if_sinf_cr; dsimp only; rw [(tests x).1, decide_eq_true h, cond_t]

theorem cos_of_nan {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_cosf_cr x = fsub x x := by
  unfold as_if_cosf_cr; dsimp only; rw [(tests x).1, decide_eq_true h, cond_t]

theorem sin_of_tiny {x : W} (h : x.toNat % 2^31 < 0x39800000) : as_if_sinf_cr x = x := by
  unfold as_if_sinf_cr
  dsimp only
  rw [(tests x).1, decide_eq_false (by omega), cond_f, (tests x).2, decide_eq_true h, cond_t]

theorem cos_of_tiny {x : W} (h : x.toNat % 2^31 < 0x39800000) : as_if_cosf_cr x = 0x3f800000#32 := by
  unfold as_if_cosf_cr
  dsimp only
  rw [(tests x).1, decide_eq_false (by omega), cond_f, (tests x).2, decide_eq_true h, cond_t]

/-- The main path, table excluded. -/
theorem sin_main {x : W} (h1 : 0x39800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000)
    (soft : (x &&& 0x7fffffff#32) ∉ sinHard) :
    as_if_sinf_cr x = sinMag (x &&& 0x7fffffff#32) ^^^ (x &&& 0x80000000#32) := by
  have none : search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_SIN (BitVec.ofNat 32 k)) 0#32)
      (some ((x &&& 0x80000000#32) ^^^ at1 (at2 ASIF_HARD_SIN (BitVec.ofNat 32 k)) 1#32)) none) 44 = none := by
    apply search_none
    intro i hi
    have ne : (x &&& 0x7fffffff#32) ≠ at1 (at2 ASIF_HARD_SIN (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 44).all fun i =>
          sinHard.contains (at1 (at2 ASIF_HARD_SIN (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_sinf_cr
  dsimp only
  rw [(tests x).1, decide_eq_false (by omega), cond_f, (tests x).2, decide_eq_false (by omega), cond_f]
  simp only [none]
  unfold sinMag
  dsimp only
  rw [Bool.cond_self]

theorem cos_main {x : W} (h1 : 0x39800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x7f800000)
    (soft : (x &&& 0x7fffffff#32) ∉ cosHard) :
    as_if_cosf_cr x = cosMag (x &&& 0x7fffffff#32) := by
  have none : search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_COS (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_COS (BitVec.ofNat 32 k)) 1#32)) none) 46 = none := by
    apply search_none
    intro i hi
    have ne : (x &&& 0x7fffffff#32) ≠ at1 (at2 ASIF_HARD_COS (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 46).all fun i =>
          cosHard.contains (at1 (at2 ASIF_HARD_COS (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_cosf_cr
  dsimp only
  rw [(tests x).1, decide_eq_false (by omega), cond_f, (tests x).2, decide_eq_false (by omega), cond_f]
  simp only [none]
  unfold cosMag
  dsimp only
  rw [Bool.cond_self]

end AsIf.Sinf
