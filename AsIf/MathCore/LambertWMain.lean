import AsIf.MathCore.LambertWStep
import AsIf.MathCore.LambertWTests

/-! The branches of the C function `as_if_lambert_w0f_cr`. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid Alg

/-- `2*(1 + e*x)` -/
def gap (x : W) : W :=
  let e_df : DF := (DF.mk 0x402df854#32 0x33a2bb56#32)
  let ex1 : DF := (asif_df_add_f (asif_df_mul_f e_df x) 0x3f800000#32)
  (fmul 0x40000000#32 (fadd ex1.hi ex1.lo))

/-- The first guess for `x < -0.32`, from the square root `p`. -/
def edge (p : W) : W :=
  (fadd (fneg 0x3f800000#32) (fmul p (fadd 0x3f800000#32 (fmul p (fadd (fneg 0x3eaaaaab#32) (fmul p 0x3e1c71c7#32))))))

def root (x : W) : W := cond (flt 0x00000000#32 (gap x)) (fmul (gap x) (as_if_rsqrtf_cr (gap x))) 0x00000000#32

def num (x : W) : W := (fmul x (fadd 0x3f800000#32 (fmul x (fadd 0x3fcccccd#32 (fmul 0x3eb33333#32 x)))))
def den (x : W) : W := (fadd 0x3f800000#32 (fmul x (fadd 0x40266666#32 (fmul x (fadd 0x3fb9999a#32 (fmul 0x3e0f5c29#32 x))))))

/-- The first guess for `-0.32 ≤ x < 3`. -/
def plain (x : W) : W := fdiv (num x) (den x)

/-- The first guess for `x ≥ 3`. -/
def far (l m : W) : W := (fadd (fsub l m) (fdiv m l))

def guess (x : W) : W := cond (flt x (fneg 0x3ea3d70a#32)) (edge (root x))
  (cond (flt x 0x40400000#32) (plain x) (far (as_if_logf_cr x) (as_if_logf_cr (as_if_logf_cr x))))

def count (x : W) : W := (cond (flt x (fneg 0x3eb33333#32)) 4#32 3#32)

/-- The last iterate. -/
def final (x : W) : DF := MathCore.loop (fun _ => stepW x) (steps 0#32 (count x)) ⟨guess x, 0x00000000#32⟩

def outcome (x : W) : W := fadd (final x).hi (final x).lo

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_LAMBERT_W0.map fun l => at1 l 0#32

/-- The function with `o` for an ordinary result. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) x <|
  cond ((x &&& 0x7fffffff#32) == 0x7f800000#32) (cond ((x &&& 0x80000000#32) != 0) 0x7fc00000#32 x) <|
  cond (((x &&& 0x80000000#32) != 0) && (BitVec.ule 0x3ebc5ab2#32 (x &&& 0x7fffffff#32))) 0x7fc00000#32 <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32) x <|
  cond (((((at1 ASIF_BLOOM1_LAMBERT_W0 (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_LAMBERT_W0 (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 1#32)) none) 34 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_lambert_w0f_cr x = body x (outcome x) := by
  unfold as_if_lambert_w0f_cr body outcome final stepW guess edge root gap plain num den far count
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_lambert_w0f_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_lambert_w0f_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

theorem of_top : as_if_lambert_w0f_cr 0x7f800000#32 = 0x7f800000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := tests 0x7f800000#32
  rw [unfolded, body, c1, decide_eq_false (by decide), cond_f, c2, decide_eq_false (by decide), cond_f, c3,
    decide_eq_true (by decide), cond_t, sign_test, decide_eq_false (by decide), cond_f]

/-- Below `-1/e` there is no real value. -/
theorem of_low {x : W} (h1 : 0xbebc5ab2 ≤ x.toNat) (h2 : x.toNat ≤ 0xff800000) :
    as_if_lambert_w0f_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, c3, c4, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    sign_test, decide_eq_true (show 2^31 ≤ x.toNat by omega), cond_t, c4,
    decide_eq_true (show 0x3ebc5ab2 ≤ x.toNat % 2^31 by omega), Bool.and_self, cond_t]
  exact Bool.cond_self _ _

theorem of_tiny {x : W} (h : x.toNat % 2^31 < 0x32800000) : as_if_lambert_w0f_cr x = x := by
  by_cases z : x.toNat % 2^31 = 0
  · exact of_zero z
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false z, cond_f, c3,
    decide_eq_false (by omega), cond_f, c4, decide_eq_false (by omega), Bool.and_false, cond_f, c5,
    decide_eq_true h, cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (h1 : 0x32800000 ≤ x.toNat % 2^31) (h2 : x.toNat < 0x7f800000 ∨
    (2^31 ≤ x.toNat ∧ x.toNat < 0xbebc5ab2)) (soft : x ∉ hardWords) :
    as_if_lambert_w0f_cr x = outcome x := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := tests x
  have none : search (fun k => cond (x == (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 k)) 1#32)) none) 34 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 34).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LAMBERT_W0 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  have c : (((x &&& 0x80000000#32) != 0) && (BitVec.ule 0x3ebc5ab2#32 (x &&& 0x7fffffff#32))) = false := by
    rw [sign_test, c4]
    rcases h2 with h | h
    · rw [decide_eq_false (by omega), Bool.false_and]
    · rw [decide_eq_false (show ¬ 0x3ebc5ab2 ≤ x.toNat % 2^31 by omega), Bool.and_false]
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, c, cond_f, c5, decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ _

/-- The results of the table. -/
def hardPairs : List (W × W) := ASIF_HARD_LAMBERT_W0.map fun l => (at1 l 0#32, at1 l 1#32)

theorem hard_values : (hardPairs.all fun p => as_if_lambert_w0f_cr p.1 == p.2) = true := by decide +kernel

theorem of_hard {p : W × W} (h : p ∈ hardPairs) : as_if_lambert_w0f_cr p.1 = p.2 :=
  eq_of_beq (List.all_eq_true.mp hard_values p h)

theorem hard_words : hardWords = hardPairs.map Prod.fst := by
  unfold hardWords hardPairs
  rw [List.map_map]
  rfl

theorem count_cases (x : W) : steps 0#32 (count x) = 4 ∨ steps 0#32 (count x) = 3 := by
  unfold count
  cases flt x (fneg 0x3eb33333#32)
  · exact Or.inr rfl
  · exact Or.inl rfl

end AsIf.Lam
