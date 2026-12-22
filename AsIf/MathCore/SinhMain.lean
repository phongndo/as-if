import AsIf.MathCore.SinhSteps
import AsIf.MathCore.Compare

/-! The branches of the C function `as_if_sinhf_cr`. -/

namespace AsIf.Sinh
open MathCore EFT EFT.Lane Grid Alg Hyp

/-- The magnitudes in the table of hard cases. -/
def hardWords : List W := ASIF_HARD_SINH.map fun l => at1 l 0#32

/-- `1/6 + y/120 + ...`, where `y` is the square of the argument. -/
def tail (y : DF) : DF :=
  let t : W := y.hi
  let pt : W := (fmaf t 0x2f309231#32 0x32d7322b#32)
  let pt := (fmaf t pt 0x3638ef1d#32)
  let p : DF := (asif_df_add_f (DF.mk 0x39500d01#32 0xac3fcbfd#32) (fmul t pt))
  let p := (asif_df_add (DF.mk 0x3c088889#32 0xafeeeeef#32) (asif_df_mul p y))
  (asif_df_add (DF.mk 0x3e2aaaab#32 0xb1aaaaab#32) (asif_df_mul p y))

/-- `sinh a - a`. -/
def delta (a : W) : DF := asif_df_mul (asif_df_mul_f (asif_df_2prod a a) a) (tail (asif_df_2prod a a))

def sum (a : W) : DF := asif_df_add ⟨a, 0#32⟩ (delta a)

/-- The result for `a ≤ 1/2`. -/
def near (a : W) : W := fadd (sum a).hi (sum a).lo

/-- The result for an ordinary `a = |x|`. -/
def outcome (a : W) : W := cond (BitVec.ule a 0x3f000000#32) (near a)
  (cond (BitVec.ule 0x41900000#32 a) (top a) (both true a))

noncomputable def tailF (y : DF) (f : DF → Bool) : Bool :=
  fmaF y.hi 0x2f309231#32 0x32d7322b#32 fun pt => fmaF y.hi pt 0x3638ef1d#32 fun pt => mulF y.hi pt fun q =>
  dfAddWordF ⟨0x39500d01#32, 0xac3fcbfd#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3c088889#32, 0xafeeeeef#32⟩ q fun p => dfMulF p y fun q =>
  dfAddF ⟨0x3e2aaaab#32, 0xb1aaaaab#32⟩ q f

theorem tailF_eq (y : DF) (f : DF → Bool) : tailF y f = f (tail y) := by
  simp only [tailF, tail, fmaF_eq, mulF_eq, dfAddWordF_eq, dfMulF_eq, dfAddF_eq]

noncomputable def nearF (a : W) (f : W → Bool) : Bool :=
  twoProdF a a fun y => dfMulWordF y a fun z => tailF y fun p => dfMulF z p fun d =>
  dfAddF ⟨a, 0#32⟩ d fun s => addF s.hi s.lo f

theorem nearF_eq (a : W) (f : W → Bool) : nearF a f = f (near a) := by
  simp only [nearF, near, sum, delta, twoProdF_eq, dfMulWordF_eq, tailF_eq, dfMulF_eq, dfAddF_eq, addF_eq]

noncomputable def fast (a : W) (f : W → Bool) : Bool :=
  cond (BitVec.ule a 0x3f000000#32) (nearF a f) (cond (BitVec.ule 0x41900000#32 a) (topF a f) (bothF true a f))

theorem fast_sound {a : W} {f : W → Bool} (h : fast a f = true) : f (outcome a) = true := by
  unfold fast at h
  unfold outcome
  cases c : BitVec.ule a 0x3f000000#32 with
  | true => rw [c, cond_t, nearF_eq] at h; rw [cond_t]; exact h
  | false =>
    rw [c, cond_f] at h
    rw [cond_f]
    cases c : BitVec.ule 0x41900000#32 a with
    | true => rw [c, cond_t] at h; rw [cond_t]; exact topF_sound h
    | false => rw [c, cond_f] at h; rw [cond_f]; exact bothF_sound h

/-! The branches. -/

/-- The function with `o` for the magnitude of an ordinary result. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond (BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32) x <|
  cond (BitVec.ule 0x42b2d4fd#32 (x &&& 0x7fffffff#32)) ((x &&& 0x80000000#32) ||| 0x7f800000#32) <|
  cond ((((ASIF_BLOOM1_SINH >>> (((x &&& 0x7fffffff#32) * 0x9e3779b1#32) >>> 26).toNat) &&&
      (ASIF_BLOOM2_SINH >>> (((x &&& 0x7fffffff#32) * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64)
    (match search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 k)) 0#32)
        (some ((x &&& 0x80000000#32) ||| at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 k)) 1#32)) none) 11 with
      | some r => r
      | none => (x &&& 0x80000000#32) ||| o) ((x &&& 0x80000000#32) ||| o)

theorem or_cond (s a b : W) (c : Bool) : (s ||| cond c a b) = cond c (s ||| a) (s ||| b) := by cases c <;> rfl

theorem unfolded (x : W) : as_if_sinhf_cr x = body x (outcome (x &&& 0x7fffffff#32)) := by
  unfold outcome
  rw [body, or_cond, or_cond]
  rfl

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x39800000#32 = decide (x.toNat % 2^31 < 0x39800000) ∧
    BitVec.ule 0x42b2d4fd#32 (x &&& 0x7fffffff#32) = decide (0x42b2d4fd ≤ x.toNat % 2^31) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [BitVec.ule, mag_eq]; rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_sinhf_cr x = fadd x x := by
  rw [unfolded, body, (tests x).1, decide_eq_true h, cond_t]

theorem of_tiny {x : W} (h : x.toNat % 2^31 < 0x39800000) : as_if_sinhf_cr x = x := by
  obtain ⟨c1, c2, -⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

theorem of_high {x : W} (h1 : 0x42b2d4fd ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_sinhf_cr x = (x &&& 0x80000000#32) ||| 0x7f800000#32 := by
  obtain ⟨c1, c2, c3⟩ := tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_true h1, cond_t]

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (h1 : 0x39800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x42b2d4fd)
    (soft : (x &&& 0x7fffffff#32) ∉ hardWords) :
    as_if_sinhf_cr x = (x &&& 0x80000000#32) ||| outcome (x &&& 0x7fffffff#32) := by
  obtain ⟨c1, c2, c3⟩ := tests x
  have none : search (fun k => cond ((x &&& 0x7fffffff#32) == at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 k)) 0#32)
      (some ((x &&& 0x80000000#32) ||| at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 k)) 1#32)) none) 11 = none := by
    apply search_none
    intro i hi
    have ne : (x &&& 0x7fffffff#32) ≠ at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 11).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SINH (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, c3,
    decide_eq_false (by omega), cond_f, none]
  exact Bool.cond_self _ _

end AsIf.Sinh
