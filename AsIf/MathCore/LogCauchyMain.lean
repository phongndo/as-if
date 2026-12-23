import AsIf.MathCore.AtanMain
import AsIf.MathCore.AsinhLog

/-! `as_if_log_cauchy_pdff_cr`: its branches. The result is `-(log π + log (1+x^2))`. -/

namespace AsIf.LogCauchy
open MathCore EFT EFT.Lane Alg
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W}

/-- `log π` as the C function stores it. -/
def piPair : DF := ⟨0x3f928682#32, 0x330e7a1c#32⟩

/-- `1+a^2`. -/
def den (a : W) : DF := asif_df_add_f (asif_df_2prod a a) 0x3f800000#32
def twice (l : DF) : DF := ⟨fmul 0x40000000#32 l.hi, fmul 0x40000000#32 l.lo⟩

/-- The pair for `log π + log (1+a^2)`. From `2^57` on it is `log π + 2*log a`. -/
def total (a : W) : DF :=
  cond (BitVec.ule 0x5c000000#32 a) (asif_df_add piPair (twice (asif_log_df ⟨a, 0#32⟩ 0#32)))
    (asif_df_add piPair (asif_log_df (den a) 0#32))

/-- The rounded pair. The result is its negation. -/
def sum (a : W) : W := fadd (total a).hi (total a).lo

def bloom (x : W) : Bool :=
  let h1 := (x * 0x9e3779b1#32) >>> 24
  let h2 := (x * 0x85ebca6b#32) >>> 24
  (((at1 ASIF_BLOOM1_LOG_CAUCHY_PDF (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_LOG_CAUCHY_PDF (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32 != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG_CAUCHY_PDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_LOG_CAUCHY_PDF (BitVec.ofNat 32 k)) 1#32)) none) 96

/-- The text of the C function after its table. -/
def raw (a : W) : W :=
  cond (BitVec.ule 0x5c000000#32 a)
    (fneg (fadd (asif_df_add piPair (twice (asif_log_df ⟨a, 0#32⟩ 0#32))).hi
      (asif_df_add piPair (twice (asif_log_df ⟨a, 0#32⟩ 0#32))).lo))
    (fneg (fadd (asif_df_add piPair (asif_log_df (den a) 0#32)).hi (asif_df_add piPair (asif_log_df (den a) 0#32)).lo))

theorem raw_eq (a : W) : raw a = fneg (sum a) := by
  unfold raw sum total
  cases BitVec.ule 0x5c000000#32 a <;> rfl

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg asif_df_add asif_df_add_f asif_df_2prod asif_log_df search at1 at2 in
theorem shape (x : W) : as_if_log_cauchy_pdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) 0xff800000#32
    (cond (BitVec.ult (mag x) 0x39000000#32) 0xbf928682#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => raw (mag x)) (raw (mag x))))) := by
  rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_log_cauchy_pdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) : as_if_log_cauchy_pdff_cr x = 0xff800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h,
    show BitVec.ult 0x7f800000#32 0x7f800000#32 = false by decide, cond_f,
    show ((0x7f800000#32 : W) == 0x7f800000#32) = true by decide, cond_t]

theorem eq_tiny (h : x.toNat % 2^31 < 0x39000000) : as_if_log_cauchy_pdff_cr x = 0xbf928682#32 := by
  rw [← mag_toNat] at h
  have z : (mag x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_t (by change _ < 0x39000000; omega)]
  rfl

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_LOG_CAUCHY_PDF.map fun l => at1 l 0#32

theorem lookup_hit : ∀ l ∈ ASIF_HARD_LOG_CAUCHY_PDF, bloom (at1 l 0#32) = true ∧
    lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss (h : x ∉ hardWords) : lookup x = none :=
  Alg.table_none 96 h (by decide +kernel)

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    (∃ l ∈ ASIF_HARD_LOG_CAUCHY_PDF, x = at1 l 0#32 ∧ as_if_log_cauchy_pdff_cr x = at1 l 1#32) ∨
    (x ∉ hardWords ∧ as_if_log_cauchy_pdff_cr x = fneg (sum (mag x))) := by
  rw [← mag_toNat] at lo hi
  have z : (mag x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at hi; exact absurd hi (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_f (by change 0x39000000 ≤ _; omega)]
  by_cases h : x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h, raw_eq]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> rfl

theorem total_far {a : W} (h : 0x5c000000 ≤ a.toNat) :
    total a = asif_df_add piPair (twice (asif_log_df ⟨a, 0#32⟩ 0#32)) := by
  unfold total; rw [ule_t (by change 0x5c000000 ≤ _; omega)]; rfl
theorem total_near {a : W} (h : a.toNat < 0x5c000000) : total a = asif_df_add piPair (asif_log_df (den a) 0#32) := by
  unfold total; rw [ule_f (by change _ < 0x5c000000; omega)]; rfl

/-! ### The arithmetic for the kernel -/

variable {α : Type}

noncomputable def denF (a : W) (f : DF → α) : α := twoProdF a a fun q => dfAddWordF q 0x3f800000#32 f
noncomputable def twiceF (l : DF) (f : DF → α) : α :=
  mulF 0x40000000#32 l.hi fun h => mulF 0x40000000#32 l.lo fun l => f ⟨h, l⟩
noncomputable def totalF (a : W) (f : DF → α) : α :=
  cond (BitVec.ule 0x5c000000#32 a) (Asinh.logF ⟨a, 0#32⟩ 0#32 fun l => twiceF l fun l => dfAddF piPair l f)
    (denF a fun d => Asinh.logF d 0#32 fun l => dfAddF piPair l f)
noncomputable def sumF (a : W) (f : W → α) : α := totalF a fun s => addF s.hi s.lo f

theorem sumF_eq (a : W) (f : W → α) : sumF a f = f (sum a) := by
  simp only [sumF, totalF, denF, twiceF, twoProdF_eq, dfAddWordF_eq, Asinh.logF_eq, mulF_eq, dfAddF_eq, addF_eq]
  unfold sum total twice den
  cases BitVec.ule 0x5c000000#32 a <;> rfl

end AsIf.LogCauchy
