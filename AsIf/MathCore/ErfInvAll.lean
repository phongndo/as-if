import AsIf.MathCore.ErfcInvAll
import AsIf.MathCore.ErfInvPoints1
import AsIf.MathCore.ErfInvPoints2

/-! The checks of `erfinvf`, and its branches. The midpoints are the ones of `erfcinvf`. -/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Alg Packed Grid Mills
open ErfcInv (side midStrips quarter)
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

theorem i_runs : ∀ s ∈ midStrips, s.runs side iCode = true := by
  have h : (midStrips.all fun s => s.runs side iCode) = true := by
    unfold midStrips
    simp only [List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i_runs0, i_runs1⟩, i_runs2⟩, i_runs3⟩, i_runs4⟩, i_runs5⟩,
      i_runs6⟩, i_runs7⟩, i_runs8⟩, i_runs9⟩, i_runs10⟩, i_runs11⟩, i_runs12⟩, i_runs13⟩, i_runs14⟩, i_runs15⟩,
      i_runs16⟩, i_runs17⟩, i_runs18⟩, i_runs19⟩, i_runs20⟩, i_runs21⟩, i_runs22⟩, i_runs23⟩, i_runs24⟩,
      i_runs25⟩, i_runs26⟩, i_runs27⟩, i_runs28⟩, i_runs29⟩, i_runs30⟩, i_runs31⟩, i_runs32⟩, i_runs33⟩,
      i_runs34⟩, i_runs35⟩, i_runs36⟩
  exact List.all_eq_true.mp h

/-- The entries of the table. The row for the input `a` holds `1 - a`. -/
def iRows : List (Nat × Strip) := [
  (35184363183511, ⟨47, 0, 45, 0, 0, ⟨15784270, 2, 46, 0, 0, 0, 0, 0, []⟩⟩),
  (35184356250168, ⟨46, 0, 45, 0, 0, ⟨14036650, 2, 46, 0, 0, 0, 0, 0, []⟩⟩),
  (17592169287424, ⟨45, 0, 44, 0, 0, ⟨14850496, 2, 45, 0, 0, 0, 0, 0, []⟩⟩),
  (34347515697, ⟨36, 0, 35, 0, 0, ⟨10832060, 2, 36, 0, 0, 0, 0, 0, []⟩⟩),
  (17165609951, ⟨35, 0, 34, 0, 0, ⟨12636918, 2, 35, 0, 0, 0, 0, 0, []⟩⟩),
  (56047577, ⟨27, 5, 26, 0, 0, ⟨9873592, 2, 26, 0, 0, 0, 0, 0, []⟩⟩)]
theorem iRows_exact : (iRows.all fun r => r.2.exact side r.1) = true := by decide +kernel
/-- The input `a` with the result `t` is the row `r`. -/
def iRowOk (a t : W) (r : Nat × Strip) : Bool :=
  Nat.blt a.toNat 0x3f400000 && Nat.ble r.1 (2^r.2.H) && decide (val a = (((2^r.2.H-r.1)*2^(149-r.2.H) : Nat) : Int)) &&
    Nat.beq t.toNat ((150-r.2.g)*2^23+r.2.band.lo+1)
theorem iRows_ok : ∀ k < 6, iRowOk (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32)
    (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 1#32) (iRows.getD k quarter) = true := by decide +kernel

theorem iHard_mem {k : Nat} (hk : k < 6) : at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32 ∈ iHard := by
  have all : ∀ k < 6, iHard.contains (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32) = true := by decide +kernel
  exact List.contains_iff_mem.mp (all k hk)

variable {x : W}

/-- The tests before the table. -/
theorem i_inner (z : x.toNat % 2^31 ≠ 0) (one : x.toNat % 2^31 < 0x3f800000) : as_if_erfinvf_cr x =
    cond (iBloom (mag x)) (match iLookup (sign x) (mag x) with
      | some r => r
      | none => sign x ||| iMain (mag x)) (sign x ||| iMain (mag x)) := by
  have m := mag_toNat x
  have c1 : (mag x == 0x3f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at m; change 0x3f800000 = _ at m; omega
  have c2 : (mag x == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at m; change 0 = _ at m; omega
  -- Without the `cond`s first: `rfl` would compare `false` with the filter and evaluate it.
  rw [iShape, ult_f (by change _ ≤ 0x3f800000; omega), c1, c2, Bool.cond_false, Bool.cond_false, Bool.cond_false]
  cases iBloom (mag x)
  · rfl
  · cases iLookup (sign x) (mag x) <;> rfl

theorem search_at {ρ : Type} {f : Nat → Option ρ} {r : ρ} {k n : Nat} (hk : k < n) (h : ∀ i < k, f i = none) (e : f k = some r) :
    search f n = some r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [search]
    rcases Nat.lt_or_ge k n with c | c
    · rw [ih c]
    · have : n = k := by omega
      rw [this, search_none h]; exact e

/-- An entry is found. -/
theorem i_hit (h : mag x ∈ iHard) : ∃ r ∈ iRows, ∃ t, iRowOk (mag x) t r = true ∧ as_if_erfinvf_cr x = sign x ||| t := by
  obtain ⟨k, hk, e⟩ : ∃ k < 6, mag x = at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32 := by
    have all : (iHard.all fun x => (List.range 6).any fun k => x == at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32) = true := by
      decide +kernel
    obtain ⟨k, hk, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ h)
    exact ⟨k, List.mem_range.mp hk, eq_of_beq e⟩
  have len : iRows.length = 6 := by decide +kernel
  have range : ∀ k < 6, (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32).toNat ≠ 0 ∧
      (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32).toNat < 0x3f800000 ∧
      iBloom (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32) = true := by decide +kernel
  have differ : ∀ k < 6, ∀ j < 6, k ≠ j → (at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 0#32 ==
      at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 j)) 0#32) = false := by decide +kernel
  have found : iLookup (sign x) (mag x) = some (sign x ||| at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 k)) 1#32) := by
    unfold iLookup
    refine search_at hk (fun j hj => ?_) ?_
    · rw [e, differ k hk j (by omega) (by omega)]; rfl
    · rw [e, beq_self_eq_true]; rfl
  obtain ⟨r0, r1, r2⟩ := range k hk
  rw [← e] at r0 r1 r2
  rw [mag_toNat] at r0 r1
  refine ⟨iRows.getD k quarter, ?_, _, by rw [e]; exact iRows_ok k hk, ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < iRows.length by omega)]; exact List.getElem_mem _
  · rw [i_inner r0 r1, r2, Bool.cond_true, found]

/-- Other inputs are computed. -/
theorem i_miss (h : mag x ∉ iHard) (z : x.toNat % 2^31 ≠ 0) (one : x.toNat % 2^31 < 0x3f800000) :
    as_if_erfinvf_cr x = sign x ||| iMain (mag x) := by
  have none : iLookup (sign x) (mag x) = none := by
    refine search_none fun i hi => ?_
    have ne : mag x ≠ at1 (at2 ASIF_HARD_ERFINV (BitVec.ofNat 32 i)) 0#32 := fun e => h (e ▸ iHard_mem hi)
    rw [beq_eq_false_iff_ne.mpr ne]; rfl
  rw [i_inner z one, none]
  cases iBloom (mag x) <;> rfl

theorem i_zero (h : x.toNat % 2^31 = 0) : as_if_erfinvf_cr x = x := by
  have e : mag x = 0#32 := BitVec.eq_of_toNat_eq (by rw [mag_toNat, h]; rfl)
  rw [iShape, e]; rfl
theorem i_outside (h : 0x3f800000 < x.toNat % 2^31) : as_if_erfinvf_cr x = 0x7fc00000#32 := by
  rw [iShape, ult_t (by rw [mag_toNat]; exact h)]; rfl

end AsIf.ErfInv
