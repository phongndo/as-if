import AsIf.MathCore.NormPdfGrid
import AsIf.MathCore.ExpNegSqMain

/-! `as_if_norm_pdf_f_cr`: its branches, the inputs that are checked one by one, and the table of hard inputs. -/

namespace AsIf.NormPdf
open MathCore EFT.Lane Alg Grid
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)
open Exp (wordOf offset inCell precise pairOk cellOf units)
open ExpNegSq (Run expP expP_sound)
open Sweep (forceNat forceNat_eq)

variable {x : W} {α : Type}

/-- `-a^2/2` as a pair. -/
def halfSq (a : W) : DF :=
  DF.mk (fmul (fneg 0x3f000000#32) (asif_df_2prod a a).hi) (fmul (fneg 0x3f000000#32) (asif_df_2prod a a).lo)

/-- `1/√(2π)` as a pair. -/
def invS2p : DF := DF.mk 0x3ecc422a#32 0xb242bc9b#32

/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_mul (asif_exp_df_scaled (halfSq a)).1 invS2p) (asif_exp_df_scaled (halfSq a)).2

def bloom (x : W) : Bool :=
  ((((at1 ASIF_BLOOM1_NORM_PDF (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_NORM_PDF (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
    1#32) != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_NORM_PDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_NORM_PDF (BitVec.ofNat 32 k)) 1#32)) none) 20

def hardWords : List W := ASIF_HARD_NORM_PDF.map fun l => at1 l 0#32

attribute [local irreducible] fadd fmul fmaf fneg asif_df_2prod asif_df_mul asif_exp_df_scaled asif_mc_scale_df_pow2

theorem shape (x : W) : as_if_norm_pdf_f_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) 0x00000000#32
    (cond (BitVec.ult (mag x) 0x38800000#32) 0x3ecc422a#32
    (cond (BitVec.ule 0x41680000#32 (mag x)) 0x00000000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (mag x)) (main (mag x)))))) := by
  unfold as_if_norm_pdf_f_cr bloom lookup main halfSq invS2p mag
  generalize asif_exp_df_scaled = f
  generalize asif_mc_scale_df_pow2 = s
  rfl

/-! ### The branches -/

local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false])

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_norm_pdf_f_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem inf_false (h : (mag x).toNat < 0x7f800000) : (mag x == 0x7f800000#32) = false := by
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)

theorem eq_tiny (h : x.toNat % 2^31 < 0x38800000) : as_if_norm_pdf_f_cr x = 0x3ecc422a#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), inf_false (by omega), ult_t (by change _ < 0x38800000; omega)]
  rfl

theorem eq_zero (lo : 0x41680000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_norm_pdf_f_cr x = 0#32 := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega)]
  by_cases e : (mag x).toNat = 0x7f800000
  · rw [show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq e]
    rfl
  · rw [inf_false (by omega), ult_f (by change 0x38800000 ≤ _; omega), ule_t (by change 0x41680000 ≤ _; omega)]
    rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_NORM_PDF, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ hardWords) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 20).all fun i => hardWords.contains (at1 (at2 ASIF_HARD_NORM_PDF (BitVec.ofNat 32 i)) 0#32)) = true := by
    decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_NORM_PDF (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x38800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x41680000) :
    (∃ l ∈ ASIF_HARD_NORM_PDF, x = at1 l 0#32 ∧ as_if_norm_pdf_f_cr x = at1 l 1#32) ∨
    (x ∉ hardWords ∧ as_if_norm_pdf_f_cr x = main (mag x)) := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), inf_false (by omega), ult_f (by change 0x38800000 ≤ _; omega),
    ule_f (by change _ < 0x41680000; omega)]
  conds
  generalize main (mag x) = r
  by_cases h : x ∈ hardWords
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    conds
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> conds <;> rfl

/-- The table holds `-x` with `x`. -/
theorem neg_ok : hardWords.all (fun w => decide (2^31 ≤ w.toNat) || hardWords.contains (BitVec.ofNat 32 (w.toNat + 2^31))) = true := by
  decide +kernel

theorem soft_mag (h : x ∉ hardWords) : mag x ∉ hardWords := by
  intro hm
  apply h
  by_cases s : x.toNat < 2^31
  · have e : mag x = x := BitVec.eq_of_toNat_eq (by rw [mag_toNat]; omega)
    rwa [e] at hm
  · have e : x = BitVec.ofNat 32 ((mag x).toNat + 2^31) :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, mag_toNat]; have := x.isLt; omega)
    have k := List.all_eq_true.mp neg_ok (mag x) hm
    rw [Bool.or_eq_true, decide_eq_true_eq] at k
    have k := k.resolve_left (by rw [mag_toNat]; omega)
    rw [e]
    exact List.contains_iff_mem.mp k

/-! ### Inputs checked one by one -/

noncomputable def halfF (q : DF) (k : DF → α) : α :=
  forceWord (fneg 0x3f000000#32) fun c => mulF c q.hi fun h => mulF c q.lo fun l => k ⟨h, l⟩

theorem halfF_eq (a : W) (k : DF → α) : halfF (asif_df_2prod a a) k = k (halfSq a) := by
  simp only [halfF, forceWord_eq, mulF_eq]; rfl

/-- The exponent of `m/2^g`, `-m^2/2^(2g+1) - log √(2π)`, in units of `2^-160`. -/
def scaled (g m : Nat) : Int := -((m*m*2^(159-2*g) : Nat) : Int) - L160

/-- The input `m/2^g`, run through the code; its exponent is `scaled g m/2^160`. -/
noncomputable def pointOk (g m : Nat) : Bool :=
  forceWord (wordOf g m) fun x =>
  hardWords.contains x ||
  forceInt (scaled g m) fun s =>
  forceInt (cellOf 1 60 s) fun c =>
  inCell (offset 1 60 s c) && forceInt (precise 1 60 s c) fun P =>
  twoProdF x x fun q => halfF q fun q => expP q fun n h l => dfMulF ⟨h, l⟩ invS2p fun r => pairOk P (c/32) n r.hi r.lo

theorem point_sound {g m : Nat} (soft : wordOf g m ∉ hardWords) (h : pointOk g m = true) :
    ∃ c : Int, inCell (offset 1 60 (scaled g m) c) = true ∧ ∃ n : Int,
      (asif_exp_df_scaled (halfSq (wordOf g m))).2.toInt = n/64 ∧
      pairOk (precise 1 60 (scaled g m) c) (c/32) n
        (asif_df_mul (asif_exp_df_scaled (halfSq (wordOf g m))).1 invS2p).hi
        (asif_df_mul (asif_exp_df_scaled (halfSq (wordOf g m))).1 invS2p).lo = true := by
  simp only [pointOk, forceWord_eq, forceInt_eq, twoProdF_eq, halfF_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  obtain ⟨n, e, ok⟩ := expP_sound h.2
  rw [dfMulF_eq] at ok
  exact ⟨_, h.1, n, e, ok⟩

/-- The skipped inputs `i, ..., i+n-1` of a run. A block may pass the end of the run. -/
noncomputable def points (r : Run) (i n : Nat) : Bool :=
  ((r.skip.drop i).take n).all fun j => Nat.ble r.hi (r.lo + j) || pointOk r.g (r.lo + j)

theorem points_join {r : Run} {i n j m k : Nat} (h : points r i n = true) (g : points r j m = true)
    (ej : j = i+n) (ek : k = n+m) : points r i k = true := by
  subst ej ek
  unfold points at *
  rw [List.take_add, List.all_append, h, List.drop_drop, g]
  rfl

theorem of_points {r : Run} (h : points r 0 r.skip.length = true) {j : Nat} (hj : j ∈ r.skip)
    (hi : r.lo + j < r.hi) : pointOk r.g (r.lo + j) = true := by
  unfold points at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h j hj
  rw [Bool.or_eq_true, Nat.ble_eq] at h
  exact h.resolve_left (by omega)

/-- The input `m/2^g` lies in a checked run whose bound `2^e` holds. -/
def Located (g m : Nat) : Prop :=
  ∃ r : Run, swept r = true ∧ points r 0 r.skip.length = true ∧ r.g = g ∧ r.lo ≤ m ∧ m < r.hi ∧ r.e ≤ 7 ∧
    (r.hi-1)*(r.hi-1)*16777216 ≤ 2^(r.e+2*g+1)*16777215

/-- A hard input `x > 0` with the result `y`: the value lies between the midpoints next to `y`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let s := scaled g m
  let c := cellOf 1 60 s
  let P := precise 1 60 s c
  let K := c/32
  decide (2*g ≤ 80) && decide (0x00800000 ≤ x.toNat) && decide (x.toNat < 0x43800000) &&
  decide (m*m*2^(159-2*g) ≤ 127*2^160) && inCell (offset 1 60 s c) &&
  decide (y.toNat ≤ 0x7f800000) && decide (0 < y.toNat) && decide (-200 ≤ K) && decide (K ≤ 200) &&
  decide ((mid (y.toNat-1) : Int)*units (1550-K).toNat + units 1615 < P) &&
  decide (P + units 1615 < (mid y.toNat : Int)*units (1550-K).toNat)

theorem hard_ok : (ASIF_HARD_NORM_PDF.all fun l => hardOk (mag (at1 l 0#32)) (at1 l 1#32)) = true := by
  decide +kernel

end AsIf.NormPdf
