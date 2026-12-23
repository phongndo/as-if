import AsIf.MathCore.ExpNegSqGrid
import AsIf.MathCore.ExpMain
import AsIf.MathCore.AtanMain
import AsIf.MathCore.AlgTools

/-! `as_if_exp_neg_sqf_cr`: its branches, the inputs that are checked one by one, and the table of hard inputs. -/

namespace AsIf.ExpNegSq
open MathCore EFT.Lane Alg Grid
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f)
open Exp (wordOf offset inCell precise pairOk cellOf units powerFast)
open Sweep (forceNat forceNat_eq)

variable {x : W} {α : Type}

/-- `-a^2` as a pair. -/
def minusSq (a : W) : DF := DF.mk (fneg (asif_df_2prod a a).hi) (fneg (asif_df_2prod a a).lo)

/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W := asif_mc_scale_df_pow2 (asif_exp_df_scaled (minusSq a)).1 (asif_exp_df_scaled (minusSq a)).2

def bloom (x : W) : Bool :=
  ((((at1 ASIF_BLOOM1_EXP_NEG_SQ (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_EXP_NEG_SQ (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&&
    1#32) != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP_NEG_SQ (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_EXP_NEG_SQ (BitVec.ofNat 32 k)) 1#32)) none) 18

def hardWords : List W := ASIF_HARD_EXP_NEG_SQ.map fun l => at1 l 0#32

attribute [local irreducible] fadd fmul fmaf fneg asif_df_2prod asif_exp_df_scaled asif_mc_scale_df_pow2

theorem shape (x : W) : as_if_exp_neg_sqf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (BitVec.ult (mag x) 0x39000000#32) 0x3f800000#32
    (cond ((mag x == 0x7f800000#32) || BitVec.ule 0x41233333#32 (mag x)) 0x00000000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => main (mag x)) (main (mag x))))) := by
  unfold as_if_exp_neg_sqf_cr bloom lookup main minusSq mag
  generalize asif_exp_df_scaled = f
  generalize asif_mc_scale_df_pow2 = s
  rfl

/-! ### The branches -/

local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false])

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_exp_neg_sqf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_one (h : x.toNat % 2^31 < 0x39000000) : as_if_exp_neg_sqf_cr x = 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_t (by change _ < 0x39000000; omega)]
  rfl

theorem eq_zero (lo : 0x41233333 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_exp_neg_sqf_cr x = 0#32 := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x39000000 ≤ _; omega),
    ule_t (by change 0x41233333 ≤ _; omega), Bool.or_true]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_EXP_NEG_SQ, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel

theorem lookup_miss (h : x ∉ hardWords) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 18).all fun i => hardWords.contains (at1 (at2 ASIF_HARD_EXP_NEG_SQ (BitVec.ofNat 32 i)) 0#32)) = true := by
    decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_EXP_NEG_SQ (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x41233333) :
    (∃ l ∈ ASIF_HARD_EXP_NEG_SQ, x = at1 l 0#32 ∧ as_if_exp_neg_sqf_cr x = at1 l 1#32) ∨
    (x ∉ hardWords ∧ as_if_exp_neg_sqf_cr x = main (mag x)) := by
  rw [← mag_toNat] at lo hi
  have z : (mag x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro e; rw [e] at hi; exact absurd hi (by decide)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x39000000 ≤ _; omega), z,
    ule_f (by change _ < 0x41233333; omega), Bool.or_false]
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

/-- `asif_exp_df_scaled` at a pair. `f` receives the exponent times 64 and the pair. -/
noncomputable def expP (a : DF) (f : Int → W → W → Bool) : Bool :=
  runFast 9 11 Exp.reduction [a.lo, a.hi] 2 fun th tl => powerFast th tl f

theorem expP_sound {a : DF} {f : Int → W → W → Bool} (h : expP a f = true) :
    ∃ n : Int, (asif_exp_df_scaled a).2.toInt = n/64 ∧
      f n (asif_exp_df_scaled a).1.hi (asif_exp_df_scaled a).1.lo = true := by
  have c : (Exp.reduction.map width).sum = 10 := by decide +kernel
  unfold expP at h
  rw [runFast_eq (n := 2) Exp.reduction _ rfl (by decide +kernel) (by simp [run_length, c]) (by simp [run_length, c]),
    show [a.lo, a.hi].reverse = [a.hi, a.lo] from rfl] at h
  obtain ⟨n, -, e, ok⟩ := Exp.powerFast_sound (t := Exp.product a) h
  rw [Exp.core_eq]
  exact ⟨n, e, ok⟩

/-- The input `m/2^g`: its exponent `-m^2/2^(2g)` is `s*base/2^160` with `s = -m^2`, `base = 2^(160-2g)`. -/
noncomputable def pointOk (g m : Nat) : Bool :=
  forceWord (wordOf g m) fun x =>
  hardWords.contains x ||
  forceNat (2^(160-2*g)) fun base =>
  forceInt (-((m*m : Nat) : Int)) fun s =>
  forceInt (cellOf base 60 s) fun c =>
  inCell (offset base 60 s c) && forceInt (precise base 60 s c) fun P =>
  twoProdF x x fun q => dfNegF q fun q => expP q (pairOk P (c/32))

theorem point_sound {g m : Nat} (soft : wordOf g m ∉ hardWords) (h : pointOk g m = true) :
    ∃ c : Int, inCell (offset (2^(160-2*g)) 60 (-((m*m : Nat) : Int)) c) = true ∧ ∃ n : Int,
      (asif_exp_df_scaled (minusSq (wordOf g m))).2.toInt = n/64 ∧
      pairOk (precise (2^(160-2*g)) 60 (-((m*m : Nat) : Int)) c) (c/32) n
        (asif_exp_df_scaled (minusSq (wordOf g m))).1.hi (asif_exp_df_scaled (minusSq (wordOf g m))).1.lo = true := by
  simp only [pointOk, forceWord_eq, forceInt_eq, forceNat_eq, twoProdF_eq, dfNegF_eq, Bool.or_eq_true,
    Bool.and_eq_true] at h
  have h := h.resolve_left fun m => soft (List.contains_iff_mem.mp m)
  obtain ⟨n, e, ok⟩ := expP_sound h.2
  exact ⟨_, h.1, n, e, ok⟩

/-- The skipped inputs `i, ..., i+n-1` of a run. A block may pass the end of the run. -/
noncomputable def Run.points (r : Run) (i n : Nat) : Bool :=
  ((r.skip.drop i).take n).all fun j => Nat.ble r.hi (r.lo + j) || pointOk r.g (r.lo + j)

theorem Run.points_join {r : Run} {i n j m k : Nat} (h : r.points i n = true) (g : r.points j m = true)
    (ej : j = i+n) (ek : k = n+m) : r.points i k = true := by
  subst ej ek
  unfold Run.points at *
  rw [List.take_add, List.all_append, h, List.drop_drop, g]
  rfl

theorem Run.of_points {r : Run} (h : r.points 0 r.skip.length = true) {j : Nat} (hj : j ∈ r.skip)
    (hi : r.lo + j < r.hi) : pointOk r.g (r.lo + j) = true := by
  unfold Run.points at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h j hj
  rw [Bool.or_eq_true, Nat.ble_eq] at h
  exact h.resolve_left (by omega)

/-- The input `m/2^g` lies in a checked run whose bound `2^e` holds. -/
def Located (g m : Nat) : Prop :=
  ∃ r : Run, r.swept = true ∧ r.points 0 r.skip.length = true ∧ r.g = g ∧ r.lo ≤ m ∧ m < r.hi ∧ r.e ≤ 7 ∧
    (r.hi-1)*(r.hi-1)*16777216 ≤ 2^(r.e+2*g)*16777215

/-- A hard input `x > 0` with the result `y`: the value lies between the midpoints next to `y`. -/
def hardOk (x y : W) : Bool :=
  let g := 150 - x.toNat / 2^23
  let m : Nat := 2^23 + x.toNat % 2^23
  let base := 2^(160-2*g)
  let s : Int := -((m*m : Nat) : Int)
  let c := cellOf base 60 s
  let P := precise base 60 s c
  let K := c/32
  decide (2*g ≤ 80) && decide (0x00800000 ≤ x.toNat) && decide (x.toNat < 0x43800000) && decide (m*m*base ≤ 2^167) &&
  inCell (offset base 60 s c) &&
  decide (y.toNat ≤ 0x7f800000) && decide (0 < y.toNat) && decide (-200 ≤ K) && decide (K ≤ 200) &&
  decide ((mid (y.toNat-1) : Int)*units (1550-K).toNat + units 1615 < P) &&
  decide (P + units 1615 < (mid y.toNat : Int)*units (1550-K).toNat)

theorem hard_ok : (ASIF_HARD_EXP_NEG_SQ.all fun l => hardOk (mag (at1 l 0#32)) (at1 l 1#32)) = true := by
  decide +kernel

end AsIf.ExpNegSq
