import AsIf.MathCore.AtOverMain
import AsIf.MathCore.AtanpiMain
import AsIf.MathCore.CauchyCore

/-! `as_if_cauchy_cdff_cr`: its branches. `a` is the magnitude of the input. -/

namespace AsIf.CauchyCdf
open MathCore EFT.Lane Alg
open Atan (mag mag_toNat ult_t ult_f ule_t ule_f inverse)
open Atanpi (invPair)
open Cauchy (p0 p1 p2)

variable {x : W}

/-- `arctan(a)/π`. -/
def turn (a : W) : DF := asif_df_mul (asif_atan_pos_df a) invPair

/-- `1/2 + arctan(a)/π`. -/
def upper (a : W) : W := fadd (asif_df_add_f (turn a) 0x3f000000#32).hi (asif_df_add_f (turn a) 0x3f000000#32).lo
/-- `1/2 - arctan(a)/π`, for `a < 8`. -/
def lower (a : W) : W :=
  fadd (asif_df_add_f ⟨fneg (turn a).hi, fneg (turn a).lo⟩ 0x3f000000#32).hi
    (asif_df_add_f ⟨fneg (turn a).hi, fneg (turn a).lo⟩ 0x3f000000#32).lo

/-- `arctan(1/a)/π` from the series, for `8 ≤ a < 2^28`. -/
def series (a : W) : DF :=
  asif_df_mul (asif_df_mul (inverse a) (AtOver.tail (asif_df_mul (inverse a) (inverse a)))) invPair

/-- The three digits of `1/(π*d)`. -/
def thirds (d : W) : W × W × W :=
  let q1 := fdiv p0 d
  let t := asif_df_2sum (fmaf (fneg q1) d p0) p1
  let q2 := fdiv t.hi d
  (q1, q2, fdiv (fadd (fadd (fmaf (fneg q2) d t.hi) t.lo) p2) d)

/-- `1/(π*a)` for `2^28 ≤ a < 2^63`. -/
def quot (a : W) : W := asif_mc_rto_add3 (thirds a).1 (thirds a).2.1 (thirds a).2.2
/-- From `2^63` the divisor and the quotient are scaled by `2^-64`. -/
def quotDown (a : W) : W := fmul (quot (fmul a 0x1f800000#32)) 0x1f800000#32
/-- From `2^123` the result may be subnormal. -/
def quotLast (a : W) : W :=
  let q := thirds (fmul a 0x1f800000#32)
  asif_mc_scale_df_pow2 ⟨(asif_df_2sum q.1 q.2.1).hi, fadd (asif_df_2sum q.1 q.2.1).lo q.2.2⟩ (-64#32)

/-- `arctan(1/a)/π`, for `a ≥ 8`. -/
def left (a : W) : W :=
  cond (BitVec.ule 0x4d800000#32 a)
    (cond (BitVec.ule 0x7d000000#32 a) (quotLast a) (cond (BitVec.ule 0x5f000000#32 a) (quotDown a) (quot a)))
    (fadd (series a).hi (series a).lo)

def neg (x : W) : Bool := (x >>> 31) != 0

def next (x : W) : W :=
  cond (neg x) (cond (flt (mag x) 0x41000000#32) (lower (mag x)) (left (mag x))) (upper (mag x))

def bloom (x : W) : Bool :=
  let h1 := (x * 0x9e3779b1#32) >>> 24
  let h2 := (x * 0x85ebca6b#32) >>> 24
  (((at1 ASIF_BLOOM1_CAUCHY_CDF (h1 >>> 5)) >>> (h1 &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_CAUCHY_CDF (h2 >>> 5)) >>> (h2 &&& 31#32).toNat)) &&& 1#32 != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_CAUCHY_CDF (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_CAUCHY_CDF (BitVec.ofNat 32 k)) 1#32)) none) 31

/-- The C function after its table. -/
def raw (x : W) : W :=
  cond ((!(neg x)) || (flt (mag x) 0x41000000#32))
    (let r := cond (neg x) (asif_df_add_f ⟨fneg (turn (mag x)).hi, fneg (turn (mag x)).lo⟩ 0x3f000000#32)
      (asif_df_add_f (turn (mag x)) 0x3f000000#32)
    fadd r.hi r.lo) <|
  cond (BitVec.ule 0x4d800000#32 (mag x))
    (let q := thirds (cond (BitVec.ule 0x5f000000#32 (mag x)) (fmul (mag x) 0x1f800000#32) (mag x))
    cond (BitVec.ule 0x7d000000#32 (mag x))
      (asif_mc_scale_df_pow2 ⟨(asif_df_2sum q.1 q.2.1).hi, fadd (asif_df_2sum q.1 q.2.1).lo q.2.2⟩ (-64#32))
      (cond (BitVec.ule 0x5f000000#32 (mag x)) (fmul (asif_mc_rto_add3 q.1 q.2.1 q.2.2) 0x1f800000#32)
        (asif_mc_rto_add3 q.1 q.2.1 q.2.2)))
    (fadd (series (mag x)).hi (series (mag x)).lo)

theorem ule_mono {a b c : W} (h : c.toNat ≤ b.toNat) (t : BitVec.ule b a = true) : BitVec.ule c a = true := by
  rw [BitVec.ule, decide_eq_true_eq] at t ⊢
  omega

theorem raw_eq (x : W) : raw x = next x := by
  unfold raw next left quotLast quotDown quot upper lower
  generalize mag x = a
  have m := ule_mono (a := a) (b := 0x7d000000#32) (c := 0x5f000000#32) (by decide)
  cases neg x <;> cases flt a 0x41000000#32 <;> cases BitVec.ule 0x4d800000#32 a <;>
    cases h : BitVec.ule 0x7d000000#32 a <;> cases h' : BitVec.ule 0x5f000000#32 a <;>
      first | rfl | (rw [m h] at h'; cases h')

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg flt asif_df_add asif_df_add_f asif_df_mul
  asif_df_mul_f asif_df_div asif_df_2sum asif_mc_rto_add3 asif_mc_scale_df_pow2 asif_atan_pos_df in
theorem shape (x : W) : as_if_cauchy_cdff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0x7f800000#32) (cond (neg x) 0#32 0x3f800000#32)
    (cond (BitVec.ult (mag x) 0x32000000#32) 0x3f000000#32
    (cond ((!(neg x)) && BitVec.ule 0x4c000000#32 (mag x)) 0x3f800000#32
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => next x) (next x))))) := by
  rw [← raw_eq]
  rfl

theorem neg_eq (x : W) : neg x = decide (2^31 ≤ x.toNat) := by
  have := x.isLt
  unfold neg
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  change ¬ _ = 0 ↔ _
  omega

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_cauchy_cdff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_infinity (h : x.toNat % 2^31 = 0x7f800000) : as_if_cauchy_cdff_cr x = cond (neg x) 0#32 0x3f800000#32 := by
  rw [← mag_toNat] at h
  rw [shape, show mag x = 0x7f800000#32 from BitVec.eq_of_toNat_eq h,
    show BitVec.ult 0x7f800000#32 0x7f800000#32 = false by decide, cond_f,
    show ((0x7f800000#32 : W) == 0x7f800000#32) = true by decide, cond_t]

theorem not_inf (h : x.toNat % 2^31 < 0x7f800000) : BitVec.ult 0x7f800000#32 (mag x) = false ∧
    (mag x == 0x7f800000#32) = false := by
  rw [← mag_toNat] at h
  refine ⟨ult_f (by change _ ≤ 0x7f800000; omega), ?_⟩
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact absurd h (by decide)

theorem eq_tiny (h : x.toNat % 2^31 < 0x32000000) : as_if_cauchy_cdff_cr x = 0x3f000000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  rw [← mag_toNat] at h
  rw [shape, i, j, ult_t (by change _ < 0x32000000; omega)]
  rfl

theorem eq_large (pos : x.toNat < 2^31) (lo : 0x4c000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) :
    as_if_cauchy_cdff_cr x = 0x3f800000#32 := by
  obtain ⟨i, j⟩ := not_inf (x := x) (by omega)
  have m := mag_toNat x
  rw [shape, i, j, ult_f (by change 0x32000000 ≤ _; omega), neg_eq, decide_eq_false (by omega),
    ule_t (by change 0x4c000000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_CAUCHY_CDF, bloom (at1 l 0#32) = true ∧
    lookup (at1 l 0#32) = some (at1 l 1#32) := by decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_CAUCHY_CDF.map fun l => at1 l 0#32) : lookup x = none :=
  Alg.table_none 31 h (by decide +kernel)

/-- The table entry of the input, or the computed result. -/
theorem eq_next (lo : 0x32000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000)
    (side : x.toNat < 0x4c000000 ∨ 2^31 ≤ x.toNat) :
    (∃ l ∈ ASIF_HARD_CAUCHY_CDF, x = at1 l 0#32 ∧ as_if_cauchy_cdff_cr x = at1 l 1#32) ∨
    ((x ∉ ASIF_HARD_CAUCHY_CDF.map fun l => at1 l 0#32) ∧ as_if_cauchy_cdff_cr x = next x) := by
  obtain ⟨i, j⟩ := not_inf (x := x) hi
  have m := mag_toNat x
  have c : ((!(neg x)) && BitVec.ule 0x4c000000#32 (mag x)) = false := by
    rw [neg_eq]
    rcases side with s | s
    · rw [ule_f (by change _ < 0x4c000000; omega), Bool.and_false]
    · rw [decide_eq_true s]; rfl
  rw [shape, i, j, ult_f (by change 0x32000000 ≤ _; omega), c]
  by_cases h : x ∈ ASIF_HARD_CAUCHY_CDF.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom x <;> rfl

end AsIf.CauchyCdf
