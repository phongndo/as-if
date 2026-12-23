import AsIf.MathCore.ErffPoly
import AsIf.MathCore.AtanMain
import AsIf.MathCore.SinpiTiny

/-! `as_if_erff_cr`: its branches, and a fast evaluation of its double-word result. -/

namespace AsIf.Erf
open MathCore EFT.Lane Alg
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W} {α : Type}

/-- `a*P(a^2)`, for `a < 1/2`. -/
def headSum (a : W) : DF :=
  asif_df_mul_f (horner (fun p => asif_df_mul p (asif_df_2prod a a)) headT) a

/-- The segment of `a`, from 0 to 6. -/
def segNo (a : W) : W :=
  let seg : W := toInt (fmul a 0x40000000#32) - 1#32
  let seg := cond (BitVec.slt seg 0#32) 0#32 seg
  cond (BitVec.slt 6#32 seg) 6#32 seg

/-- The loop of the C code over row `s` of its table. -/
def rowSum (s u : W) : DF :=
  loop (fun k p =>
    let i : W := 10#32 - BitVec.ofNat 32 k
    asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI s) i) (at1 (at2 ASIF_ERF_SEG_LO s) i)) (asif_df_mul_f p u)) 11
    (DF.mk (at1 (at2 ASIF_ERF_SEG_HI s) 11#32) (at1 (at2 ASIF_ERF_SEG_LO s) 11#32))

/-- `P(a - c)`, for the segment `s` with the center `c`. -/
def segSum (s : W) (a : W) : DF := rowSum s (fsub a (at1 ASIF_ERF_SEG_M s))

/-- The magnitude for `a < 2^-25`. -/
def tinyOf (a : W) : W := asif_mc_scale_df_pow2
  (asif_df_mul_f (DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32)) (Sincos.splitOf a).1) (Sincos.splitOf a).2

/-- The magnitude before the table of hard inputs is consulted. -/
def main (a : W) : W :=
  cond (BitVec.ult a 0x3f000000#32)
    (cond (BitVec.ult a 0x33000000#32) (tinyOf a) (fadd (headSum a).hi (headSum a).lo))
    (fadd (segSum (segNo a) a).hi (segSum (segNo a) a).lo)

set_option linter.unusedVariables false in
/-- The text of the C function after its table. -/
def raw (sign ax : W) : W :=
  let fx : W := ax
  let out_mag : W := default
  let next2 := fun out_mag => (sign ||| out_mag)
  cond (BitVec.ult ax 0x3f000000#32)
      (cond (BitVec.ult ax 0x33000000#32)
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
          let p : DF := (asif_df_mul_f (DF.mk (at1 ASIF_ERF0_HI 0#32) (at1 ASIF_ERF0_LO 0#32)) sx)
          (sign ||| (asif_mc_scale_df_pow2 p k_shift)))
        <|
      let x2 : DF := (asif_df_2prod fx fx)
      let p : DF := (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32))
      let p := loop (fun k p =>
          let i : W := 9#32 - BitVec.ofNat 32 k
          let p := (asif_df_add (DF.mk (at1 ASIF_ERF0_HI i) (at1 ASIF_ERF0_LO i)) (asif_df_mul p x2))
          p
        ) 10 p
      let res : DF := (asif_df_mul_f p fx)
      let out_mag := (fadd res.hi res.lo)
      next2 out_mag)
    <|
  let seg : W := ((toInt (fmul fx 0x40000000#32)) - 1#32)
  let seg :=
    cond (BitVec.slt seg 0#32)
      (let seg := 0#32
      seg)
      (seg)
  let seg :=
    cond (BitVec.slt 6#32 seg)
      (let seg := 6#32
      seg)
      (seg)
  let u : W := (fsub fx (at1 ASIF_ERF_SEG_M seg))
  let p : DF := (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) 11#32) (at1 (at2 ASIF_ERF_SEG_LO seg) 11#32))
  let p := loop (fun k p =>
      let i : W := 10#32 - BitVec.ofNat 32 k
      let p := (asif_df_add (DF.mk (at1 (at2 ASIF_ERF_SEG_HI seg) i) (at1 (at2 ASIF_ERF_SEG_LO seg) i)) (asif_df_mul_f p u))
      p
    ) 11 p
  let out_mag := (fadd p.hi p.lo)
  next2 out_mag

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_ERF >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ERF >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (s a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_ERF (BitVec.ofNat 32 k)) 0#32)
    (some (s ||| at1 (at2 ASIF_HARD_ERF (BitVec.ofNat 32 k)) 1#32)) none) 5

/-! The arithmetic of the segments, for integers `v` in place of the values of words. -/

theorem twice (v : Int) : v*2^150 = 2*v*2^149 := by omega
theorem half_index {v : Int} {s : Nat} (lo : ((s:Int)+1)*2^148 ≤ v) (hi : v < ((s:Int)+2)*2^148) :
    (2*v).tdiv (2^149) = (s:Int)+1 := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  omega
theorem seg_size {v : Int} {s m e : Nat} (hs : s ≤ 6) (eq : v.natAbs = m*2^e) (hm : m < 2^24)
    (lo : ((s:Int)+1)*2^148 ≤ v) (hi : v < ((s:Int)+2)*2^148) :
    e ≤ 151 ∧ (2*v).natAbs = m*2^(e+1) ∧ ∃ M, M ≤ 2^24 ∧ (v - (2*s+3 : Nat)*2^147).natAbs = M*2^125 := by
  have e0 : 125 ≤ e := by
    apply Nat.le_of_not_lt
    intro lt
    have := Nat.mul_le_mul (show m ≤ 2^24-1 by omega) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show e ≤ 124 by omega))
    omega
  have e1 : e ≤ 151 := by
    apply Nat.le_of_not_lt
    intro lt
    have m0 : 0 < m := by
      apply Nat.pos_of_ne_zero; intro z; rw [z, Nat.zero_mul] at eq; omega
    have := Nat.mul_le_mul (show 1 ≤ m from m0) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 152 ≤ e by omega))
    omega
  refine ⟨e1, ?_, ?_⟩
  · rw [Int.natAbs_mul, eq, Nat.pow_succ 2 e, ← Nat.mul_assoc m]; exact Nat.mul_comm 2 _
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le e0
  rw [Nat.pow_add, Nat.mul_left_comm] at eq
  generalize m*2^d = M at eq
  refine ⟨((M:Int) - (2*s+3 : Nat)*2^22).natAbs, ?_, ?_⟩ <;> omega

theorem double {a : W} {m e : Nat} (fa : finite a) (h : (2*val a).natAbs = m*2^e) (hm : m ≤ 2^24) (he : e ≤ 252) :
    val (fmul a 0x40000000#32) = 2*val a :=
  (mul_exact fa (by unfold finite; decide +kernel) (by rw [show val 0x40000000#32 = 2^150 by decide +kernel]; exact twice _)
    (fits_of m e h hm he)).2

attribute [local irreducible] fadd fsub fmul fmaf fneg asif_df_add asif_df_mul asif_df_mul_f asif_df_2prod
  asif_mc_scale_df_pow2 toInt

/-- The loop of the C code for small arguments. -/
theorem head_loop (q : DF) : loop (fun k p => asif_df_add (DF.mk (at1 ASIF_ERF0_HI (9#32 - BitVec.ofNat 32 k))
    (at1 ASIF_ERF0_LO (9#32 - BitVec.ofNat 32 k))) (asif_df_mul p q)) 10
    (DF.mk (at1 ASIF_ERF0_HI 10#32) (at1 ASIF_ERF0_LO 10#32)) = horner (fun p => asif_df_mul p q) headT := by
  rfl

theorem raw_eq (s a : W) : raw s a = s ||| main a := by
  unfold raw main
  cases BitVec.ult a 0x3f000000#32 with
  | true =>
    cases BitVec.ult a 0x33000000#32 with
    | true =>
      unfold tinyOf Sincos.splitOf
      cases BitVec.ult a 0x800000#32 <;> dsimp only [Bool.cond_true, Bool.cond_false]
    | false =>
      dsimp only [Bool.cond_true, Bool.cond_false]
      rw [head_loop]
      rfl
  | false => rfl

theorem shape (x : W) : as_if_erff_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) x
    (cond (BitVec.ule 0x407b3878#32 (mag x)) (sign x ||| 0x3f800000#32)
    (cond (bloom (mag x)) (match lookup (sign x) (mag x) with
      | some r => r
      | none => sign x ||| main (mag x)) (sign x ||| main (mag x))))) := by
  rw [← raw_eq]
  rfl

/-! ### The branches -/

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_erff_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_zero (h : x.toNat % 2^31 = 0) : as_if_erff_cr x = x := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), show mag x = 0#32 from BitVec.eq_of_toNat_eq h]
  rfl

theorem mag_ne (h : x.toNat % 2^31 ≠ 0) : (mag x == 0#32) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_large (lo : 0x407b3878 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_erff_cr x = sign x ||| 0x3f800000#32 := by
  have z := mag_ne (x := x) (by omega)
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ule_t (by change 0x407b3878 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ERF, ∀ s : W, bloom (at1 l 0#32) = true ∧
    lookup s (at1 l 0#32) = some (s ||| at1 l 1#32) := by
  simp only [ASIF_HARD_ERF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact fun s => ⟨by decide +kernel, rfl⟩

theorem lookup_miss {s a : W} (h : a ∉ ASIF_HARD_ERF.map fun l => at1 l 0#32) : lookup s a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 5).all fun i => (ASIF_HARD_ERF.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_ERF (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_ERF (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the rounded sum. -/
theorem eq_main (lo : x.toNat % 2^31 ≠ 0) (hi : x.toNat % 2^31 < 0x407b3878) :
    (∃ l ∈ ASIF_HARD_ERF, mag x = at1 l 0#32 ∧ as_if_erff_cr x = sign x ||| at1 l 1#32) ∨
    ((mag x ∉ ASIF_HARD_ERF.map fun l => at1 l 0#32) ∧ as_if_erff_cr x = sign x ||| main (mag x)) := by
  have z := mag_ne lo
  rw [← mag_toNat] at hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ule_f (by change _ < 0x407b3878; omega)]
  by_cases h : mag x ∈ ASIF_HARD_ERF.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl (sign x)
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> rfl

/-! ### The segments -/

/-- The center of segment `s` is `(2*s+3)/4`. -/
theorem centers : (List.range 7).all (fun s => decide (finite (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) &&
    decide (val (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)) = (2*s+3 : Nat)*2^147)) = true := by decide +kernel

theorem row_eq {s : Nat} (h : s ≤ 6) (u : W) :
    rowSum (BitVec.ofNat 32 s) u = horner (fun p => asif_df_mul_f p u) (segT s) := by
  match s, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

theorem seg_number {a : W} {s : Nat} (hs : s ≤ 6)
    (vd : val (fmul a 0x40000000#32) = 2*val a) (lo : ((s:Int)+1)*2^148 ≤ val a) (hi : val a < ((s:Int)+2)*2^148) :
    segNo a = BitVec.ofNat 32 s := by
  have t := half_index lo hi
  rw [← vd] at t
  clear lo hi vd
  unfold segNo toInt
  rw [t]
  match s, hs with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl

/-- The segment `s` holds the inputs from `(s+1)/2` up to `(s+2)/2`, and the argument is exact. -/
theorem seg_spec {a : W} {s : Nat} (hs : s ≤ 6) (fa : finite a) (lo : ((s:Int)+1)*2^148 ≤ val a)
    (hi : val a < ((s:Int)+2)*2^148) : segNo a = BitVec.ofNat 32 s ∧
      finite (fsub a (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) ∧
      val (fsub a (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s))) = val a - (2*s+3 : Nat)*2^147 := by
  obtain ⟨m, e, eq, hm, -, -⟩ := mantissa fa
  obtain ⟨e1, k, M, hM, d⟩ := seg_size hs eq hm lo hi
  refine ⟨seg_number hs (double fa k (Nat.le_of_lt hm) (Nat.le_trans (Nat.succ_le_succ e1) (by decide))) lo hi, ?_⟩
  clear lo hi eq hm k e1
  have c := List.all_eq_true.mp centers s (List.mem_range.mpr (Nat.lt_succ_of_le hs))
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at c
  obtain ⟨fc, vc⟩ := c
  rw [← vc] at d ⊢
  exact fsub_exact fa fc (fits_of M 125 d hM (by decide))

end AsIf.Erf
