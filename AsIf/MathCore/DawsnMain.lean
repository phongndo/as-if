import AsIf.MathCore.ErfcfMain

/-! `as_if_dawsnf_cr`: its branches. -/

namespace AsIf.Dawsn
open MathCore EFT.Lane Alg
open Atan (mag sign mag_toNat ult_t ult_f ule_t ule_f)

variable {x : W} {α : Type}

/-! ### The polynomials -/

def coef (c : List (List W)) (i : Nat) : DF :=
  DF.mk (at1 (at2 c (BitVec.ofNat 32 i)) 0#32) (at1 (at2 c (BitVec.ofNat 32 i)) 1#32)
/-- The coefficients from 10 to `deg` are words, the others pairs. -/
def topT (c : List (List W)) (deg : Nat) : List W :=
  (List.range (deg-9)).map fun k => at1 (at2 c (BitVec.ofNat 32 (10+k))) 0#32
def lowT (c : List (List W)) : List DF := (List.range 10).map (coef c)
def sumW (t : W) : List W → W
  | [] => 0#32
  | [c] => c
  | c::d::l => fmaf (sumW t (d::l)) t c
def sumD (t p : DF) : List DF → DF
  | [] => p
  | c::l => asif_df_add (asif_df_mul (sumD t p l) t) c
def evalP (c : List (List W)) (deg : Nat) (t : DF) : DF := sumD t (DF.mk (sumW t.hi (topT c deg)) 0x00000000#32) (lowT c)

/-- `a*P(a^2)` up to 5/4. -/
def smallPair (a : W) : DF := asif_df_mul_f (evalP ASIF_DAWSN_M0 20 (asif_df_2prod a a)) a
/-- The other polynomials and their centers. -/
def segC (s : Nat) : List (List W) := [ASIF_DAWSN_P1, ASIF_DAWSN_P2, ASIF_DAWSN_P3, ASIF_DAWSN_P4].getD s []
def segM (s : Nat) : W := [0x3fe00000#32, 0x40380000#32, 0x408c0000#32, 0x40d40000#32].getD s 0#32
def segPair (s : Nat) (a : W) : DF := evalP (segC s) 18 (DF.mk (fsub a (segM s)) 0x00000000#32)

/-! ### The asymptotic series -/

def one : DF := DF.mk 0x3f800000#32 0x00000000#32
/-- `1/(2a^2)`. -/
def farArg (a : W) : DF := asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) (asif_df_2prod a a)
/-- `(2n-1)!!*w^n`. -/
def farTerm (w : DF) : Nat → DF
  | 0 => one
  | n+1 => asif_df_mul_f (asif_df_mul (farTerm w n) w) (ofInt ((2#32 * (1#32 + BitVec.ofNat 32 n)) - 1#32))
def farSum (w : DF) : Nat → DF
  | 0 => one
  | n+1 => asif_df_add (farSum w n) (farTerm w (n+1))
def farPair (a : W) : DF := asif_df_div (farSum (farArg a) 15) (DF.mk (fmul 0x40000000#32 a) 0x00000000#32)
def tailOut (a : W) : W := asif_mc_dawson_tail a (fdiv 0x3f000000#32 a)
def lastOut (a : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_div one (DF.mk ((127#32 <<< 23) ||| (a &&& 0x7fffff#32)) 0x00000000#32))
    ((-((a >>> 23) - 127#32)) - 1#32)

def out (r : DF) : W := fadd r.hi r.lo
/-- The value before the table of hard inputs is consulted. -/
def main (a : W) : W :=
  cond (BitVec.ule 0x46800000#32 a) (cond (BitVec.ult a 0x7e000000#32) (tailOut a) (lastOut a))
  (cond (fle a 0x3fa00000#32) (out (smallPair a)) (cond (flt a 0x40100000#32) (out (segPair 0 a))
  (cond (flt a 0x40600000#32) (out (segPair 1 a)) (cond (flt a 0x40a80000#32) (out (segPair 2 a))
  (cond (flt a 0x41000000#32) (out (segPair 3 a)) (out (farPair a)))))))

/-- The text of the C function after its table. -/
def raw (sgn a : W) : W :=
    let _res : DF := default
    let res :=
      cond (fle a 0x3fa00000#32)
        (let a2 : DF := (asif_df_2prod a a)
        let res := (asif_df_mul_f (asif_dawsn_eval_df_poly ASIF_DAWSN_M0 20#32 a2) a)
        res)
        (let res :=
          cond (flt a 0x40100000#32)
            (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P1 18#32 (DF.mk (fsub a 0x3fe00000#32) 0x00000000#32))
            res)
            (let res :=
              cond (flt a 0x40600000#32)
                (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P2 18#32 (DF.mk (fsub a 0x40380000#32) 0x00000000#32))
                res)
                (let res :=
                  cond (flt a 0x40a80000#32)
                    (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P3 18#32 (DF.mk (fsub a 0x408c0000#32) 0x00000000#32))
                    res)
                    (let res :=
                      cond (flt a 0x41000000#32)
                        (let res := (asif_dawsn_eval_df_poly ASIF_DAWSN_P4 18#32 (DF.mk (fsub a 0x40d40000#32) 0x00000000#32))
                        res)
                        (let a2 : DF := (asif_df_2prod a a)
                        let w : DF := (asif_df_div (DF.mk 0x3f000000#32 0x00000000#32) a2)
                        let term : DF := (DF.mk 0x3f800000#32 0x00000000#32)
                        let sum : DF := term
                        let (_term, sum) := loop (fun k (term, sum) =>
                            let k : W := 1#32 + BitVec.ofNat 32 k
                            let term := (asif_df_mul_f (asif_df_mul term w) (ofInt ((2#32 * k) - 1#32)))
                            let sum := (asif_df_add sum term)
                            (term, sum)
                          ) 15 (term, sum)
                        let res := (asif_df_div sum (DF.mk (fmul 0x40000000#32 a) 0x00000000#32))
                        res)
                    res)
                res)
            res)
        res)
    (sgn ||| (fadd res.hi res.lo))
/-- The text of the C function for large arguments. -/
def rawTop (sgn ax : W) : W :=
  let a : W := ax;
      (cond (BitVec.ult ax 0x7e000000#32)
          ((sgn ||| (asif_mc_dawson_tail ax (fdiv 0x3f000000#32 a))))
        <|
      let e : W := ((ax >>> 23) - 127#32)
      let m : W := ((127#32 <<< 23) ||| (ax &&& 0x7fffff#32))
      let mag : W := (asif_mc_scale_df_pow2 (asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) (DF.mk m 0x00000000#32)) ((-e) - 1#32))
      (sgn ||| mag))

def bloom (x : W) : Bool :=
  (((at1 ASIF_BLOOM1_DAWSN (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>> (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
    ((at1 ASIF_BLOOM2_DAWSN (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>> (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat) &&& 1#32) != 0#32

def lookup (x : W) : Option W :=
  search (fun k => cond (x == at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 k)) 0#32)
    (some (at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 k)) 1#32)) none) 30

attribute [local irreducible] fadd fsub fmul fmaf fneg fdiv ofInt asif_df_add asif_df_add_f asif_df_mul asif_df_mul_f
  asif_df_2prod asif_df_2sum asif_df_div asif_mc_scale_df_pow2 asif_mc_dawson_tail flt fle

theorem eval_20 (c : List (List W)) (t : DF) : asif_dawsn_eval_df_poly c 20#32 t = evalP c 20 t := rfl
theorem eval_18 (c : List (List W)) (t : DF) : asif_dawsn_eval_df_poly c 18#32 t = evalP c 18 t := rfl

theorem far_loop (w : DF) (n : Nat) : loop (fun k ((term, sum) : DF × DF) =>
    let k : W := 1#32 + BitVec.ofNat 32 k
    let term := (asif_df_mul_f (asif_df_mul term w) (ofInt ((2#32 * k) - 1#32)))
    let sum := (asif_df_add sum term)
    (term, sum)) n (one, one) = (farTerm w n, farSum w n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, ih]; rfl

theorem raw_eq (s a : W) (h : BitVec.ule 0x46800000#32 a = false) : raw s a = s ||| main a := by
  unfold raw main
  dsimp only
  rw [h, Bool.cond_false]
  cases fle a 0x3fa00000#32 with
  | true => rw [Bool.cond_true, Bool.cond_true, eval_20]; rfl
  | false =>
    rw [Bool.cond_false, Bool.cond_false]
    cases flt a 0x40100000#32 with
    | true => rw [Bool.cond_true, Bool.cond_true, eval_18]; rfl
    | false =>
      rw [Bool.cond_false, Bool.cond_false]
      cases flt a 0x40600000#32 with
      | true => rw [Bool.cond_true, Bool.cond_true, eval_18]; rfl
      | false =>
        rw [Bool.cond_false, Bool.cond_false]
        cases flt a 0x40a80000#32 with
        | true => rw [Bool.cond_true, Bool.cond_true, eval_18]; rfl
        | false =>
          rw [Bool.cond_false, Bool.cond_false]
          cases flt a 0x41000000#32 with
          | true => rw [Bool.cond_true, Bool.cond_true, eval_18]; rfl
          | false =>
            have k := far_loop (farArg a) 15
            unfold farArg one at k
            rw [Bool.cond_false, Bool.cond_false, k]
            rfl

theorem rawTop_eq (s a : W) (h : BitVec.ule 0x46800000#32 a = true) : rawTop s a = s ||| main a := by
  unfold rawTop main tailOut lastOut one
  dsimp only
  rw [h, Bool.cond_true]
  cases BitVec.ult a 0x7e000000#32 with
  | true => rw [Bool.cond_true, Bool.cond_true]
  | false => rw [Bool.cond_false, Bool.cond_false]

theorem shape (x : W) : as_if_dawsnf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (mag x == 0#32) x (cond (mag x == 0x7f800000#32) (sign x) (cond (BitVec.ult (mag x) 0x39000000#32) x
    (cond (BitVec.ule 0x46800000#32 (mag x)) (rawTop (sign x) (mag x))
    (cond (bloom x) (match lookup x with
      | some r => r
      | none => raw (sign x) (mag x)) (raw (sign x) (mag x))))))) := by
  rfl

/-! ### The branches -/

/-- Decide the known tests without comparing the branches: the kernel must not evaluate them. -/
local macro "conds" : tactic => `(tactic| repeat first | rw [Bool.cond_true] | rw [Bool.cond_false] | rw [Bool.not_false] | rw [Bool.true_and])

theorem fin (h : x.toNat % 2^31 < 0x7f800000) : finite x := by unfold finite; rwa [F_sign, F_inf]

theorem mag_ne {c : W} (h : x.toNat % 2^31 ≠ c.toNat) : (mag x == c) = false := by
  rw [beq_eq_false_iff_ne]
  intro e
  rw [← mag_toNat, e] at h
  exact h rfl

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_dawsnf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

/-- Below `2^-13` the result is the input. -/
theorem eq_self (h : x.toNat % 2^31 < 0x39000000) : as_if_dawsnf_cr x = x := by
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, ult_t (by change _ < 0x39000000; omega)]
  cases mag x == 0#32 <;> rfl

/-- The entries of the table for positive inputs. -/
def hardPos : List (List W) := ASIF_HARD_DAWSN.take 15

theorem lookup_hit : ∀ l ∈ ASIF_HARD_DAWSN, bloom (at1 l 0#32) = true ∧ lookup (at1 l 0#32) = some (at1 l 1#32) := by
  decide +kernel
/-- The table is odd. -/
theorem table_odd : ∀ l ∈ ASIF_HARD_DAWSN, ∃ p ∈ hardPos, mag (at1 l 0#32) = at1 p 0#32 ∧
    at1 l 1#32 = sign (at1 l 0#32) ||| at1 p 1#32 := by decide +kernel
theorem table_both : ∀ p ∈ hardPos, (at1 p 0#32).toNat < 2^31 ∧ at1 p 0#32 ∈ ASIF_HARD_DAWSN.map (fun l => at1 l 0#32) ∧
    BitVec.ofNat 32 (2^31+(at1 p 0#32).toNat) ∈ ASIF_HARD_DAWSN.map fun l => at1 l 0#32 := by decide +kernel

theorem lookup_miss (h : x ∉ ASIF_HARD_DAWSN.map fun l => at1 l 0#32) : lookup x = none := by
  apply search_none
  intro i hi
  have all : ((List.range 30).all fun i => (ASIF_HARD_DAWSN.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : x ≠ at1 (at2 ASIF_HARD_DAWSN (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- Large inputs do not consult the table. -/
theorem eq_top (lo : 0x46800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    as_if_dawsnf_cr x = sign x ||| main (mag x) := by
  have m := mag_toNat x
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have t : BitVec.ule 0x46800000#32 (mag x) = true := ule_t (by change 0x46800000 ≤ _; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, z0, ult_f (by change 0x39000000 ≤ _; omega), t]
  conds
  exact rawTop_eq _ _ t

/-- The table entry of the input, or the computed value. -/
theorem eq_main (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x46800000) :
    (∃ l ∈ hardPos, mag x = at1 l 0#32 ∧ as_if_dawsnf_cr x = sign x ||| at1 l 1#32) ∨
    ((mag x ∉ hardPos.map fun l => at1 l 0#32) ∧ as_if_dawsnf_cr x = sign x ||| main (mag x)) := by
  have m := mag_toNat x
  have z : (mag x == 0x7f800000#32) = false := mag_ne (by change _ ≠ 0x7f800000; omega)
  have z0 : (mag x == 0#32) = false := mag_ne (by change _ ≠ 0; omega)
  have t : BitVec.ule 0x46800000#32 (mag x) = false := ule_f (by change _ < 0x46800000; omega)
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), z, z0, ult_f (by change 0x39000000 ≤ _; omega), t]
  conds
  rw [raw_eq _ _ t]
  generalize main (mag x) = r
  by_cases hx : x ∈ ASIF_HARD_DAWSN.map fun l => at1 l 0#32
  · left
    obtain ⟨l, hl, e⟩ := List.mem_map.mp hx
    obtain ⟨b, k⟩ := lookup_hit l hl
    obtain ⟨p, hp, u, v⟩ := table_odd l hl
    refine ⟨p, hp, by rw [← e, u], ?_⟩
    rw [← e, b, k, ← v]
    conds <;> rfl
  · right
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨p, hp, e⟩ := List.mem_map.mp hm
      obtain ⟨lt, i, j⟩ := table_both p hp
      have en : (at1 p 0#32).toNat = x.toNat % 2^31 := by rw [e, m]
      have lx := x.isLt
      by_cases s : 2^31 ≤ x.toNat
      · apply hx
        rw [show x = BitVec.ofNat 32 (2^31+(at1 p 0#32).toNat) from
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, en]; omega)]
        exact j
      · apply hx
        rw [show x = at1 p 0#32 from BitVec.eq_of_toNat_eq (by rw [en]; omega)]
        exact i
    · rw [lookup_miss hx]
      cases bloom x <;> conds <;> rfl

/-- The comparisons are comparisons of words. -/
theorem fle_word {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) : fle a b = decide (a.toNat ≤ b.toNat) := by
  have k := fle_iff (a := a) (b := b) (fin (by omega)) (fin (by omega))
  rw [val_signed a, val_signed b, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (a := a.toNat) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat) (by omega), Int.ofNat_le, value_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]
theorem flt_word {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) : flt a b = decide (a.toNat < b.toNat) := by
  have k := AsIf.Exp.flt_iff (a := a) (b := b) (fin (by omega)) (fin (by omega))
  rw [val_signed a, val_signed b, ite_eq_right (by omega), ite_eq_right (by omega), Nat.mod_eq_of_lt (a := a.toNat) (by omega),
    Nat.mod_eq_of_lt (a := b.toNat) (by omega), Int.ofNat_lt, ← Nat.not_le, value_le, Nat.not_le] at k
  rw [Bool.eq_iff_iff, k, decide_eq_true_eq]

/-- `main` on its ranges. -/
theorem main_last {a : W} (h : 0x7e000000 ≤ a.toNat) : main a = lastOut a := by
  unfold main
  rw [ule_t (by change 0x46800000 ≤ _; omega), ult_f (by change 0x7e000000 ≤ _; omega)]; conds
theorem main_tail {a : W} (h : 0x46800000 ≤ a.toNat) (h' : a.toNat < 0x7e000000) : main a = tailOut a := by
  unfold main
  rw [ule_t (by change 0x46800000 ≤ _; omega), ult_t (by change _ < 0x7e000000; omega)]; conds
theorem main_below {a : W} (h : a.toNat < 0x46800000) : main a =
    cond (decide (a.toNat ≤ 0x3fa00000)) (out (smallPair a)) (cond (decide (a.toNat < 0x40100000)) (out (segPair 0 a))
    (cond (decide (a.toNat < 0x40600000)) (out (segPair 1 a)) (cond (decide (a.toNat < 0x40a80000)) (out (segPair 2 a))
    (cond (decide (a.toNat < 0x41000000)) (out (segPair 3 a)) (out (farPair a)))))) := by
  have l : a.toNat < 0x7f800000 := by omega
  unfold main
  rw [ule_f (by change _ < 0x46800000; omega), fle_word l (by decide), flt_word l (by decide), flt_word l (by decide),
    flt_word l (by decide), flt_word l (by decide)]
  conds; rfl
theorem main_small {a : W} (h : a.toNat ≤ 0x3fa00000) : main a = out (smallPair a) := by
  rw [main_below (by omega), decide_eq_true h]; conds
theorem main_far {a : W} (h : 0x41000000 ≤ a.toNat) (h' : a.toNat < 0x46800000) : main a = out (farPair a) := by
  rw [main_below h', decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
    decide_eq_false (by omega), decide_eq_false (by omega)]; conds
/-- The first and the last input of a segment. -/
def segLo (s : Nat) : Nat := [0x3fa00001, 0x40100000, 0x40600000, 0x40a80000].getD s 0
def segHi (s : Nat) : Nat := [0x40100000, 0x40600000, 0x40a80000, 0x41000000].getD s 0
theorem main_seg {s : Nat} (hs : s < 4) {a : W} (h : segLo s ≤ a.toNat) (h' : a.toNat < segHi s) :
    main a = out (segPair s a) := by
  match s, hs with
  | 0, _ =>
    change 0x3fa00001 ≤ _ at h; change _ < 0x40100000 at h'
    rw [main_below (by omega), decide_eq_false (by omega), decide_eq_true h']; conds
  | 1, _ =>
    change 0x40100000 ≤ _ at h; change _ < 0x40600000 at h'
    rw [main_below (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true h']; conds
  | 2, _ =>
    change 0x40600000 ≤ _ at h; change _ < 0x40a80000 at h'
    rw [main_below (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_true h']; conds
  | 3, _ =>
    change 0x40a80000 ≤ _ at h; change _ < 0x41000000 at h'
    rw [main_below (by omega), decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega), decide_eq_true h']; conds

end AsIf.Dawsn
