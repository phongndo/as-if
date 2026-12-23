import AsIf.MathCore.LambertWTests

/-! The branches of the C function `as_if_e1f_cr`. -/

namespace AsIf.E1
open MathCore EFT EFT.Lane Grid

/-- The result up to 5/4, before the table. -/
def low (x : W) : W := fadd (asif_e1_le_df x).hi (asif_e1_le_df x).lo

/-- The result above 5/4, before the table. -/
def high (x : W) : W :=
  asif_mc_scale_df_pow2 (asif_df_mul (asif_e1e_gt_df x) (asif_exp_df_scaled ⟨fneg x, 0x00000000#32⟩).1)
    (asif_exp_df_scaled ⟨fneg x, 0x00000000#32⟩).2

def outcome (x : W) : W := cond (fle x 0x3fa00000#32) (low x) (high x)

/-- The inputs of the table. -/
def hardWords : List W := ASIF_HARD_E1.map fun l => at1 l 0#32

/-- The function with `o` for an ordinary result. -/
def body (x o : W) : W :=
  cond (BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32)) (fadd x x) <|
  cond ((x &&& 0x7fffffff#32) == 0#32) 0x7f800000#32 <|
  cond ((x &&& 0x80000000#32) != 0) 0x7fc00000#32 <|
  cond (((x &&& 0x7fffffff#32) == 0x7f800000#32) || (fle 0x42c80000#32 x)) 0x00000000#32 <|
  cond (((((at1 ASIF_BLOOM1_E1 (((x * 0x9e3779b1#32) >>> 24) >>> 5)) >>>
      (((x * 0x9e3779b1#32) >>> 24) &&& 31#32).toNat) &&&
      ((at1 ASIF_BLOOM2_E1 (((x * 0x85ebca6b#32) >>> 24) >>> 5)) >>>
      (((x * 0x85ebca6b#32) >>> 24) &&& 31#32).toNat)) &&& 1#32) != 0#32)
    (match search (fun k => cond (x == (at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 k)) 1#32)) none) 42 with
      | some r => r
      | none => o) o

theorem unfolded (x : W) : as_if_e1f_cr x = body x (outcome x) := by
  unfold as_if_e1f_cr body outcome low high
  rfl

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_e1f_cr x = fadd x x := by
  rw [unfolded, body, (Lam.tests x).1, decide_eq_true h, cond_t]

theorem of_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_e1f_cr x = 0x7f800000#32 := by
  obtain ⟨c1, c2, -⟩ := Lam.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_true h, cond_t]

/-- Below zero the integral diverges. -/
theorem of_negative {x : W} (h1 : 2^31 < x.toNat) (h2 : x.toNat ≤ 0xff800000) : as_if_e1f_cr x = 0x7fc00000#32 := by
  obtain ⟨c1, c2, -⟩ := Lam.tests x
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_true (by omega), cond_t]

/-- Positive words compare like their codes. -/
theorem fle_code {a b : W} (ha : a.toNat < 0x7f800000) (hb : b.toNat < 0x7f800000) :
    fle a b = decide (a.toNat ≤ b.toNat) := by
  have f {w : W} (h : w.toNat < 0x7f800000) : finite w := by
    unfold finite; rw [F_sign, F_inf, Nat.mod_eq_of_lt (by omega)]; exact h
  have v {w : W} (h : w.toNat < 0x7f800000) : val w = (value F.n w.toNat : Int) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [Bool.eq_iff_iff, fle_iff (f ha) (f hb), v ha, v hb, decide_eq_true_iff, Int.ofNat_le]
  exact value_le

theorem of_far {x : W} (h1 : 0x42c80000 ≤ x.toNat) (h2 : x.toNat ≤ 0x7f800000) : as_if_e1f_cr x = 0x00000000#32 := by
  obtain ⟨c1, c2, c3, -⟩ := Lam.tests x
  have c : (((x &&& 0x7fffffff#32) == 0x7f800000#32) || (fle 0x42c80000#32 x)) = true := by
    by_cases e : x.toNat = 0x7f800000
    · rw [c3, decide_eq_true (by omega), Bool.true_or]
    · rw [fle_code (by decide) (by omega), decide_eq_true (show (0x42c80000#32).toNat ≤ x.toNat from h1), Bool.or_true]
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_false (by omega), cond_f, c, cond_t]

/-- The branch for ordinary inputs. -/
theorem ordinary {x : W} (h1 : 0 < x.toNat) (h2 : x.toNat < 0x42c80000) (soft : x ∉ hardWords) :
    as_if_e1f_cr x = cond (Nat.ble x.toNat 0x3fa00000) (low x) (high x) := by
  obtain ⟨c1, c2, c3, -⟩ := Lam.tests x
  have none : search (fun k => cond (x == (at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 k)) 0#32))
        (some (at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 k)) 1#32)) none) 42 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 42).all fun i => hardWords.contains (at1 (at2 ASIF_HARD_E1 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  have c : (((x &&& 0x7fffffff#32) == 0x7f800000#32) || (fle 0x42c80000#32 x)) = false := by
    rw [c3, decide_eq_false (by omega), fle_code (by decide) (by omega),
      decide_eq_false (show ¬ (0x42c80000#32).toNat ≤ x.toNat from by change ¬ 0x42c80000 ≤ x.toNat; omega), Bool.or_false]
  have o : outcome x = cond (Nat.ble x.toNat 0x3fa00000) (low x) (high x) := by
    unfold outcome
    rw [fle_code (by omega) (by decide), show decide (x.toNat ≤ (0x3fa00000#32).toNat) = Nat.ble x.toNat 0x3fa00000 from by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Iff.rfl]
  rw [unfolded, body, c1, decide_eq_false (by omega), cond_f, c2, decide_eq_false (by omega), cond_f, Lam.sign_test,
    decide_eq_false (by omega), cond_f, c, cond_f, none, o]
  exact Bool.cond_self _ _

/-! ### The loops of the two parts -/

/-- One division in single precision. -/
def bodyF (n x : W) (k : Nat) (c : W) : W :=
  let k : W := n - BitVec.ofNat 32 k
  let fk : W := ofInt k
  fdiv (fmul fk fk) (fsub (fadd x (ofInt ((2#32 * k) + 1#32))) c)

/-- One division of pairs. -/
def bodyP (n x : W) (k : Nat) (c : DF) : DF :=
  let k : W := n - BitVec.ofNat 32 k
  asif_df_div ⟨ofInt (k * k), 0x00000000#32⟩ (asif_df_add (asif_df_2sum x (ofInt ((2#32 * k) + 1#32))) ⟨fneg c.hi, fneg c.lo⟩)

/-- The continued fraction with `n` levels, the last `p` of them with pairs. -/
def levels (n p : Nat) (x : W) : DF :=
  let c := loop (bodyP (BitVec.ofNat 32 p) x) p ⟨loop (bodyF (BitVec.ofNat 32 n) x) (n-p) 0x00000000#32, 0x00000000#32⟩
  asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ (asif_df_add (asif_df_2sum x 0x3f800000#32) ⟨fneg c.hi, fneg c.lo⟩)

theorem gt_is (x : W) : asif_e1e_gt_df x = cond (fle 0x41800000#32 x) (levels 10 10 x) (cond (fle 0x40c00000#32 x) (levels 18 16 x)
    (cond (fle 0x40200000#32 x) (levels 32 16 x) (levels 52 16 x))) := by
  unfold asif_e1e_gt_df
  cases fle 0x41800000#32 x
  · cases fle 0x40c00000#32 x
    · cases fle 0x40200000#32 x
      · rfl
      · rfl
    · rfl
  · rfl

theorem sub_word {n i : Nat} (h : i ≤ n) (n1 : n < 2^32) : BitVec.ofNat 32 n - BitVec.ofNat 32 i = BitVec.ofNat 32 (n-i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- One pass of the series: the term and the sum. -/
def pass (x : W) (k : Nat) (s : DF × DF) : DF × DF :=
  let t := asif_df_div (asif_df_mul_f (asif_df_mul_f s.1 (fneg x)) (ofInt (2#32 + BitVec.ofNat 32 k - 1#32)))
    ⟨ofInt ((2#32 + BitVec.ofNat 32 k)*(2#32 + BitVec.ofNat 32 k)), 0x00000000#32⟩
  (t, asif_df_add s.2 t)

theorem le_is (x : W) : asif_e1_le_df x =
    (let lx := asif_lgamma_log_df_pos ⟨x, 0x00000000#32⟩
     let base := asif_df_add ⟨0xbf13c468#32, 0x31e4127a#32⟩ ⟨fneg lx.hi, fneg lx.lo⟩
     cond (flt x 0x32800000#32) (asif_df_add_f base x)
       (asif_df_add base (loop (pass x) 17 (⟨x, 0x00000000#32⟩, ⟨x, 0x00000000#32⟩)).2)) := rfl

end AsIf.E1
