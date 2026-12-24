import AsIf.Machine.Float
import AsIf.Float.Exact32
import AsIf.Machine.Math32.Span

/-!
A normal form for binary32 expressions, as `AsIf/Machine/Float.lean` has it for binary64: `fnmul a
b` is `-a * b` and `fnmaf a b c` is `-a * b + c`, and the operands of an addition and of a product
have a fixed order. All equations hold for all words, also for a NaN.
-/

namespace AsIf.Machine

open AsIf.MathCore Grid Format Fused EFT EFT.Lane

/-! ### What an operation sees of a word -/

abbrev see32 (a : W) : Exact := Fused.read F a.toNat

theorem see32_neg (a : W) : see32 (fneg a) = (see32 a).neg := by
  have l := a.isLt
  have e : (fneg a).toNat = a.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  have m : (a.toNat ^^^ 2^31) % 2^31 = a.toNat % 2^31 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have t : (a.toNat ^^^ 2^31).testBit 31 = !a.toNat.testBit 31 := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]
  have big : ∀ n < 2^32, decide (2^31 ≤ n) = n.testBit 31 := fun n h => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by omega)
  have s : decide (2^31 ≤ a.toNat ^^^ 2^31) = !decide (2^31 ≤ a.toNat) := by
    rw [big _ (Nat.xor_lt_two_pow l (by decide)), big _ l, t]
  have r : ∀ n, Fused.read F n = if F.inf < n % 2^31 then .nan
      else if n % 2^31 = F.inf then .infinity (decide (2^31 ≤ n))
      else .finite (if decide (2^31 ≤ n) then -↑(value F.n (n % 2^31))
        else ↑(value F.n (n % 2^31))) (decide (2^31 ≤ n)) := fun _ => rfl
  unfold see32
  rw [e, r, r, m, s]
  generalize decide (2^31 ≤ a.toNat) = t
  split
  · rfl
  · split
    · rfl
    · cases t <;> simp [Exact.neg]

/-! ### Order of the operands -/

variable (a b c d x y : W) (n : Nat)

theorem fmul_eq : fmul a b = BitVec.ofNat 32 (write F .nearest 0x7fc00000
    ((see32 a).mul (see32 b))) := rfl
theorem fmaf_eq : fmaf a b c = BitVec.ofNat 32 (write F .nearest 0x7fc00000
    (((see32 a).mul (see32 b)).add .nearest ((see32 c).scale F.q))) := rfl
theorem fadd_eq : fadd a b = BitVec.ofNat 32 (write F .nearest 0x7fc00000
    (((see32 a).add .nearest (see32 b)).scale F.q)) := rfl

theorem fmul_comm : fmul a b = fmul b a := by rw [fmul_eq, fmul_eq, mul_comm']
theorem fadd_comm : fadd a b = fadd b a := by rw [fadd_eq, fadd_eq, add_comm']
theorem fmaf_comm : fmaf a b c = fmaf b a c := by rw [fmaf_eq, fmaf_eq, mul_comm']

/-- `-a * b`. -/
def fnmul (a b : W) : W := fmul (fneg a) b

theorem fnmul_comm : fnmul a b = fnmul b a := by
  unfold fnmul; rw [fmul_eq, fmul_eq, see32_neg, see32_neg, neg_mul', neg_mul', mul_comm']

/-- `-(a * b) + c` with one rounding. -/
def fnmaf (a b c : W) : W := fmaf (fneg a) b c

theorem fnmaf_comm : fnmaf a b c = fnmaf b a c := by
  unfold fnmaf; rw [fmaf_eq, fmaf_eq, see32_neg, see32_neg, neg_mul', neg_mul', mul_comm']

/-! ### Signs -/

@[machine_float] theorem fneg_fneg : fneg (fneg a) = a := by
  show (a ^^^ _) ^^^ _ = a
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[machine_float] theorem fmul_fneg_left : fmul (fneg a) b = fnmul a b := rfl
@[machine_float] theorem fmul_fneg_right : fmul a (fneg b) = fnmul a b := by
  rw [fmul_comm]; exact fnmul_comm ..
@[machine_float] theorem fnmul_fneg_left : fnmul (fneg a) b = fmul a b := by
  unfold fnmul; rw [fneg_fneg]
@[machine_float] theorem fnmul_fneg_right : fnmul a (fneg b) = fmul a b := by
  rw [fnmul_comm, fnmul_fneg_left, fmul_comm]
@[machine_float] theorem fnmul_lit_right :
    fnmul a (BitVec.ofNat 32 n) = fmul a (fneg (BitVec.ofNat 32 n)) := (fmul_fneg_right ..).symm
@[machine_float] theorem fnmul_lit_left :
    fnmul (BitVec.ofNat 32 n) b = fmul (fneg (BitVec.ofNat 32 n)) b := rfl

@[machine_float] theorem fmaf_fneg_left : fmaf (fneg a) b c = fnmaf a b c := rfl
@[machine_float] theorem fmaf_fneg_right : fmaf a (fneg b) c = fnmaf a b c := by
  rw [fmaf_comm]; exact fnmaf_comm ..
@[machine_float] theorem fnmaf_fneg_left : fnmaf (fneg a) b c = fmaf a b c := by
  unfold fnmaf; rw [fneg_fneg]
@[machine_float] theorem fnmaf_fneg_right : fnmaf a (fneg b) c = fmaf a b c := by
  rw [fnmaf_comm, fnmaf_fneg_left, fmaf_comm]
@[machine_float] theorem fnmaf_lit_right :
    fnmaf a (BitVec.ofNat 32 n) c = fmaf a (fneg (BitVec.ofNat 32 n)) c := (fmaf_fneg_right ..).symm
@[machine_float] theorem fnmaf_lit_left :
    fnmaf (BitVec.ofNat 32 n) b c = fmaf (fneg (BitVec.ofNat 32 n)) b c := rfl

@[machine_float] theorem fadd_fneg : fadd a (fneg b) = fsub a b := rfl
@[machine_float] theorem fneg_fadd : fadd (fneg a) b = fsub b a := by rw [fadd_comm]; rfl
@[machine_float] theorem fsub_lit :
    fsub a (BitVec.ofNat 32 n) = fadd a (fneg (BitVec.ofNat 32 n)) := rfl
@[machine_float] theorem fsub_fneg : fsub a (fneg b) = fadd a b := by
  show fadd a (fneg (fneg b)) = _
  rw [fneg_fneg]

/-! ### A sign inside of a product that is an operand -/

theorem see32_write (e : Exact) : see32 (BitVec.ofNat 32 (write F .nearest 0x7fc00000 e)) =
    Fused.read F (write F .nearest 0x7fc00000 e) := by
  have l : write F .nearest 0x7fc00000 e < 2^32 := write_bound (f := F) (by decide) .nearest e
  show Fused.read _ (BitVec.ofNat 32 _).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]

theorem read_write_neg (e : Exact) : Fused.read F (write F .nearest 0x7fc00000 e.neg) =
    (Fused.read F (write F .nearest 0x7fc00000 e)).neg := by
  cases e with
  | nan => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | finite v z =>
    show Fused.read _ (F.pack (negative (-v) !z)
        (magnitude _ .nearest (negative (-v) !z) (-v).natAbs)) =
      (Fused.read _ (F.pack (negative v z)
        (magnitude _ .nearest (negative v z) v.natAbs))).neg
    rw [negative_neg, Int.natAbs_neg, show magnitude F .nearest (!negative v z) v.natAbs =
      magnitude F .nearest (negative v z) v.natAbs from rfl]
    have b := Nat.lt_of_le_of_lt (magnitude_bound F .nearest (negative v z) v.natAbs)
      F.room
    rw [read_pack _ b, read_pack _ b]
    split
    · rfl
    · split
      · rfl
      · cases negative v z <;> simp [Exact.neg]

/-- The number of `-a * b`. -/
theorem see32_fmul_fneg : see32 (fmul (fneg a) b) = see32 (fneg (fmul a b)) := by
  rw [see32_neg, fmul_eq, fmul_eq, see32_neg, neg_mul', see32_write, see32_write, read_write_neg]

section
variable {a b}
theorem fmaf_see32 {p q : W} (h : see32 p = see32 q) :
    fmaf p x y = fmaf q x y ∧ fmaf x p y = fmaf x q y ∧
    fmaf x y p = fmaf x y q := by simp only [fmaf_eq, h, and_self]
theorem fmul_see32 {p q : W} (h : see32 p = see32 q) :
    fmul p x = fmul q x ∧ fmul x p = fmul x q := by
  simp only [fmul_eq, h, and_self]
theorem fadd_see32 {p q : W} (h : see32 p = see32 q) :
    fadd p x = fadd q x ∧ fadd x p = fadd x q := by
  simp only [fadd_eq, h, and_self]
end

@[machine_float] theorem fmaf_product_1 :
    fmaf (fnmul a b) x y = fnmaf (fmul a b) x y := (fmaf_see32 x y (see32_fmul_fneg a b)).1
@[machine_float] theorem fmaf_product_2 :
    fmaf x (fnmul a b) y = fnmaf x (fmul a b) y :=
  (fmaf_see32 x y (see32_fmul_fneg a b)).2.1.trans (fmaf_fneg_right ..)
@[machine_float] theorem fmaf_product_3 :
    fmaf x y (fnmul a b) = fmaf x y (fneg (fmul a b)) := (fmaf_see32 x y (see32_fmul_fneg a b)).2.2
@[machine_float] theorem fnmaf_product_1 :
    fnmaf (fnmul a b) x y = fmaf (fmul a b) x y := by
  rw [fnmaf_comm]
  exact (fmaf_see32 (fneg x) y (see32_fmul_fneg a b)).2.1.trans
    ((fmaf_fneg_right ..).trans (fnmaf_fneg_left ..) |>.trans (fmaf_comm ..))
@[machine_float] theorem fnmaf_product_2 :
    fnmaf x (fnmul a b) y = fmaf x (fmul a b) y := by
  rw [fnmaf_comm, fnmaf_product_1, fmaf_comm]
@[machine_float] theorem fnmaf_product_3 :
    fnmaf x y (fnmul a b) = fnmaf x y (fneg (fmul a b)) :=
  (fmaf_see32 (fneg x) y (see32_fmul_fneg a b)).2.2
@[machine_float] theorem fadd_product_1 : fadd (fnmul a b) x = fsub x (fmul a b) :=
  (fadd_see32 x (see32_fmul_fneg a b)).1.trans (fneg_fadd ..)
@[machine_float] theorem fadd_product_2 : fadd x (fnmul a b) = fsub x (fmul a b) :=
  (fadd_see32 x (see32_fmul_fneg a b)).2
@[machine_float] theorem fsub_product_1 :
    fsub (fnmul a b) x = fsub (fneg (fmul a b)) x := (fadd_see32 (fneg x) (see32_fmul_fneg a b)).1
@[machine_float] theorem fmul_product_1 : fmul (fnmul a b) x = fnmul (fmul a b) x :=
  (fmul_see32 x (see32_fmul_fneg a b)).1
@[machine_float] theorem fmul_product_2 : fmul x (fnmul a b) = fnmul x (fmul a b) :=
  (fmul_see32 x (see32_fmul_fneg a b)).2.trans (fmul_fneg_right ..)
@[machine_float] theorem fnmul_product_1 : fnmul (fnmul a b) x = fmul (fmul a b) x := by
  rw [fnmul_comm]
  exact (fmul_see32 (fneg x) (see32_fmul_fneg a b)).2.trans
    ((fmul_fneg_right ..).trans (fnmul_fneg_left ..) |>.trans (fmul_comm ..))
@[machine_float] theorem fnmul_product_2 : fnmul x (fnmul a b) = fmul x (fmul a b) := by
  rw [fnmul_comm, fnmul_product_1, fmul_comm]

/-! ### Signs that do not matter -/

theorem abs_cases (x : W) : x &&& 0x7fffffff#32 = x ∨ x &&& 0x7fffffff#32 = fneg x := by
  have lt := x.isLt
  have e : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have n : (fneg x).toNat = x.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  have m : (fneg x).toNat % 2^31 = x.toNat % 2^31 := by
    rw [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have z : 2^31 ≤ (fneg x).toNat ↔ ¬ 2^31 ≤ x.toNat := neg_zero_iff x
  have l := (fneg x).isLt
  by_cases h : x.toNat < 2^31
  · exact .inl (BitVec.eq_of_toNat_eq (by omega))
  · exact .inr (BitVec.eq_of_toNat_eq (by omega))

/-- A square does not see the sign. -/
@[machine_float] theorem fmul_abs :
    fmul (x &&& 0x7fffffff#32) (x &&& 0x7fffffff#32) = fmul x x := by
  rcases abs_cases x with h | h <;> rw [h]
  rw [fmul_fneg_left, fnmul_fneg_right]
@[machine_float] theorem fmaf_abs :
    fmaf (x &&& 0x7fffffff#32) (x &&& 0x7fffffff#32) c = fmaf x x c := by
  rcases abs_cases x with h | h <;> rw [h]
  rw [fmaf_fneg_left, fnmaf_fneg_right]
@[machine_float] theorem fnmaf_abs :
    fnmaf (x &&& 0x7fffffff#32) (x &&& 0x7fffffff#32) c = fnmaf x x c := by
  rcases abs_cases x with h | h <;> rw [h]
  rw [fnmaf_fneg_left, fmaf_fneg_right]

/-! ### `a + (b - c)` and `a - (c - b)` -/

/-- Equal, or both a zero. -/
def Near (e e' : Exact) : Prop := e = e' ∨ ∃ z z', e = .finite 0 z ∧ e' = .finite 0 z'

theorem write_flag {v : Int} (h : v ≠ 0) (z z' : Bool) :
    write F .nearest 0x7fc00000 (.finite v z) = write F .nearest 0x7fc00000 (.finite v z') := by
  have n (z : Bool) : negative v z = decide (v < 0) := by
    unfold negative; rw [decide_eq_false h, Bool.false_and, Bool.or_false]
  change F.pack (negative v z) (magnitude F .nearest (negative v z) v.natAbs) =
    F.pack (negative v z') (magnitude F .nearest (negative v z') v.natAbs)
  rw [n, n]

theorem fsub_near : Near (see32 (fsub b c)) (see32 (fneg (fsub c b))) := by
  have e (b c : W) : fsub b c = BitVec.ofNat 32 (write F .nearest 0x7fc00000
      (((see32 b).add .nearest (see32 c).neg).scale F.q)) := by
    change fadd b (fneg c) = _
    rw [fadd_eq, see32_neg]
  have p : (0:Int) < ↑(2^F.q : Nat) := by decide +kernel
  rw [see32_neg, e, e, see32_write, see32_write, ← read_write_neg]
  cases see32 b with
  | nan => cases see32 c <;> exact .inl rfl
  | infinity s => cases see32 c with
    | nan | finite => cases s <;> exact .inl rfl
    | infinity t => cases s <;> cases t <;> exact .inl rfl
  | finite v z => cases see32 c with
    | nan => exact .inl rfl
    | infinity s => cases s <;> exact .inl rfl
    | finite w y =>
      unfold Exact.neg Exact.add Exact.scale
      by_cases h : v = w
      · subst h
        have zero (u : Bool) : ∃ z', Fused.read F (write F .nearest 0x7fc00000 (.finite 0 u)) =
            .finite 0 z' := by
          cases u
          · exact ⟨false, by decide +kernel⟩
          · exact ⟨true, by decide +kernel⟩
        simp only [Int.add_right_neg, Int.zero_mul, Int.neg_zero]
        obtain ⟨z1, h1⟩ := zero (if Mode.nearest = .downward then negative v z || negative (-v) !y
          else negative v z && negative (-v) !y)
        obtain ⟨z2, h2⟩ := zero (!if Mode.nearest = .downward then negative v y || negative (-v) !z
          else negative v y && negative (-v) !z)
        exact .inr ⟨z1, z2, h1, h2⟩
      · refine .inl (congrArg _ ?_)
        dsimp only
        rw [show -((w + -v) * ↑(2^F.q : Nat)) = (v + -w) * ↑(2^F.q : Nat) by
          rw [← Int.neg_mul]; congr 1; omega]
        exact write_flag (Int.mul_ne_zero (by omega) (by omega)) _ _

theorem not_minus_zero {v : Int} {w : Bool} (n : a ≠ 0x80000000#32) (e : see32 a = .finite v w) :
    negative v w = decide (v < 0) := by
  have c := val_code a
  unfold negative
  by_cases v0 : v = 0
  · subst v0
    cases w with
    | false => rfl
    | true =>
      exfalso
      unfold see32 Fused.read at e
      dsimp only at e
      split at e
      · cases e
      · split at e
        · cases e
        · injection e with e1 e2
          rw [e2, ite_eq_left rfl] at e1
          have e2 : 2^31 ≤ a.toNat := of_decide_eq_true e2
          have v0 : value F.n (a.toNat % F.sign) = value F.n 0 := by
            rw [show value F.n 0 = 0 by decide]; omega
          have := value_inj v0
          rw [F_sign] at this
          have lt := a.isLt
          exact n (BitVec.eq_of_toNat_eq (show a.toNat = 2^31 by omega))
  · rw [decide_eq_false v0, Bool.false_and, Bool.or_false]

theorem fadd_near {p q : W} (h : Near (see32 p) (see32 q)) (n : a ≠ 0x80000000#32) :
    fadd a p = fadd a q := by
  rcases h with h | ⟨z, z', h, h'⟩
  · rw [fadd_eq, fadd_eq, h]
  rw [fadd_eq, fadd_eq, h, h']
  have m := fun v w => not_minus_zero (a := a) (v := v) (w := w) n
  cases e : see32 a with
  | nan => rfl
  | infinity s => rfl
  | finite v w =>
    unfold Exact.add Exact.scale
    rw [ite_eq_right (by decide), ite_eq_right (by decide), m v w e, Int.add_zero]
    by_cases v0 : v = 0
    · subst v0; rfl
    · exact congrArg _ (write_flag (Int.mul_ne_zero v0 (by decide +kernel)) _ _)

/-- `a + (b - c)` is `a - (c - b)` if `a` is not `-0`. -/
theorem fadd_fsub (n : a ≠ 0x80000000#32) : fadd a (fsub b c) = fsub a (fsub c b) :=
  fadd_near _ (fsub_near b c) n

/-! Words that are not `-0` -/

theorem not_minus_abs : a &&& 0x7fffffff#32 ≠ 0x80000000#32 := fun h => by
  have e : (a &&& 0x7fffffff#32).toNat = a.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  rw [h] at e
  change 2^31 = _ at e
  omega

theorem write_minus_zero {e : Exact}
    (h : BitVec.ofNat 32 (write F .nearest 0x7fc00000 e) = 0x80000000#32) :
    ∃ v z, e = .finite v z ∧ negative v z = true := by
  have l : write F .nearest 0x7fc00000 e < 2^32 := write_bound (f := F) (by decide) .nearest e
  have h : write F .nearest 0x7fc00000 e = 2^31 := by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l] at this
  cases e with
  | nan => exact absurd h (by decide)
  | infinity s => cases s <;> exact absurd h (by decide +kernel)
  | finite v z =>
    refine ⟨v, z, rfl, ?_⟩
    change F.pack (negative v z) (magnitude F .nearest (negative v z) v.natAbs) = 2^31 at h
    have b := Nat.lt_of_le_of_lt (magnitude_bound F .nearest (negative v z) v.natAbs) F.room
    cases g : negative v z with
    | true => rfl
    | false =>
      rw [g] at h b
      change magnitude F .nearest false v.natAbs = 2^31 at h
      change _ < 2^31 at b
      omega

theorem not_minus_square : fmul a a ≠ 0x80000000#32 := fun h => by
  rw [fmul_eq] at h
  obtain ⟨v, z, e, n⟩ := write_minus_zero h
  cases g : see32 a with
  | nan => rw [g] at e; cases e
  | infinity s => rw [g] at e; cases e
  | finite w y =>
    rw [g] at e
    unfold Exact.mul at e
    injection e with e1 e2
    rw [Bool.xor_self] at e2
    have : 0 ≤ w * w := by
      rcases Int.le_total 0 w with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    subst e1 e2
    unfold negative at n
    rw [Bool.and_false, Bool.or_false] at n
    have := of_decide_eq_true n
    omega

theorem fadd_minus_zero (h : fadd a b = 0x80000000#32) : a = 0x80000000#32 ∧ b = 0x80000000#32 := by
  have two : (0:Int) < ↑(2^F.q : Nat) := by decide +kernel
  have h0 := h
  rw [fadd_eq] at h
  obtain ⟨v, z, e, n⟩ := write_minus_zero h
  cases ga : see32 a with
  | nan => rw [ga] at e; cases see32 b <;> cases e
  | infinity s =>
    rw [ga] at e
    cases gb : see32 b with
    | nan => rw [gb] at e; cases e
    | infinity t => rw [gb] at e; cases s <;> cases t <;> cases e
    | finite => rw [gb] at e; cases e
  | finite x y => cases gb : see32 b with
    | nan => rw [ga, gb] at e; cases e
    | infinity t => rw [ga, gb] at e; cases e
    | finite u w =>
      have fa : finite a := by
        unfold see32 Fused.read at ga
        dsimp only at ga
        unfold finite
        split at ga
        · cases ga
        · split at ga
          · cases ga
          · omega
      have fb : finite b := by
        unfold see32 Fused.read at gb
        dsimp only at gb
        unfold finite
        split at gb
        · cases gb
        · split at gb
          · cases gb
          · omega
      have r := add_val fa fb
      change fadd a b = _ at r
      have t := stored (val a + val b)
        (negative (val a) (decide (F.sign ≤ a.toNat)) && negative (val b)
          (decide (F.sign ≤ b.toNat)))
      rw [← r, h0] at t
      have bound := (round_correct F (d := 1) (by decide) (val a + val b).natAbs).1
      rw [F_inf] at bound
      generalize hs : negative (val a + val b) (negative (val a) (decide (F.sign ≤ a.toNat)) &&
        negative (val b) (decide (F.sign ≤ b.toNat))) = s at t
      have t : 2^31 = if s then 2^31 + round F 1 (val a + val b).natAbs
        else round F 1 (val a + val b).natAbs := t
      cases s with
      | false => rw [ite_eq_right (by decide)] at t; omega
      | true =>
        rw [ite_eq_left rfl] at t
        have zero : (val a + val b).natAbs = 0 := by
          by_cases c : (val a + val b).natAbs = 0
          · exact c
          · have m := round_mono F (d := 1) (e := 1) (a := 1) (b := (val a + val b).natAbs)
              (by decide) (by decide) (by omega)
            rw [show round F 1 1 = 1 by decide +kernel] at m
            omega
        have zero : val a + val b = 0 := by omega
        rw [zero] at hs
        unfold negative at hs
        have side (c : W) (hc : val c = 0) (m : 2^31 ≤ c.toNat) : c = 0x80000000#32 := by
          have code := (val_code c).1
          rw [hc] at code
          have code := value_inj (code.symm.trans (show 0 = value F.n 0 by decide))
          have lt := c.isLt
          exact BitVec.eq_of_toNat_eq (show c.toNat = 2^31 by omega)
        have ca := val_code a
        have cb := val_code b
        simp only [Int.lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, F_sign] at hs
        have va : val a = 0 := by omega
        have vb : val b = 0 := by omega
        have ma : 2^31 ≤ a.toNat := by
          rcases hs.1 with h | h
          · omega
          · exact of_decide_eq_true h.2
        have mb : 2^31 ≤ b.toNat := by
          rcases hs.2 with h | h
          · omega
          · exact of_decide_eq_true h.2
        exact ⟨side a va ma, side b vb mb⟩

theorem not_minus_left (h : a ≠ 0x80000000#32) : fadd a b ≠ 0x80000000#32 :=
  fun g => h (fadd_minus_zero _ _ g).1
theorem not_minus_right (h : b ≠ 0x80000000#32) : fadd a b ≠ 0x80000000#32 :=
  fun g => h (fadd_minus_zero _ _ g).2
theorem not_minus_sub (h : a ≠ 0x80000000#32) : fsub a b ≠ 0x80000000#32 :=
  not_minus_left a (fneg b) h

theorem not_minus_sqrt (h : a ≠ 0x80000000#32) : sqrtf a ≠ 0x80000000#32 := fun g => by
  have g := congrArg BitVec.toNat g
  unfold sqrtf IEEE754.fsqrt at g
  dsimp only at g
  split at g
  · exact absurd g (by decide)
  · split at g
    · exact h (BitVec.eq_of_toNat_eq (by rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at g))
    · split at g
      · exact absurd g (by decide)
      · split at g
        · exact absurd g (by decide +kernel)
        · rename_i h1 h2 h3 h4
          have e := F.endpoint
          have room := F.room
          have two : F.sign = 2^31 := rfl
          rw [decide_eq_true_eq] at h3
          have b := (root_correct (q := F.q) (last := F.last) F.precision
            (show a.toNat % F.sign ≤ F.last by omega) (by rw [e]; exact F.one)).1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at g
          change _ = 2^31 at g
          omega

/-! ### Twice a number -/

theorem see32_two : see32 0x40000000#32 = .finite (2 * ↑(2^F.q : Nat)) false := by decide +kernel

/-- An addition of a number to itself is written as a product. -/
theorem fadd_self : fadd a a = fmul a 0x40000000#32 := by
  rw [fadd_eq, fmul_eq, see32_two]
  congr 2
  have pos : (0 : Int) < 2 * ↑(2^F.q : Nat) := by decide +kernel
  have n : negative (2 * ↑(2^F.q : Nat)) false = false := by
    unfold negative; rw [decide_eq_false (by omega), Bool.and_false, Bool.or_false]
  cases see32 a with
  | nan => rfl
  | infinity s =>
    unfold Exact.add Exact.scale Exact.mul
    rw [ite_eq_left rfl, ite_eq_right (by omega), n, Bool.xor_false]
  | finite v z =>
    unfold Exact.add Exact.scale Exact.mul
    rw [n, Bool.xor_false, ite_eq_right (by decide), Bool.and_self]
    refine congrArg (Exact.finite · _) ?_
    rw [← Int.mul_assoc]
    exact congrArg (· * _) (by omega)

/-! ### The sign of a NaN -/

theorem nan_abs (h : isNaN32 a = true) : isNaN32 (a &&& 0x7fffffff#32) = true := by
  have h : 0x7f800000 < a.toNat % 2^31 := of_decide_eq_true h
  have e : (a &&& 0x7fffffff#32).toNat = a.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  exact decide_eq_true (show 0x7f800000 < (a &&& 0x7fffffff#32).toNat % 2^31 by omega)
theorem nan_fneg (h : isNaN32 a = true) : isNaN32 (fneg a) = true := by
  have h : 0x7f800000 < a.toNat % 2^31 := of_decide_eq_true h
  have n : (fneg a).toNat = a.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  refine decide_eq_true ?_
  change 0x7f800000 < (fneg a).toNat % 2^31
  rwa [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
theorem sign_low (b : W) : (b &&& 0x80000000#32).toNat % 2^31 = 0 := by
  rw [BitVec.toNat_and, Nat.and_mod_two_pow]; exact Nat.and_zero _
theorem nan_or_sign (h : isNaN32 a = true) : isNaN32 (a ||| b &&& 0x80000000#32) = true := by
  have h : 0x7f800000 < a.toNat % 2^31 := of_decide_eq_true h
  refine decide_eq_true ?_
  change 0x7f800000 < (a ||| b &&& 0x80000000#32).toNat % 2^31
  rwa [BitVec.toNat_or, Nat.or_mod_two_pow, sign_low, Nat.or_zero]
theorem nan_or_minus (h : isNaN32 a = true) : isNaN32 (a ||| 0x80000000#32) = true :=
  nan_or_sign a 0x80000000#32 h
theorem nan_xor_sign (h : isNaN32 a = true) : isNaN32 (a ^^^ b &&& 0x80000000#32) = true := by
  have h : 0x7f800000 < a.toNat % 2^31 := of_decide_eq_true h
  refine decide_eq_true ?_
  change 0x7f800000 < (a ^^^ b &&& 0x80000000#32).toNat % 2^31
  rwa [BitVec.toNat_xor, Nat.xor_mod_two_pow, sign_low, Nat.xor_zero]

/-! ### A result that is a number has numbers as operands -/

theorem see32_nan {w : W} (h : isNaN32 w = true) : see32 w = .nan := by
  have h : 0x7f800000 < w.toNat % 2^31 := of_decide_eq_true h
  unfold see32 Fused.read
  exact ite_eq_left h

theorem nan_result : isNaN32 (BitVec.ofNat 32 (write F .nearest 0x7fc00000 .nan)) = true := by
  decide +kernel

theorem mul_nan (e : Exact) : e.mul .nan = .nan := by cases e <;> rfl
theorem nan_mul (e : Exact) : Exact.mul .nan e = .nan := by cases e <;> rfl
theorem add_nan (e : Exact) : e.add .nearest .nan = .nan := by cases e <;> rfl
theorem nan_add (e : Exact) : Exact.add .nearest .nan e = .nan := by cases e <;> rfl

theorem fadd_number (h : isNaN32 (fadd a b) = false) : isNaN32 a = false ∧ isNaN32 b = false := by
  constructor
  · cases g : isNaN32 a with
    | false => rfl
    | true => rw [fadd_eq, see32_nan g, nan_add] at h; exact nan_result.symm.trans h
  · cases g : isNaN32 b with
    | false => rfl
    | true => rw [fadd_eq, see32_nan g, add_nan] at h; exact nan_result.symm.trans h
theorem fneg_number (h : isNaN32 (fneg a) = false) : isNaN32 a = false := by
  have h : ¬ 0x7f800000 < (fneg a).toNat % 2^31 := of_decide_eq_false h
  have n : (fneg a).toNat = a.toNat ^^^ 2^31 := BitVec.toNat_xor ..
  rw [n, Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero] at h
  exact decide_eq_false h
theorem fsub_number (h : isNaN32 (fsub a b) = false) : isNaN32 a = false ∧ isNaN32 b = false :=
  have h := fadd_number (b := fneg b) _ h
  ⟨h.1, fneg_number _ h.2⟩
theorem fmul_number (h : isNaN32 (fmul a b) = false) : isNaN32 a = false ∧ isNaN32 b = false := by
  constructor
  · cases g : isNaN32 a with
    | false => rfl
    | true => rw [fmul_eq, see32_nan g, nan_mul] at h; exact nan_result.symm.trans h
  · cases g : isNaN32 b with
    | false => rfl
    | true => rw [fmul_eq, see32_nan g, mul_nan] at h; exact nan_result.symm.trans h
theorem fmaf_number (h : isNaN32 (fmaf a b c) = false) :
    (isNaN32 a = false ∧ isNaN32 b = false) ∧ isNaN32 c = false := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases g : isNaN32 a with
    | false => rfl
    | true => rw [fmaf_eq, see32_nan g, nan_mul, nan_add] at h; exact nan_result.symm.trans h
  · cases g : isNaN32 b with
    | false => rfl
    | true => rw [fmaf_eq, see32_nan g, mul_nan, nan_add] at h; exact nan_result.symm.trans h
  · cases g : isNaN32 c with
    | false => rfl
    | true =>
      rw [fmaf_eq, see32_nan g, show (Exact.nan).scale F.q = .nan from rfl, add_nan] at h
      exact nan_result.symm.trans h
theorem fnmaf_number (h : isNaN32 (fnmaf a b c) = false) :
    (isNaN32 a = false ∧ isNaN32 b = false) ∧ isNaN32 c = false :=
  have h := fmaf_number _ _ _ h
  ⟨⟨fneg_number _ h.1.1, h.1.2⟩, h.2⟩
theorem fnmul_number (h : isNaN32 (fnmul a b) = false) : isNaN32 a = false ∧ isNaN32 b = false :=
  have h := fmul_number _ _ h
  ⟨fneg_number _ h.1, h.2⟩

namespace Simproc
open Lean Meta Simp

/-- The sign of a constant. -/
simproc_decl fnegLit (fneg (BitVec.ofNat _ _)) := fun e => do
  let some n := lit? e.appArg! | return .continue
  if n ≥ 2^32 then return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit (n ^^^ 2^31))
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- The results of `plain`. A term of a long program has many equal parts, and each comparison of
two operands looks at the whole term. -/
initialize plainMemo : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}

partial def plainWith (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  match e with
  | .const ``MathCore.W _ => return mkApp (mkConst ``BitVec) (mkNatLit 32)
  | .const ``MathCore.W64 _ => return mkApp (mkConst ``BitVec) (mkNatLit 64)
  | .app f a =>
    if let some r := (← get)[e]? then return r
    let r := e.updateApp! (← plainWith f) (← plainWith a)
    modify (·.insert e r)
    return r
  | .mdata _ a => return e.updateMData! (← plainWith a)
  | .proj _ _ a => return e.updateProj! (← plainWith a)
  | .lam _ t b _ => return e.updateLambdaE! (← plainWith t) (← plainWith b)
  | .forallE _ t b _ => return e.updateForallE! (← plainWith t) (← plainWith b)
  | .letE _ t v b _ => return e.updateLetE! (← plainWith t) (← plainWith v) (← plainWith b)
  | _ => return e

/-- `e` with the types `W` and `W64` written as `BitVec`, so that equal terms are equal. -/
def plain (e : Expr) : BaseIO Expr :=
  plainMemo.modifyGet fun m => (plainWith e).run (if m.size > 2^18 then {} else m)

/-- The free variables of `e` in the order of a walk through it, and a code of its form. In the code
a variable is its place in that list, and a constant is the last part of its name. So the code does
not depend on the names of variables, on a namespace or on a file. -/
def newForm (e : Expr) : BaseIO (UInt64 × Array FVarId) := do
  let vars := (collectFVars {} e).fvarIds
  let places : Std.HashMap FVarId Nat := .ofList (vars.toList.zipIdx)
  let e := (← plain e).replace fun
    | .const (.str _ s) _ => some (.const (.str .anonymous s) [])
    | .fvar x => some (.const (.num .anonymous (places.getD x 0)) [])
    | _ => none
  return (e.hash, vars)

/-- The results of `formOf`. -/
initialize formMemo : IO.Ref (Std.HashMap Expr (UInt64 × Array FVarId)) ← IO.mkRef {}

/-- `newForm e`, computed once. -/
def formOf (e : Expr) : BaseIO (UInt64 × Array FVarId) := do
  if let some r := (← formMemo.get)[e]? then return r
  let r ← newForm e
  formMemo.modify fun m => (if m.size > 2^18 then {} else m).insert e r
  return r

/-- The place of `a` is behind `b`: constants are last, then the codes count, and for equal codes
the first variables that differ. The later one in the context is behind. So the order is the same in
each file. A comparison that looks at the terms would take the size of the unfolded term. -/
def after32 (a b : Expr) : MetaM Bool := do
  match lit? a, lit? b with
  | some _, none => return true
  | none, some _ => return false
  | _, _ =>
    let (c, xs) ← formOf a
    let (d, ys) ← formOf b
    if c != d then return c > d
    for x in xs, y in ys do
      if x != y then return (← x.getDecl).index > (← y.getDecl).index
    return false

/-- Order the first two operands by `after32`. -/
def order32 (e a b : Expr) (h : Name) : SimpM Step := do
  unless ← after32 a b do return .continue
  let h := mkAppN (mkConst h) e.getAppArgs
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .done { expr := r, proof? := h }

/-- A proof of `e ≠ -0`, if the form of `e` shows it. -/
partial def notMinus? (e : Expr) : MetaM (Option Expr) := do
  if let some n := lit? e then
    if n == 0x80000000 then return none
    return some (← mkDecideProof (← mkAppM ``Ne #[e, toExpr (0x80000000#32)]))
  match e.getAppFnArgs with
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) =>
    return if lit? m == some 0x7fffffff then some (mkApp (mkConst ``not_minus_abs) a) else none
  | (``MathCore.fmul, #[a, b]) =>
    return if (← plain a) == (← plain b) then some (mkApp (mkConst ``not_minus_square) a) else none
  | (``MathCore.fadd, #[a, b]) => do
    if let some h ← notMinus? a then return some (mkApp3 (mkConst ``not_minus_left) a b h)
    let some h ← notMinus? b | return none
    return some (mkApp3 (mkConst ``not_minus_right) a b h)
  | (``MathCore.fsub, #[a, b]) => do
    let some h ← notMinus? a | return none
    return some (mkApp3 (mkConst ``not_minus_sub) a b h)
  | (``MathCore.sqrtf, #[a]) => do
    let some h ← notMinus? a | return none
    return some (mkApp2 (mkConst ``not_minus_sqrt) a h)
  | _ =>
    -- a hypothesis about the values of `e`
    let x ← plain e
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (``Span.Is, #[y, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
      unless x == (← plain y) do continue
      let t := mkApp2 (mkConst ``Span.mem) (mkRawNatLit 0x80000000) S
      let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) t)
      unless r.isConstOf ``Bool.false do continue
      let no ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq t r)
      return some (mkApp4 (mkConst ``Span.Is.not_minus) y S d.toExpr no)
    return none

theorem fadd_fsub_left (n : a ≠ 0x80000000#32) : fadd (fsub b c) a = fsub a (fsub c b) :=
  (fadd_comm ..).trans (fadd_fsub a b c n)

theorem fsub_fsub_swap (n : fsub a b ≠ 0x80000000#32) (m : fsub c d ≠ 0x80000000#32) :
    fsub (fsub a b) (fsub d c) = fsub (fsub c d) (fsub b a) :=
  (fadd_fsub _ c d n).symm.trans (fadd_fsub_left _ a b m)

/-- `a + (b - c)` for an `a` that is not `-0`. A sum of two differences has two such forms, and
the order of `after32` says which one is taken. -/
simproc_decl flipFadd (fadd _ _) := fun e => do
  let #[x, y] := e.getAppArgs | return .continue
  let try' (thm : Name) (a t : Expr) : SimpM Step := do
    let (``MathCore.fsub, #[b, c]) := t.getAppFnArgs | return .continue
    let some n ← notMinus? a | return .continue
    let h := mkAppN (mkConst thm) #[a, b, c, n]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  let first := try' ``fadd_fsub x y
  let second := try' ``fadd_fsub_left y x
  let (first, second) := if ← after32 x y then (second, first) else (first, second)
  match ← first with
  | .continue _ => second
  | r => return r

simproc_decl orderFadd (fadd _ _) := fun e => do
  let a := e.getArg! 0
  if (lit? a).isNone then if (← plain a) == (← plain (e.getArg! 1)) then
    let h := mkApp (mkConst ``fadd_self) a
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  order32 e a (e.getArg! 1) ``fadd_comm
simproc_decl orderFmul (fmul _ _) := fun e => order32 e (e.getArg! 0) (e.getArg! 1) ``fmul_comm
simproc_decl orderFnmul (fnmul _ _) := fun e => order32 e (e.getArg! 0) (e.getArg! 1) ``fnmul_comm
simproc_decl orderFfma (fmaf _ _ _) := fun e => order32 e (e.getArg! 0) (e.getArg! 1) ``fmaf_comm
simproc_decl orderFnfma (fnmaf _ _ _) := fun e => order32 e (e.getArg! 0) (e.getArg! 1) ``fnmaf_comm

attribute [machine_float] fnegLit flipFadd orderFadd orderFmul orderFnmul orderFfma orderFnfma

/-- `+`, `*`, `&&&`, `|||`, `^^^` on words: to the left, and the operands in the order of `after32`.
-/
def orderWord32 (op assoc comm right : Name) (e : Expr) : SimpM Step := do
  let args := e.getAppArgs
  let #[_, _, _, _, a, b] := args | return .continue
  let done (h : Expr) : SimpM Step := do
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  if b.isAppOfArity op 6 then
    let h ← mkAppM assoc #[a, b.appFn!.appArg!, b.appArg!]
    return ← done (← mkEqSymm h)
  if a.isAppOfArity op 6 then
    if ← after32 a.appArg! b then return ← done (← mkAppM right #[a.appFn!.appArg!, a.appArg!, b])
  else if ← after32 a b then return ← done (← mkAppM comm #[a, b])
  return .continue

simproc_decl orderW32 ((_ : BitVec _) + _) :=
  orderWord32 ``HAdd.hAdd ``BitVec.add_assoc ``BitVec.add_comm ``add_right_comm'
simproc_decl orderX32 ((_ : BitVec _) * _) :=
  orderWord32 ``HMul.hMul ``BitVec.mul_assoc ``BitVec.mul_comm ``mul_right_comm'
simproc_decl orderAnd32 ((_ : BitVec _) &&& _) :=
  orderWord32 ``HAnd.hAnd ``BitVec.and_assoc ``BitVec.and_comm ``and_right_comm'
simproc_decl orderOr32 ((_ : BitVec _) ||| _) :=
  orderWord32 ``HOr.hOr ``BitVec.or_assoc ``BitVec.or_comm ``or_right_comm'
simproc_decl orderXor32 ((_ : BitVec _) ^^^ _) :=
  orderWord32 ``HXor.hXor ``BitVec.xor_assoc ``BitVec.xor_comm ``xor_right_comm'

end Simproc

end AsIf.Machine
