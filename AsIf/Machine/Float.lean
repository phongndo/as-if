import AsIf.Machine.Glue

/-!
A normal form for binary64 expressions, for two programs that differ in the order of the operands
and in the places of the signs. All equations hold for all words, also for a NaN, whose result is
one fixed word.

`dnmul a b` is `-a * b` and `dfnma a b c` is `-a * b + c`. A sign on a factor goes into the name of
the operation, and a sign on a constant goes into the constant. `-a * b` and `-(a * b)` are equal as
numbers but can differ in the sign of a NaN: this does not matter where they are operands.
-/

namespace AsIf.Machine

open AsIf.Math64 Grid Format Fused

/-! ### What an operation sees of a word -/

abbrev see (a : W64) : Exact := Fused.read Float64.F a.toNat

theorem see_neg (a : W64) : see (dneg a) = (see a).neg := by
  have l := a.isLt
  have e : (dneg a).toNat = a.toNat ^^^ 2^63 := BitVec.toNat_xor ..
  have m : (a.toNat ^^^ 2^63) % 2^63 = a.toNat % 2^63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have t : (a.toNat ^^^ 2^63).testBit 63 = !a.toNat.testBit 63 := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, Bool.xor_true]
  have big : ∀ n < 2^64, decide (2^63 ≤ n) = n.testBit 63 := fun n h => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by omega)
  have s : decide (2^63 ≤ a.toNat ^^^ 2^63) = !decide (2^63 ≤ a.toNat) := by
    rw [big _ (Nat.xor_lt_two_pow l (by decide)), big _ l, t]
  have r : ∀ n, Fused.read Float64.F n = if Float64.F.inf < n % 2^63 then .nan
      else if n % 2^63 = Float64.F.inf then .infinity (decide (2^63 ≤ n))
      else .finite (if decide (2^63 ≤ n) then -↑(value Float64.F.n (n % 2^63))
        else ↑(value Float64.F.n (n % 2^63))) (decide (2^63 ≤ n)) := fun _ => rfl
  unfold see
  rw [e, r, r, m, s]
  generalize decide (2^63 ≤ a.toNat) = t
  split
  · rfl
  · split
    · rfl
    · cases t <;> simp [Exact.neg]

theorem mul_comm' (a b : Exact) : a.mul b = b.mul a := by
  cases a <;> cases b <;> simp only [Exact.mul, Int.mul_comm, Bool.xor_comm]

theorem negative_neg (v : Int) (z : Bool) : negative (-v) (!z) = !negative v z := by
  unfold negative
  rcases Int.lt_trichotomy v 0 with h | h | h
  · simp [h, Int.lt_asymm h, Int.ne_of_lt h]
  · simp [h]
  · simp [Int.lt_asymm h, Int.ne_of_gt h, h]

theorem neg_mul' (a b : Exact) : a.neg.mul b = (a.mul b).neg := by
  cases a <;> cases b <;>
    simp only [Exact.mul, Exact.neg, negative_neg, Int.neg_mul, Bool.not_xor, Int.neg_eq_zero]
  all_goals split <;> first | rfl | simp only [Bool.xor_not]

theorem neg_neg' (a : Exact) : a.neg.neg = a := by
  cases a <;> simp only [Exact.neg, Int.neg_neg, Bool.not_not]

theorem mul_neg' (a b : Exact) : a.mul b.neg = (a.mul b).neg := by
  rw [mul_comm', neg_mul', mul_comm']

theorem add_comm' (a b : Exact) : a.add .nearest b = b.add .nearest a := by
  cases a <;> cases b <;>
    simp only [Exact.add, Int.add_comm, Bool.and_comm, reduceCtorEq, ite_false]
  split <;> rename_i h
  · rw [ite_eq_left h.symm, h]
  · rw [ite_eq_right fun e => h e.symm]

/-! ### Order of the operands -/

variable (a b c d x y : W64) (n : Nat)

theorem dmul_eq : dmul a b = BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000
    ((see a).mul (see b))) := rfl
theorem dfma_eq : dfma a b c = BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000
    (((see a).mul (see b)).add .nearest ((see c).scale Float64.F.q))) := rfl
theorem dadd_eq : dadd a b = BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000
    (((see a).add .nearest (see b)).scale Float64.F.q)) := rfl

theorem dmul_comm : dmul a b = dmul b a := by rw [dmul_eq, dmul_eq, mul_comm']
theorem dadd_comm : dadd a b = dadd b a := by rw [dadd_eq, dadd_eq, add_comm']
theorem dfma_comm : dfma a b c = dfma b a c := by rw [dfma_eq, dfma_eq, mul_comm']

/-- `-a * b`. -/
def dnmul (a b : W64) : W64 := dmul (dneg a) b

theorem dnmul_comm : dnmul a b = dnmul b a := by
  unfold dnmul; rw [dmul_eq, dmul_eq, see_neg, see_neg, neg_mul', neg_mul', mul_comm']

/-- `-(a * b) + c` with one rounding. -/
def dfnma (a b c : W64) : W64 := dfma (dneg a) b c

theorem dfnma_comm : dfnma a b c = dfnma b a c := by
  unfold dfnma; rw [dfma_eq, dfma_eq, see_neg, see_neg, neg_mul', neg_mul', mul_comm']

/-! ### Signs -/

@[machine_float] theorem dneg_dneg : dneg (dneg a) = a := by
  show (a ^^^ _) ^^^ _ = a
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[machine_float] theorem dmul_dneg_left : dmul (dneg a) b = dnmul a b := rfl
@[machine_float] theorem dmul_dneg_right : dmul a (dneg b) = dnmul a b := by
  rw [dmul_comm]; exact dnmul_comm ..
@[machine_float] theorem dnmul_dneg_left : dnmul (dneg a) b = dmul a b := by
  unfold dnmul; rw [dneg_dneg]
@[machine_float] theorem dnmul_dneg_right : dnmul a (dneg b) = dmul a b := by
  rw [dnmul_comm, dnmul_dneg_left, dmul_comm]
@[machine_float] theorem dnmul_lit_right :
    dnmul a (BitVec.ofNat 64 n) = dmul a (dneg (BitVec.ofNat 64 n)) := (dmul_dneg_right ..).symm
@[machine_float] theorem dnmul_lit_left :
    dnmul (BitVec.ofNat 64 n) b = dmul (dneg (BitVec.ofNat 64 n)) b := rfl

@[machine_float] theorem dfma_dneg_left : dfma (dneg a) b c = dfnma a b c := rfl
@[machine_float] theorem dfma_dneg_right : dfma a (dneg b) c = dfnma a b c := by
  rw [dfma_comm]; exact dfnma_comm ..
@[machine_float] theorem dfnma_dneg_left : dfnma (dneg a) b c = dfma a b c := by
  unfold dfnma; rw [dneg_dneg]
@[machine_float] theorem dfnma_dneg_right : dfnma a (dneg b) c = dfma a b c := by
  rw [dfnma_comm, dfnma_dneg_left, dfma_comm]
@[machine_float] theorem dfnma_lit_right :
    dfnma a (BitVec.ofNat 64 n) c = dfma a (dneg (BitVec.ofNat 64 n)) c := (dfma_dneg_right ..).symm
@[machine_float] theorem dfnma_lit_left :
    dfnma (BitVec.ofNat 64 n) b c = dfma (dneg (BitVec.ofNat 64 n)) b c := rfl

@[machine_float] theorem dadd_dneg : dadd a (dneg b) = dsub a b := rfl
@[machine_float] theorem dneg_dadd : dadd (dneg a) b = dsub b a := by rw [dadd_comm]; rfl
@[machine_float] theorem dsub_lit :
    dsub a (BitVec.ofNat 64 n) = dadd a (dneg (BitVec.ofNat 64 n)) := rfl
@[machine_float] theorem dsub_dneg : dsub a (dneg b) = dadd a b := by
  show dadd a (dneg (dneg b)) = _
  rw [dneg_dneg]

/-! ### A sign inside of a product that is an operand -/

/-- The number of `-a * b`. -/
theorem see_dmul_dneg : see (dmul (dneg a) b) = see (dneg (dmul a b)) := by
  rw [see_neg, dmul_eq, dmul_eq, see_neg, neg_mul']
  generalize (see a).mul (see b) = e
  have key : ∀ e : Exact, see (BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000 e)) =
      Fused.read Float64.F (write Float64.F .nearest 0x7ff8000000000000 e) := fun e => by
    have l : write Float64.F .nearest 0x7ff8000000000000 e < 2^64 :=
      write_bound (f := Float64.F) (by decide) .nearest e
    show Fused.read _ (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt l]
  rw [key, key]
  cases e with
  | nan => decide +kernel
  | infinity s => cases s <;> decide +kernel
  | finite v z =>
    show Fused.read _ (Float64.F.pack (negative (-v) !z)
        (magnitude _ .nearest (negative (-v) !z) (-v).natAbs)) =
      (Fused.read _ (Float64.F.pack (negative v z)
        (magnitude _ .nearest (negative v z) v.natAbs))).neg
    rw [negative_neg, Int.natAbs_neg, show magnitude Float64.F .nearest (!negative v z) v.natAbs =
      magnitude Float64.F .nearest (negative v z) v.natAbs from rfl]
    have b := Nat.lt_of_le_of_lt (magnitude_bound Float64.F .nearest (negative v z) v.natAbs)
      Float64.F.room
    rw [read_pack _ b, read_pack _ b]
    split
    · rfl
    · split
      · rfl
      · cases negative v z <;> simp [Exact.neg]

section
variable {a b}
theorem dfma_see {p q : W64} (h : see p = see q) : dfma p x y = dfma q x y ∧ dfma x p y = dfma x q y ∧
    dfma x y p = dfma x y q := by simp only [dfma_eq, h, and_self]
theorem dmul_see {p q : W64} (h : see p = see q) : dmul p x = dmul q x ∧ dmul x p = dmul x q := by
  simp only [dmul_eq, h, and_self]
theorem dadd_see {p q : W64} (h : see p = see q) : dadd p x = dadd q x ∧ dadd x p = dadd x q := by
  simp only [dadd_eq, h, and_self]
end

@[machine_float] theorem dfma_product_1 :
    dfma (dnmul a b) x y = dfnma (dmul a b) x y := (dfma_see x y (see_dmul_dneg a b)).1
@[machine_float] theorem dfma_product_2 :
    dfma x (dnmul a b) y = dfnma x (dmul a b) y :=
  (dfma_see x y (see_dmul_dneg a b)).2.1.trans (dfma_dneg_right ..)
@[machine_float] theorem dfma_product_3 :
    dfma x y (dnmul a b) = dfma x y (dneg (dmul a b)) := (dfma_see x y (see_dmul_dneg a b)).2.2
@[machine_float] theorem dfnma_product_1 :
    dfnma (dnmul a b) x y = dfma (dmul a b) x y := by
  rw [dfnma_comm]
  exact (dfma_see (dneg x) y (see_dmul_dneg a b)).2.1.trans
    ((dfma_dneg_right ..).trans (dfnma_dneg_left ..) |>.trans (dfma_comm ..))
@[machine_float] theorem dfnma_product_2 :
    dfnma x (dnmul a b) y = dfma x (dmul a b) y := by
  rw [dfnma_comm, dfnma_product_1, dfma_comm]
@[machine_float] theorem dfnma_product_3 :
    dfnma x y (dnmul a b) = dfnma x y (dneg (dmul a b)) :=
  (dfma_see (dneg x) y (see_dmul_dneg a b)).2.2
@[machine_float] theorem dadd_product_1 : dadd (dnmul a b) x = dsub x (dmul a b) :=
  (dadd_see x (see_dmul_dneg a b)).1.trans (dneg_dadd ..)
@[machine_float] theorem dadd_product_2 : dadd x (dnmul a b) = dsub x (dmul a b) :=
  (dadd_see x (see_dmul_dneg a b)).2
@[machine_float] theorem dsub_product_1 :
    dsub (dnmul a b) x = dsub (dneg (dmul a b)) x := (dadd_see (dneg x) (see_dmul_dneg a b)).1
@[machine_float] theorem dmul_product_1 : dmul (dnmul a b) x = dnmul (dmul a b) x :=
  (dmul_see x (see_dmul_dneg a b)).1
@[machine_float] theorem dmul_product_2 : dmul x (dnmul a b) = dnmul x (dmul a b) :=
  (dmul_see x (see_dmul_dneg a b)).2.trans (dmul_dneg_right ..)
@[machine_float] theorem dnmul_product_1 : dnmul (dnmul a b) x = dmul (dmul a b) x := by
  rw [dnmul_comm]
  exact (dmul_see (dneg x) (see_dmul_dneg a b)).2.trans
    ((dmul_dneg_right ..).trans (dnmul_dneg_left ..) |>.trans (dmul_comm ..))
@[machine_float] theorem dnmul_product_2 : dnmul x (dnmul a b) = dmul x (dmul a b) := by
  rw [dnmul_comm, dnmul_product_1, dmul_comm]

/-! ### The order of the operands -/

section
variable {w : Nat} (x y z : BitVec w)
theorem add_right_comm' : x + y + z = x + z + y := by
  rw [BitVec.add_assoc, BitVec.add_comm y, ← BitVec.add_assoc]
theorem mul_right_comm' : x * y * z = x * z * y := by
  rw [BitVec.mul_assoc, BitVec.mul_comm y, ← BitVec.mul_assoc]
theorem and_right_comm' : x &&& y &&& z = x &&& z &&& y := by
  rw [BitVec.and_assoc, BitVec.and_comm y, ← BitVec.and_assoc]
theorem or_right_comm' : x ||| y ||| z = x ||| z ||| y := by
  rw [BitVec.or_assoc, BitVec.or_comm y, ← BitVec.or_assoc]
theorem xor_right_comm' : x ^^^ y ^^^ z = x ^^^ z ^^^ y := by
  rw [BitVec.xor_assoc, BitVec.xor_comm y, ← BitVec.xor_assoc]
end

namespace Simproc
open Lean Meta Simp

/-- The sign of a constant. -/
simproc_decl dnegLit (dneg (BitVec.ofNat _ _)) := fun e => do
  let some n := lit? e.appArg! | return .continue
  if n ≥ 2^64 then return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit (n ^^^ 2^63))
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- The place of `a` is behind `b`. -/
def after (a b : Expr) : Bool :=
  match lit? a, lit? b with
  | some _, none => true
  | none, some _ => false
  | _, _ => a.hash > b.hash

/-- Order the first two operands by their hash codes, constants last. A comparison that looks at the
terms would take the size of the unfolded term. -/
def order (e a b : Expr) (h : Name) : SimpM Step := do
  unless after a b do return .continue
  let h := mkAppN (mkConst h) e.getAppArgs
  let some (_, _, r) := (← inferType h).eq? | return .continue
  return .done { expr := r, proof? := h }

simproc_decl orderAdd (dadd _ _) := fun e => order e (e.getArg! 0) (e.getArg! 1) ``dadd_comm
simproc_decl orderMul (dmul _ _) := fun e => order e (e.getArg! 0) (e.getArg! 1) ``dmul_comm
simproc_decl orderNmul (dnmul _ _) := fun e => order e (e.getArg! 0) (e.getArg! 1) ``dnmul_comm
simproc_decl orderFma (dfma _ _ _) := fun e => order e (e.getArg! 0) (e.getArg! 1) ``dfma_comm
simproc_decl orderNfma (dfnma _ _ _) := fun e => order e (e.getArg! 0) (e.getArg! 1) ``dfnma_comm

attribute [machine_float] dnegLit orderAdd orderMul orderNmul orderFma orderNfma

/-- `+`, `*`, `&&&`, `|||`, `^^^` on words: to the left, and the operands in the order of `after`. -/
def orderWord (op assoc comm right : Name) (e : Expr) : SimpM Step := do
  let args := e.getAppArgs
  let #[_, _, _, _, a, b] := args | return .continue
  let done (h : Expr) : SimpM Step := do
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := h }
  if b.isAppOfArity op 6 then
    let h ← mkAppM assoc #[a, b.appFn!.appArg!, b.appArg!]
    return ← done (← mkEqSymm h)
  if a.isAppOfArity op 6 then
    if after a.appArg! b then return ← done (← mkAppM right #[a.appFn!.appArg!, a.appArg!, b])
  else if after a b then return ← done (← mkAppM comm #[a, b])
  return .continue

simproc_decl orderW ((_ : BitVec _) + _) :=
  orderWord ``HAdd.hAdd ``BitVec.add_assoc ``BitVec.add_comm ``add_right_comm'
simproc_decl orderX ((_ : BitVec _) * _) :=
  orderWord ``HMul.hMul ``BitVec.mul_assoc ``BitVec.mul_comm ``mul_right_comm'
simproc_decl orderAnd ((_ : BitVec _) &&& _) :=
  orderWord ``HAnd.hAnd ``BitVec.and_assoc ``BitVec.and_comm ``and_right_comm'
simproc_decl orderOr ((_ : BitVec _) ||| _) :=
  orderWord ``HOr.hOr ``BitVec.or_assoc ``BitVec.or_comm ``or_right_comm'
simproc_decl orderXor ((_ : BitVec _) ^^^ _) :=
  orderWord ``HXor.hXor ``BitVec.xor_assoc ``BitVec.xor_comm ``xor_right_comm'

attribute [machine_ac] orderW orderX orderAnd orderOr orderXor

end Simproc

end AsIf.Machine
