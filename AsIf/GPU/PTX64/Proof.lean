import AsIf.GPU.PTX64.Library
import AsIf.GPU.PTX64.Calls64
import AsIf.Machine.InRom
import AsIf.Machine.Proof
import AsIf.Machine.Step

/-!
What a proof about a function of the PTX library needs, beside the rules for all architectures.

The goals of `ptx_goal` differ from those of the CPUs in four ways. An access to memory has to be
aligned: `ptx_aligned`. The address of a table is unknown, and a table starts at 0 of its own chunk:
`Table.chunk`. `shl` and `shr` with an unknown count have a test, because a large count gives 0:
`shl_fits`. Two words are compared with `==` and two `ult` instead of a borrow: `borrow_from`.
-/

namespace AsIf.GPU.PTX64

open AsIf.Machine Sym AsIf.Math64

/-! ## Functions -/

/-- For a function without a table. -/
abbrev noTable : Chunk := ⟨0, 0, 0⟩

/-- For a function that uses the table `t`. -/
def Table.chunk (t : Table) : Chunk := ⟨0, t.size, t.data⟩

/-- One more function that is called, with its theorem. -/
theorem HasMath64.call {W : World} (h : HasMath64 W) {f : Func} {c : Spec} {l : List Callee}
    (m : f ∈ Lib.library) (g : Fulfils W f c) (r : Linked W l) : Linked W (f.callee c :: l) :=
  .cons (h.find f m) g r

theorem HasMath64.table {W : World} (h : HasMath64 W) {f : Func} {t : Table} {r : List Nat}
    (m : t ∈ Lib.tables) (e : f.tables = t.name :: r) : Rom W f t.chunk t.align := by
  unfold Rom
  rw [e]
  exact ⟨t, h.tables t m, rfl, rfl, rfl⟩

/-! ## Contracts -/

open Lean Meta in
/-- `Spec.f c i args` for a contract `c` with a name is the function of the contract, and `Spec.pre`
its precondition. -/
def openContract (e : Expr) : MetaM (Option Expr) := do
  -- The field `k` of the structure `c`, applied to `args`.
  let field (c : Expr) (k : Nat) (args : Array Expr) : MetaM (Option Expr) := do
    let mut c ← whnfCore c
    while !(c.isAppOf ``Sym.Callee.mk || c.isAppOf ``Spec.mk) do
      let some d ← unfoldDefinition? c | return none
      c ← whnfCore d
    return some (← Goal.reduceUser (mkAppN c.getAppArgs[k]! args).headBeta)
  let a := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``Sym.Callee.pre => if a.size = 2 then field a[0]! 1 a[1:] else return none
  | some ``Sym.Callee.f => if a.size = 3 then field a[0]! 2 a[1:] else return none
  | some ``Spec.pre => if a.size = 2 then field a[0]! 2 a[1:] else return none
  | some ``Spec.f => if a.size = 3 then field a[0]! 3 a[1:] else return none
  | _ => return none

open Lean Meta Simp in
/-- `openContract` as a rewrite. Its proof is about this one term, so that the kernel never has to
compare a goal with the goal before. -/
simproc_decl open_contract (_) := fun e => do
  let some e' ← Lean.Meta.withDefault (openContract e) | return .continue
  return .visit { expr := e', proof? := ← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e') }

open Lean Meta Elab Tactic in
/-- Open the contracts in `hp`. -/
elab "ptx_contract_hp" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.userName == `hp then
        let t ← transform (← instantiateMVars d.type) (pre := fun e => do
          return (← openContract e).elim .continue .visit)
        g ← g.replaceLocalDeclDefEq d.fvarId t
    replaceMainGoal [g]

/-- Write the preconditions and results of the contracts in the goal and in `hp` with the functions
of `AsIf.Math64`. -/
macro "ptx_contract" : tactic => `(tactic|
  (ptx_contract_hp; simp (config := { zeta := false, zetaDelta := false, failIfUnchanged := false })
    only [↓open_contract, AsIf.Machine.lo_up]))

/-! A register whose bits are open for a NaN: `∀ b, Tag.d.Same b v → ..` in the goal, for the result
`v` of an `abs`, a `neg` or arithmetic. -/

theorem same_d {b v : W64} (h : Tag.d.Same b v) (n : isNaN64 v = false) : b = v :=
  h.resolve_right fun e => by rw [n] at e; cases e.2

theorem same_s {b : W64} {v : W} (h : Tag.s.Same b (up v)) (n : isNaN32 v = false) : lo b = v := by
  have h : lo b = lo (up v) ∨ isNaN32 (lo b) = true ∧ isNaN32 (lo (up v)) = true := h
  rw [AsIf.Machine.lo_up] at h
  exact h.resolve_right fun e => by rw [n] at e; cases e.2

/-- Every NaN is above a number, whatever its sign: `setp.lt.u64` after `abs.f64`. -/
theorem nan_ult {b c : W64} (h : isNaN64 b = true) (l : c.toNat ≤ 0x7ff0000000000001) :
    BitVec.ult b c = false := by
  have : 0x7ff0000000000000 < b.toNat := by
    have := of_decide_eq_true h
    have := Nat.mod_le b.toNat (2^63)
    omega
  rw [BitVec.ult, decide_eq_false_iff_not]
  omega

theorem nan_ult32 {b c : W} (h : isNaN32 b = true) (l : c.toNat ≤ 0x7f800001) :
    BitVec.ult b c = false := by
  have : 0x7f800000 < b.toNat := by
    have := of_decide_eq_true h
    have := Nat.mod_le b.toNat (2^31)
    omega
  rw [BitVec.ult, decide_eq_false_iff_not]
  omega

/-- A result of 32 bits is less than `2^32`. -/
theorem word_lt (a : W) : (up a).toNat < 2^32 := AsIf.Machine.up_lt a

/-! ## Alignment -/

theorem aligned_of {k : Nat} {x m : W64} (hm : m.toNat = 2^k - 1) (h : x.toNat % 2^k = 0) :
    bit64 (x &&& m == 0#64) ≠ 0#64 := by
  have e : x &&& m = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, h]
    rfl
  rw [e]
  decide

theorem aligned_add {k : Nat} {a b : W64} (h : a.toNat % 2^k = 0) (g : b.toNat % 2^k = 0)
    (l : k ≤ 64 := by decide) : (a + b).toNat % 2^k = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l), Nat.add_mod, h, g]
  exact Nat.zero_mod _

theorem aligned_mul {k : Nat} {a b : W64} (h : b.toNat % 2^k = 0) (l : k ≤ 64 := by decide) :
    (a * b).toNat % 2^k = 0 := by
  rw [BitVec.toNat_mul, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l), Nat.mul_mod, h, Nat.mul_zero]
  exact Nat.zero_mod _

theorem aligned_shl {k n : Nat} {a : W64} (h : (2^n % 2^k == 0) = true)
    (l : k ≤ 64 := by decide) : (a <<< n).toNat % 2^k = 0 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 l),
    Nat.mul_mod, eq_of_beq h, Nat.mul_zero]
  exact Nat.zero_mod _

/-- The parts of the sum in `ptx_aligned`. -/
macro "ptx_aligned_sum" : tactic => `(tactic|
  repeat first
    | with_reducible assumption
    | exact aligned_shl rfl
    | decide
    | exact aligned_mul (by decide)
    | refine aligned_add ?_ ?_)

/-- An address is a multiple of 8 or of 4. It is a sum with the address of the table, which
`ptx_goal` knows to be aligned, and multiples of 8 or 4. -/
macro "ptx_aligned" : tactic => `(tactic|
  first
    | refine aligned_of (k := 3) rfl ?_ <;> ptx_aligned_sum
    | refine aligned_of (k := 2) rfl ?_ <;> ptx_aligned_sum)

/-! ## Shifts and comparisons -/

/-- The test of a count that is computed in 32 bits, such as `lo x - 11#32`. -/
theorem fits_sub {a : W64} {k : BitVec 32} (h : k.toNat ≤ a.toNat) (g : a.toNat < 64) :
    BitVec.ult (lo a - k) 64#32 = true := by
  have := k.isLt
  rw [BitVec.ult, decide_eq_true_iff, BitVec.toNat_sub, show (lo a).toNat = a.toNat % 2^32 from
    BitVec.toNat_setWidth .., BitVec.toNat_ofNat]
  omega

theorem fits {s : W64} (h : s.toNat < 64) : BitVec.ult (lo s) 64#32 = true := by
  rw [← BitVec.sub_zero (lo s)]
  exact fits_sub (Nat.zero_le _) h

/-- A shift that is less than the width. -/
theorem shl_fits {a s : W64} (h : s.toNat < 64) :
    (bif BitVec.ult (lo s) 64#32 then a <<< (s.toNat % 64) else 0#64) = a <<< s.toNat := by
  rw [fits h, Bool.cond_true, Nat.mod_eq_of_lt h]

theorem shr_fits {a s : W64} (h : s.toNat < 64) :
    (bif BitVec.ult (lo s) 64#32 then a >>> (s.toNat % 64) else 0#64) = a >>> s.toNat := by
  rw [fits h, Bool.cond_true, Nat.mod_eq_of_lt h]

/-- A signed comparison of numbers with 32 bits: the semantics extends their signs. -/
@[machine_simp] theorem slt_sx32 (a b : W) :
    BitVec.slt (a.signExtend 64) (b.signExtend 64) = BitVec.slt a b := by
  unfold BitVec.slt
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]

@[machine_simp] theorem slt_sx32_lit (a : W) (c : W64) (h : (c.setWidth 32).signExtend 64 = c) :
    BitVec.slt (a.signExtend 64) c = BitVec.slt a (c.setWidth 32) := by
  rw [← slt_sx32, h]

@[machine_simp] theorem slt_lit_sx32 (a : W) (c : W64) (h : (c.setWidth 32).signExtend 64 = c) :
    BitVec.slt c (a.signExtend 64) = BitVec.slt (c.setWidth 32) a := by
  rw [← slt_sx32, h]

theorem ult64 (s : W) : BitVec.ult s 64#32 = decide (s.toNat < 64) := rfl

/-- The low word of a pair after a shift to the right by less than 128, as NVPTX computes it: `shr`
and `shl` give 0 for a count of 64 or more. -/
theorem shrLo_code (h l : W64) {s : W} (n : s.toNat < 128) :
    (bif BitVec.slt s 64#32 then
        (bif BitVec.ult s 64#32 then l >>> (s.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - s) 64#32 then h <<< ((64#32 - s).toNat % 64) else 0#64
      else bif BitVec.ult (s - 64#32) 64#32 then h >>> ((s - 64#32).toNat % 64) else 0#64) =
      shrLo h l (s.toNat % 128) := by
  have e : BitVec.slt s 64#32 = decide (s.toNat < 64) := by
    unfold BitVec.slt
    have := BitVec.toInt_eq_toNat_cond s
    rw [show (64#32).toInt = 64 from rfl, decide_eq_decide]
    split at this <;> omega
  rw [e, ult64, ult64, ult64, Nat.mod_eq_of_lt n, shrLo_eq]
  by_cases c : s.toNat < 64
  · have t : (64#32 - s).toNat = 64 - s.toNat := by
      rw [BitVec.toNat_sub, show (64#32).toNat = 64 from rfl]; omega
    rw [decide_eq_true c, Bool.cond_true, Bool.cond_true, Bool.cond_true, t]
    by_cases z : s.toNat = 0
    · rw [z]; simp
    · rw [decide_eq_true (by omega : 64 - s.toNat < 64), Bool.cond_true,
        Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt (by omega : 64 - s.toNat < 64)]
  · have t : (s - 64#32).toNat = s.toNat - 64 := by
      rw [BitVec.toNat_sub, show (64#32).toNat = 64 from rfl]; omega
    rw [decide_eq_false c, Bool.cond_false, Bool.cond_false, t,
      decide_eq_true (by omega : s.toNat - 64 < 64), Bool.cond_true,
      Nat.mod_eq_of_lt (by omega : s.toNat - 64 < 64)]

/-- The same with a count `b` whose upper half is not used. -/
theorem shrLo_code64 (h l b : W64) (n : (lo b).toNat < 128) :
    (bif BitVec.slt (lo b) 64#32 then
        (bif BitVec.ult (lo b) 64#32 then l >>> (b.toNat % 64) else 0#64) |||
          bif BitVec.ult (64#32 - lo b) 64#32 then h <<< ((64#64 - b).toNat % 64) else 0#64
      else bif BitVec.ult (lo b - 64#32) 64#32 then h >>> ((b - 64#64).toNat % 64) else 0#64) =
      shrLo h l ((lo b).toNat % 128) := by
  have e : (lo b).toNat = b.toNat % 2^32 := BitVec.toNat_setWidth ..
  have := b.isLt
  have e1 : b.toNat % 64 = (lo b).toNat % 64 := by omega
  have e2 : (64#64 - b).toNat % 64 = (64#32 - lo b).toNat % 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, show (64#64).toNat = 64 from rfl,
      show (64#32).toNat = 64 from rfl]
    omega
  have e3 : (b - 64#64).toNat % 64 = (lo b - 64#32).toNat % 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, e, show (64#64).toNat = 64 from rfl,
      show (64#32).toNat = 64 from rfl]
    omega
  rw [e1, e2, e3, shrLo_code h l n]

theorem shr_code64 (h b : W64) (n : (lo b).toNat < 128) :
    (bif BitVec.ult (lo b) 64#32 then h >>> (b.toNat % 64) else 0#64) =
      h >>> ((lo b).toNat % 128) := by
  have e : (lo b).toNat = b.toNat % 2^32 := BitVec.toNat_setWidth ..
  rw [ult64, Nat.mod_eq_of_lt n]
  by_cases c : (lo b).toNat < 64
  · rw [decide_eq_true c, Bool.cond_true, show b.toNat % 64 = (lo b).toNat by omega]
  · rw [decide_eq_false c, Bool.cond_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    · rfl
    · exact Nat.lt_of_lt_of_le h.isLt (Nat.pow_le_pow_right (by decide) (by omega))

/-- A borrow by a comparison of the upper words, and of the lower ones if these are equal. -/
theorem borrow_words (a b : W64) (c : Bool) :
    ((a == b && !c) || BitVec.ult b a) = !borrowOut a b c := by
  have e : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]
  refine Bool.eq_iff_iff.mpr ?_
  rw [e]
  unfold borrowOut BitVec.ult
  cases c <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_or,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not,
      Bool.toNat_true, Bool.toNat_false] <;> omega

theorem borrow_from {a b : W64} {c q v : Bool} (t : borrowOut a b c = q)
    (h : ((a == b && !c) || BitVec.ult b a) = v) : q = !v := by
  rw [← t, ← h, borrow_words, Bool.not_not]

/-! ## Conversions -/

/-- A number that has an integer part of `w` bits is no NaN. -/
theorem num_of_cuts {w : Nat} {s : W64} (h : Range.Cuts w s) : isNaN64 s = false := by
  have := Range.finite_iff.mp h.1
  exact Range.nan_iff.mpr (by omega)

/-- The integer of `cvt.rzi`, where the rounded number fits. -/
theorem cvt32 {s : W64} (h : Range.Cuts 32 s) :
    lo (bif isNaN64 s || isNaN64 s then 0x80000000#64 else (Un.d2iA 32).eval s) = d2i32 s := by
  rw [num_of_cuts h]
  exact (congrArg lo h.i32.2).trans (AsIf.Machine.lo_up _)

theorem cvt64 {s : W64} (h : Range.Cuts 64 s) :
    (bif isNaN64 s || isNaN64 s then 0x8000000000000000#64 else (Un.d2iA 64).eval s) =
      d2i64 s := by
  rw [num_of_cuts h]
  exact h.i64.2

/-- `cvt` of a NaN gives the smallest number, but not where the value is known to be small. -/
theorem num_of_small {s a b c : W64} :
    (bif dlt (dabs s) c then bif isNaN64 s || isNaN64 s then a else b else 0#64) =
      bif dlt (dabs s) c then b else 0#64 := by
  cases h : dlt (dabs s) c
  · rfl
  · have n := Range.nan_iff.mp (Range.dlt_key.mp h).1
    have a := Range.key_abs (dabs s)
    have b := Range.key_abs s
    rw [Range.abs_toNat] at a
    rw [show isNaN64 s = false from Range.nan_iff.mpr (by omega)]
    rfl

end AsIf.GPU.PTX64
