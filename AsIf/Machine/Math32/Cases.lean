import AsIf.Machine.Proof
import AsIf.Machine.Link32
import AsIf.Machine.Math32.Float
import AsIf.Machine.Math32.Span
import AsIf.Machine.Math32.Binades
import AsIf.Machine.Diff

/-!
`word_cases [f, g]` proves a goal of `word_goal` for a function whose definition uses `f` and `g`.
It goes through the tests of the program. On each path it keeps, for each word that is compared with
constants, the set of its values, and so it knows which tests can still have both results. At the
end of a path it unfolds the definition, whose tests are decided in the same way, and compares both
sides after `machine_norm`. What it cannot prove is left as a goal.

A search in a table of cases and a loop with a constant number of steps are unfolded.
-/

namespace AsIf.Machine

open AsIf.MathCore Sym

/-! ### The loops of `C.lean` -/

/-- `search`, from the case `i` on. -/
def scan {ρ : Type} (f : Nat → Option ρ) : Nat → Nat → Option ρ
  | _, 0 => none
  | i, n+1 => match f i with
    | some r => some r
    | none => scan f (i+1) n

theorem search_add {ρ : Type} (f : Nat → Option ρ) (n i : Nat) :
    search f (i + n) = match search f i with
      | some r => some r
      | none => scan f i n := by
  induction n generalizing i with
  | zero => cases search f i <;> rfl
  | succ n ih =>
    rw [show i + (n+1) = i+1 + n by omega, ih, search, scan]
    cases search f i <;> rfl

theorem search_scan {ρ : Type} (f : Nat → Option ρ) (n : Nat) : search f n = scan f 0 n := by
  have := search_add f n 0
  rwa [Nat.zero_add] at this

section
variable {ρ : Type} {f : Nat → Option ρ} {i n : Nat} {r : Option ρ}
theorem scan_none (h : f i = none) (g : scan f (i+1) n = r) : scan f i (n+1) = r := by
  rw [scan, h]; exact g
theorem scan_some {v : ρ} (h : f i = some v) : scan f i (n+1) = some v := by rw [scan, h]
theorem scan_cond {v : ρ} {c : Bool} (h : f i = cond c (some v) none) :
    scan f i (n+1) = cond c (some v) (scan f (i+1) n) := by
  rw [scan, h]; cases c <;> rfl
end

theorem loop_step {σ : Type} (f : Nat → σ → σ) (n : Nat) (s : σ) :
    loop f (n+1) s = f n (loop f n s) :=
  rfl

/-! ### Rules -/

@[machine_simp] theorem toNat_lt32 (x : W) : (x.toNat < 4294967296) = True := eq_true x.isLt
@[machine_simp] theorem df_eta (p : DF) : DF.mk p.hi p.lo = p := rfl

/-- The last bit of the word that a Bloom filter makes: the program looks at its low half. -/
@[machine_simp] theorem and_one_low (a : W64) : (a &&& 1#64 == 0#64) = (lo a &&& 1#32 == 0#32) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj,
    BitVec.toNat_and, BitVec.toNat_and, show
      (lo a).toNat = a.toNat % 2^32 from BitVec.toNat_setWidth ..]
  change a.toNat &&& (2^1 - 1) = 0 ↔ a.toNat % 2^32 &&& (2^1 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  omega

@[machine_simp] theorem and_63 (a : W) : (a &&& 63#32).toNat = a.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
@[machine_simp] theorem and_63' (a : W64) : (a &&& 63#64).toNat = a.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6

@[machine_simp] theorem fabsf_and (a : W) : fabsf a = a &&& 0x7fffffff#32 := rfl
@[machine_simp] theorem xor_fneg (a : W) : a ^^^ 0x80000000#32 = fneg a := rfl
@[machine_simp] theorem shr_toNat (a : W) (n : Nat) (h : 26 ≤ n) :
    (a >>> n).toNat % 64 = (a >>> n).toNat := by
  refine Nat.mod_eq_of_lt ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_left this (by decide)) (by omega)

theorem bloom_bits (A B : W64) (a b : Nat) (h : b < 64) :
    ((A >>> a &&& 1#64) <<< b &&& B == 0#64) =
    (lo (A >>> a) &&& lo (B >>> b) &&& 1#32 == 0#32) := by
  have one (X : W64) : X &&& 1#64 = if X.getLsbD 0 then 1#64 else 0#64 := by
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]; cases X.getLsbD 0 <;> rfl
  have low (X Y : W64) : (lo X &&& lo Y &&& 1#32 == 0#32) = !(X.getLsbD 0 && Y.getLsbD 0) := by
    rw [← lo_and, ← and_one_low, one, BitVec.getLsbD_and]
    cases X.getLsbD 0 && Y.getLsbD 0 <;> rfl
  rw [low, one]
  cases A >>> a |>.getLsbD 0 with
  | false => rw [Bool.false_and]; simp
  | true =>
    have : (1#64 <<< b &&& B == 0#64) = !B.getLsbD b := by
      cases g : B.getLsbD b with
      | true =>
        refine beq_false_of_ne fun e => ?_
        have := congrArg (·.getLsbD b) e
        simp [h] at this
        rw [BitVec.getLsbD_eq_getElem h, this] at g; cases g
      | false =>
        refine beq_iff_eq.mpr (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
        by_cases k : i = b
        · subst k; simp [g]
        · simp; intro _ _ _; omega
    simpa using this

@[machine_simp] theorem shr_shr32 (a : W) (m n : Nat) : a >>> m >>> n = a >>> (m + n) :=
  (BitVec.shiftRight_add a m n).symm
@[machine_simp] theorem and_31_mod (a : W) : (a &&& 31#32).toNat % 64 = (a &&& 31#32).toNat := by
  refine Nat.mod_eq_of_lt ?_
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
@[machine_simp] theorem and_63_mod (a : W) : (a &&& 63#32).toNat % 64 = (a &&& 63#32).toNat := by
  refine Nat.mod_eq_of_lt ?_
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-- `A >>> a` and `B >>> b` both have the last bit, as x86-64 tests it. -/
@[machine_simp ↓] theorem bloom_mod (A B : W64) (a b : Nat) :
    ((A >>> a &&& 1#64) <<< (b % 64) &&& B == 0#64) =
      (lo (A >>> a) &&& lo (B >>> (b % 64)) &&& 1#32 == 0#32) :=
  bloom_bits _ _ _ _ (Nat.mod_lt _ (by decide))
@[machine_simp ↓] theorem bloom_shr (A B : W64) (a : Nat) (y : W) (n : Nat) (h : 26 ≤ n) :
    ((A >>> a &&& 1#64) <<< (y >>> n).toNat &&& B == 0#64) =
      (lo (A >>> a) &&& lo (B >>> (y >>> n).toNat) &&& 1#32 == 0#32) :=
  bloom_bits _ _ _ _ (shr_toNat y n h ▸ Nat.mod_lt _ (by decide))

/-! The last bit of a byte that is made of tests -/

@[machine_simp] theorem or_and_one (a b : W) :
    (a ||| b) &&& 1#32 = a &&& 1#32 ||| b &&& 1#32 := BitVec.and_or_distrib_right
@[machine_simp] theorem or_bit_zero (a : W) (p : Bool) :
    (a &&& 1#32 ||| bit p == 0#32) = (a &&& 1#32 == 0#32 && !p) := by
  cases p with
  | false => rw [show bit false = 0#32 from rfl, BitVec.or_zero, Bool.not_false, Bool.and_true]
  | true =>
    rw [Bool.not_true, Bool.and_false]
    refine beq_false_of_ne fun e => ?_
    have := congrArg (·.getLsbD 0) e
    simp [bit] at this
/-- Two masks from `sbb`. -/
@[machine_simp] theorem masks_and_one (p q : Bool) :
    (0#32 - bit p ^^^ (0#32 - bit q)) &&& 1#32 = bit (p != q) := by
  cases p <;> cases q <;> decide

theorem cond_yes {α : Sort u} {c : Bool} {a b : α} (h : c = true) : cond c a b = a := by rw [h]; rfl
theorem cond_no {α : Sort u} {c : Bool} {a b : α} (h : c = false) : cond c a b = b := by rw [h]; rfl

section
variable {c a b : Bool} {G H : Prop}
theorem Branch.known_yes (h : c = true) (g : G) : Branch c G H :=
  ⟨fun _ => g, fun e => by simp [h] at e⟩
theorem Branch.known_no (h : c = false) (g : H) : Branch c G H :=
  ⟨fun e => by simp [h] at e, fun _ => g⟩
theorem Branch.change (h : c = a) (g : Branch a G H) : Branch c G H := h ▸ g
theorem Branch.and (g : Branch a (Branch b G H) H) : Branch (a && b) G H := by
  cases a with
  | true => exact g.yes rfl
  | false => exact ⟨nofun, fun _ => g.no rfl⟩
theorem Branch.or (g : Branch a G (Branch b G H)) : Branch (a || b) G H := by
  cases a with
  | true => exact ⟨fun _ => g.yes rfl, nofun⟩
  | false => exact g.no rfl
theorem Branch.not (g : Branch a H G) : Branch (!a) G H := by
  cases a with
  | true => exact ⟨nofun, fun _ => g.yes rfl⟩
  | false => exact ⟨fun _ => g.no rfl, nofun⟩
theorem Branch.set {x : W} {S T U : Span} {C : Span.Cond} (h : Span.Is x S) (e : C.holds x = c)
    (hT : Span.inter S C.set = T) (hU : Span.minus S C.set = U)
    (yes : Span.Is x T → c = true → G) (no : Span.Is x U → c = false → H) : Branch c G H :=
  ⟨fun g => yes (h.yes e hT g) g, fun g => no (h.no e hU g) g⟩
theorem by_set {x : W} {S T U : Span} {C : Span.Cond} (h : Span.Is x S) (e : C.holds x = c)
    (hT : Span.inter S C.set = T) (hU : Span.minus S C.set = U)
    (yes : Span.Is x T → c = true → G) (no : Span.Is x U → c = false → G) : G := by
  cases g : c with
  | true => exact yes (h.yes e hT g) g
  | false => exact no (h.no e hU g) g
theorem of_same {u : W64} {e : W} (no : isNaN32 e = false → lo u = e → G)
    (nan : Span.Is (lo u) Span.nans → Span.Is e Span.nans → G) (h : Tag.s.Same u (up e)) : G := by
  have h : lo u = e ∨ isNaN32 (lo u) = true ∧ isNaN32 e = true := by
    have h : lo u = lo (up e) ∨ isNaN32 (lo u) = true ∧ isNaN32 (lo (up e)) = true := h
    rwa [lo_up] at h
  cases g : isNaN32 e with
  | true =>
    refine nan (.nan ?_) (.nan g)
    rcases h with h | h
    · rwa [h]
    · exact h.1
  | false =>
    rcases h with h | h
    · exact no g h
    · exact nomatch h.2.symm.trans g
theorem of_same_simp {u : W64} {e e' : W} (q : e = e') (no : isNaN32 e' = false → lo u = e' → G)
    (nan : Span.Is (lo u) Span.nans → Span.Is e' Span.nans → G) (h : Tag.s.Same u (up e)) : G := by
  subst q; exact of_same no nan h
theorem nans_word {x : W} (h : Span.Is x Span.nans) : isNaN32 x = true := by
  unfold Span.Is Span.nans Span.mem Span.mem Span.mem at h
  rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff] at h
  exact decide_eq_true (show 0x7f800000 < x.toNat % 2^31 by omega)
theorem nans_abs {x : W} (h : Span.Is (x &&& 0x7fffffff#32) Span.nans) : Span.Is x Span.nans := by
  have h : 0x7f800000 < (x &&& 0x7fffffff#32).toNat % 2^31 := of_decide_eq_true (nans_word h)
  have e : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
  exact .nan (decide_eq_true (show 0x7f800000 < x.toNat % 2^31 by omega))
theorem nans_neg {x : W} (h : Span.Is (fneg x) Span.nans) : Span.Is x Span.nans := by
  have := nan_fneg _ (nans_word h)
  rw [fneg_fneg] at this
  exact .nan this
theorem number_nan {u : W64} {e : W} (h : isNaN32 e = false) :
    Span.Is (lo u) Span.nans → Span.Is e Span.nans → G :=
  fun _ g => nomatch (nans_word g).symm.trans h
/-- One of the words of a small set. -/
theorem by_point {x : W} {a : Nat} {l : Span} (h : Span.Is x ((a, a)::l))
    (yes : Span.Is x [(a, a)] → G) (no : Span.Is x l → G) : G := by
  unfold Span.Is Span.mem at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · refine yes ?_
    unfold Span.Is Span.mem
    rw [h, Bool.true_or]
  · exact no h
theorem in_span {x : W} {S T : Span} (h : Span.Is x S) (e : Span.minus S T = []) : Span.Is x T := by
  have m : Span.mem x.toNat (Span.minus S T) = false := by rw [e]; rfl
  unfold Span.Is at *
  rw [Span.mem_minus, h, Bool.true_and] at m
  cases g : Span.mem x.toNat T with
  | true => rfl
  | false => rw [g] at m; cases m
theorem nan_operand {p q : Bool} (h : q = false → p = false) (e : p = true) : q = true := by
  cases q with
  | true => rfl
  | false => exact nomatch (h rfl).symm.trans e
theorem by_bool (yes : c = true → G) (no : c = false → G) : G := by
  cases g : c with
  | true => exact yes g
  | false => exact no g
end

/-- A `cond` whose first value is not in the set has the second one, and the other way round. -/
theorem span_cond_no {c : Bool} {x y : W} {S T : Span} (h : Span.Is (cond c x y) S)
    (g : Span.Is x T) (e : Span.inter T S = []) : c = false ∧ Span.Is y S := by
  cases c with
  | false => exact ⟨rfl, h⟩
  | true => exact (g.meet h e).absurd.elim
theorem span_cond_yes {c : Bool} {x y : W} {S T : Span} (h : Span.Is (cond c x y) S)
    (g : Span.Is y T) (e : Span.inter T S = []) : c = true ∧ Span.Is x S := by
  cases c with
  | false => exact (g.meet h e).absurd.elim
  | true => exact ⟨rfl, h⟩

theorem span_of_sub {a c : W} {S : Span} (h : Span.Is (a - c + c) S) : Span.Is a S := by
  rwa [BitVec.sub_add_cancel] at h
theorem span_of_add {a c : W} {S : Span} (h : Span.Is (a + c - c) S) : Span.Is a S := by
  rwa [BitVec.add_sub_cancel] at h

namespace Cases
open Lean Meta Elab Tactic Simproc

deriving instance Lean.ToExpr for Span.Step
deriving instance Lean.ToExpr for Span.Test
deriving instance Lean.ToExpr for Span.Cond

/-- `e` as an atom and the steps from it to `e`, the last step first. -/
partial def steps (e : Expr) : Expr × List Span.Step :=
  let go (a : Expr) (s : Span.Step) := let (x, l) := steps a; (x, s::l)
  match e.getAppFnArgs with
  | (``MathCore.fabsf, #[a]) => go a .abs
  | (``MathCore.fneg, #[a]) => go a .neg
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) =>
    if lit? m == some 0x7fffffff then go a .abs
    else if lit? m == some 0x80000000 then go a .sign
    else match lit? m, a.getAppFnArgs with
    | some m, (``HShiftRight.hShiftRight, #[_, _, _, _, x, k]) => match k.nat? with
      | some k => if k < 31 && m + 1 == 2^(31-k) then go x (.exponent k) else (e, [])
      | none => (e, [])
    | _, _ => (e, [])
  | (``HXor.hXor, #[_, _, _, _, a, m]) =>
    if lit? m == some 0x80000000 then go a .neg else (e, [])
  | (``HAdd.hAdd, #[_, _, _, _, a, m]) => match lit? m with
    | some c => go a (.add c)
    | none => (e, [])
  | (``HSub.hSub, #[_, _, _, _, a, m]) => match lit? m with
    | some c => go a (.sub c)
    | none => (e, [])
  | (``HShiftRight.hShiftRight, #[_, _, _, _, a, k]) => match k.nat? with
    | some k => go a (.shr k)
    | none => (e, [])
  | _ => (e, [])

/-- `e` as a condition on one word, equal to `e` by unfolding. -/
partial def view (e : Expr) : MetaM (Option (Option Expr × Span.Cond)) := do
  let test (a b : Expr) (right left : Span.Test) : Option (Option Expr × Span.Cond) :=
    match lit? a, lit? b with
    | none, some k => let (x, l) := steps a; some (some x, .test right k l)
    | some k, none => let (x, l) := steps b; some (some x, .test left k l)
    | some _, some k => some (some a, .test right k [])
    | none, none => none
  let no (r : Option (Option Expr × Span.Cond)) := r.map fun (x, c) => (x, Span.Cond.not c)
  let two (a b : Expr) (f : Span.Cond → Span.Cond → Span.Cond) := do
    let some (x, c) ← view a | return none
    let some (y, d) ← view b | return none
    match x, y with
    | some x, some y => return if (← plain x) == (← plain y) then some (some x, f c d) else none
    | some x, none | none, some x => return some (some x, f c d)
    | none, none => return some (none, f c d)
  match e.getAppFnArgs with
  | (``Bool.true, #[]) => return some (none, .lit true)
  | (``Bool.false, #[]) => return some (none, .lit false)
  | (``Bool.not, #[a]) => return no (← view a)
  | (``Bool.and, #[a, b]) => two a b .and
  | (``Bool.or, #[a, b]) => two a b .or
  | (``bne, #[t, _, a, b]) =>
    if t.isConstOf ``Bool then two a b .xor
    else return if isWord t then no (test a b .eq .eq') else none
  | (``BEq.beq, #[t, _, a, b]) =>
    if t.isConstOf ``Bool then two a b .iff
    else return if isWord t then test a b .eq .eq' else none
  | (``BitVec.ult, #[w, a, b]) => return if w.nat? == some 32 then test a b .ult .ugt else none
  | (``BitVec.ule, #[w, a, b]) => return if w.nat? == some 32 then test a b .ule .uge else none
  | (``BitVec.slt, #[w, a, b]) => return if w.nat? == some 32 then test a b .slt .sgt else none
  | (``BitVec.sle, #[w, a, b]) => return if w.nat? == some 32 then test a b .sle .sge else none
  | (``MathCore.flt, #[a, b]) => return test a b .flt .fgt
  | (``MathCore.fle, #[a, b]) => return test a b .fle .fge
  | (``MathCore.feq, #[a, b]) => return test a b .feq .feq'
  | (``isNaN32, #[a]) => match lit? a with
    | none => let (x, l) := steps a; return some (some x, .test .nan 0 l)
    | some _ => return none
  | _ => return none
where
  isWord (t : Expr) : Bool :=
    t.isConstOf ``MathCore.W || t.isAppOfArity ``BitVec 1 && t.appArg!.nat? == some 32

def boolEq (a : Expr) (b : Bool) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) a (toExpr b)

/-- `C.holds x = e` -/
def holds (x : Expr) (C : Span.Cond) (e : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp2 (mkConst ``Span.Cond.holds) x (toExpr C)) e)

/-- `f S C.set = T`, for the kernel to compute. -/
def sets (f : Name) (S : Expr) (C : Span.Cond) (T : Span) : MetaM Expr := do
  let T := toExpr T
  mkExpectedTypeHint (← mkEqRefl T)
    (← mkEq (mkApp2 (mkConst f) S (mkApp (mkConst ``Span.Cond.set) (toExpr C))) T)

/-- Whether the sets of values decide `e`, with a proof of `e = true` or `e = false`. -/
def ask (e : Expr) : MetaM (Option (Bool × Expr)) := do
  if e.isAppOfArity ``isNaN32 1 then if let some n := lit? e.appArg! then
    let b : Bool := 0x7f800000 < n % 2^31
    return some (b, ← mkExpectedTypeHint (← mkEqRefl (toExpr b)) (← mkEq e (toExpr b)))
  let some (x, C) ← view e | return none
  let x := x.getD (toExpr (0#32))
  if x.hasLooseBVars then return none
  let (h, S, s) ← known x
  if (Span.minus s C.set).isEmpty then
    return some (true, ← mkAppM ``Span.Is.true #[h, ← holds x C e, ← sets ``Span.minus S C []])
  if (Span.inter s C.set).isEmpty then
    return some (false, ← mkAppM ``Span.Is.false #[h, ← holds x C e, ← sets ``Span.inter S C []])
  return none

/-- For a proof `h` of `isNaN32 e = false`: a proof of `isNaN32 t = false` if `t` is an operand in
`e`, at any depth. -/
partial def operand (t e h : Expr) : MetaM (Option Expr) := do
  if (← plain e) == (← plain t) then return some h
  let two (thm : Name) (a b : Expr) := do
    let h ← mkAppM thm #[a, b, h]
    if let some r ← operand t a (← mkAppM ``And.left #[h]) then return some r
    operand t b (← mkAppM ``And.right #[h])
  let three (thm : Name) (a b c : Expr) := do
    let h ← mkAppM thm #[a, b, c, h]
    let ab ← mkAppM ``And.left #[h]
    if let some r ← operand t a (← mkAppM ``And.left #[ab]) then return some r
    if let some r ← operand t b (← mkAppM ``And.right #[ab]) then return some r
    operand t c (← mkAppM ``And.right #[h])
  match e.getAppFnArgs with
  | (``MathCore.fadd, #[a, b]) => two ``fadd_number a b
  | (``MathCore.fsub, #[a, b]) => two ``fsub_number a b
  | (``MathCore.fmul, #[a, b]) => two ``fmul_number a b
  | (``fnmul, #[a, b]) => two ``fnmul_number a b
  | (``MathCore.fmaf, #[a, b, c]) => three ``fmaf_number a b c
  | (``fnmaf, #[a, b, c]) => three ``fnmaf_number a b c
  | (``MathCore.fneg, #[a]) => operand t a (← mkAppM ``fneg_number #[a, h])
  | _ => return none

/-- A proof of `isNaN32 t = false` from a hypothesis about the result of a computation with `t`. -/
def number? (t : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``Span.Is, #[e, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    unless (Span.minus (← setOf S) Span.numbers).isEmpty && t.occurs e do continue
    let no : Span := []
    let h ← mkAppM ``Span.Is.number #[d.toExpr, ← mkExpectedTypeHint (← mkEqRefl (toExpr no))
      (← mkEq (mkApp2 (mkConst ``Span.minus) S (mkConst ``Span.numbers)) (toExpr no))]
    if let some r ← operand t e h then return some r
  return none

/-- What `nan?` has found with the present hypotheses. -/
initialize nans : IO.Ref (Array FVarId × Std.HashMap Expr (Option Expr)) ← IO.mkRef (#[], {})

mutual
/-- A proof of `isNaN32 t = true` for a computation with a NaN. -/
partial def nan? (t : Expr) : MetaM (Option Expr) := do
  let here := (← getLCtx).getFVarIds
  let (there, old) ← nans.get
  if here == there then if let some r := old.get? t then return r
  let r ← nanOf t
  let (there, old) ← nans.get
  nans.set (here, (if here == there then old else {}).insert t r)
  return r

partial def nanOf (t : Expr) : MetaM (Option Expr) := do
  if let some (b, h) ← ask (mkApp (mkConst ``isNaN32) t) then return if b then some h else none
  let sign (thm comm : Name) (a b : Expr) : MetaM (Option Expr) := do
    let signOf (e : Expr) : Option Expr := match e.getAppFnArgs with
      | (``HAnd.hAnd, #[_, _, _, _, x, m]) => if lit? m == some 0x80000000 then some x else none
      | _ => none
    if let some x := signOf b then
      let some h ← nan? a | return none
      return some (← mkAppM thm #[a, x, h])
    let some x := signOf a | return none
    let some h ← nan? b | return none
    let h ← mkAppM thm #[b, x, h]
    let same ← mkAppM ``congrArg #[mkConst ``isNaN32, ← mkAppM comm #[a, b]]
    return some (← mkEqTrans same h)
  let through (thm : Name) (xs : Array Expr) : MetaM (Option Expr) := do
    for x in xs do
      let some h ← nan? x | continue
      let no ← mkEq (mkApp (mkConst ``isNaN32) t) (mkConst ``Bool.false)
      let f ← withLocalDeclD `h no fun g => do
        let p ← mkAppM thm (xs.push g)
        let some r ← pick x p | return none
        return some (← mkLambdaFVars #[g] r)
      let some f := f | continue
      return some (← mkAppM ``nan_operand #[f, h])
    return none
  match t.getAppFnArgs with
  | (``MathCore.DF.hi, #[p]) | (``MathCore.DF.lo, #[p]) => do
    let some v ← find (pair p) | return none
    let some h ← nan? (v.getArg! (if t.isAppOf ``MathCore.DF.hi then 0 else 1)) | return none
    return some (← mkExpectedTypeHint h (boolEq (mkApp (mkConst ``isNaN32) t) true))
  | (``MathCore.fneg, #[a]) => do
    let some h ← nan? a | return none
    return some (← mkAppM ``nan_fneg #[a, h])
  | (``HAnd.hAnd, #[_, _, _, _, a, m]) => do
    unless lit? m == some 0x7fffffff do return none
    let some h ← nan? a | return none
    return some (← mkAppM ``nan_abs #[a, h])
  | (``HOr.hOr, #[_, _, _, _, a, b]) =>
    if lit? b == some 0x80000000 then
      let some h ← nan? a | return none
      return some (← mkAppM ``nan_or_minus #[a, h])
    sign ``nan_or_sign ``BitVec.or_comm a b
  | (``HXor.hXor, #[_, _, _, _, a, b]) => sign ``nan_xor_sign ``BitVec.xor_comm a b
  | (``MathCore.fadd, xs) => through ``fadd_number xs
  | (``MathCore.fsub, xs) => through ``fsub_number xs
  | (``MathCore.fmul, xs) => through ``fmul_number xs
  | (``fnmul, xs) => through ``fnmul_number xs
  | (``MathCore.fmaf, xs) => through ``fmaf_number xs
  | (``fnmaf, xs) => through ``fnmaf_number xs
  | _ => return none
where
  /-- The part of a conjunction that is about `x`. -/
  pick (x p : Expr) : MetaM (Option Expr) := do
    let ty ← whnfR (← inferType p)
    if ty.isAppOfArity ``And 2 then
      if let some r ← pick x (← mkAppM ``And.left #[p]) then return some r
      pick x (← mkAppM ``And.right #[p])
    else match ty.eq? with
      | some (_, l, _) =>
        return if l.isAppOfArity ``isNaN32 1 && l.appArg! == x then some p else none
      | none => return none
end

/-- Both sides are a NaN. -/
simproc_decl askAlike (Alike _ _) := fun e => do
  let #[a, b] := e.getAppArgs | return .continue
  let some h ← nan? a | return .continue
  let some g ← nan? b | return .continue
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue (← mkAppM ``Alike.nan #[h, g]) }

open Simp in
/-- A test whose result is known on this path. -/
def askStep (e : Expr) : SimpM Simp.Step := do
  let some (b, h) ← ask e | return .continue
  return .done { expr := toExpr b, proof? := h }

simproc_decl askUlt (BitVec.ult _ _) := askStep
simproc_decl askUle (BitVec.ule _ _) := askStep
simproc_decl askSlt (BitVec.slt _ _) := askStep
simproc_decl askSle (BitVec.sle _ _) := askStep
simproc_decl askEq ((_ : BitVec _) == _) := askStep
simproc_decl askFlt (MathCore.flt _ _) := askStep
simproc_decl askFle (MathCore.fle _ _) := askStep
simproc_decl askFeq (MathCore.feq _ _) := askStep
simproc_decl askNan (isNaN32 _) := fun e => do
  if let some (b, h) ← ask e then return .done { expr := toExpr b, proof? := h }
  if let some h ← number? e.appArg! then return .done { expr := mkConst ``Bool.false, proof? := h }
  let some h ← numberIn e.appArg! | return .continue
  return .done { expr := mkConst ``Bool.false, proof? := h }
simproc_decl askNot (Bool.not _) := askStep
simproc_decl askAnd (Bool.and _ _) := askStep
simproc_decl askOr (Bool.or _ _) := askStep

/-- A condition of a contract, from what is known on this path. -/
simproc_decl askSpan (Span.Is _ _) := fun e => do
  let #[x, T] := e.getAppArgs | return .continue
  if x.hasLooseBVars then return .continue
  let t ← setOf T
  let (h, S, s) ← known x
  unless (Span.minus s t).isEmpty do return .continue
  let no : Span := []
  let h ← mkAppM ``in_span #[h, ← mkExpectedTypeHint (← mkEqRefl (toExpr no))
    (← mkEq (mkApp2 (mkConst ``Span.minus) S T) (toExpr no))]
  return .done { expr := mkConst ``True, proof? := ← mkEqTrue (← mkExpectedTypeHint h e) }

/-- First the condition, then only the side that is taken. -/
simproc_decl condFirst (cond _ _ _) := fun e => do
  let #[α, c, a, b] := e.getAppArgs | return .continue
  let r ← Simp.simp c
  let result (v : Bool) (h : Expr) : MetaM Simp.Step := do
    let u ← getLevel α
    return .visit {
      expr := if v then a else b
      proof? := mkApp5 (mkConst (if v then ``cond_yes else ``cond_no) [u]) α c a b h }
  if r.expr.isConstOf ``Bool.true then return ← result true (← r.getProof)
  if r.expr.isConstOf ``Bool.false then return ← result false (← r.getProof)
  return .continue

/-- The cases of a search one after the other, until one is found or cannot be decided. -/
partial def scanFrom (f : Expr) (i n : Nat) : SimpM Simp.Result := do
  let e ← mkAppM ``scan #[f, mkNatLit i, mkNatLit n]
  let ty := (← whnf (← inferType e)).appArg!
  if n = 0 then
    let r := mkApp (mkConst ``Option.none [0]) ty
    return { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }
  let fi := mkApp f (mkNatLit i)
  let r ← Simp.simp fi.headBeta
  let h ← mkExpectedTypeHint (← r.getProof) (← mkEq fi r.expr)
  let args (more : Array Expr) (thm : Name) : Expr :=
    mkAppN (mkConst thm) (#[ty, f, mkNatLit i, mkNatLit (n-1)] ++ more)
  let done (r : Expr) (h : Expr) : MetaM Simp.Result := do
    return { expr := r, proof? := ← mkExpectedTypeHint h (← mkEq e r) }
  match r.expr.getAppFnArgs with
  | (``Option.none, _) =>
    let next ← scanFrom f (i+1) (n-1)
    done next.expr (args #[next.expr, h, ← next.getProof] ``scan_none)
  | (``Option.some, #[_, v]) => done r.expr (args #[v, h] ``scan_some)
  | (``cond, #[_, c, v, _]) =>
    let (``Option.some, #[_, w]) := v.getAppFnArgs | throwError "search: no case{indentExpr r.expr}"
    let rest ← mkAppM ``scan #[f, mkNatLit (i+1), mkNatLit (n-1)]
    done (← mkAppM ``cond #[c, v, rest]) (args #[w, c, h] ``scan_cond)
  | _ => throwError "search: no case{indentExpr r.expr}"

simproc_decl searchCases (search _ _) := fun e => do
  let #[_, f, n] := e.getAppArgs | return .continue
  let some n := n.nat? | return .continue
  let r ← scanFrom f 0 n
  let h ← mkEqTrans (← mkAppM ``search_scan #[f, mkNatLit n]) (← r.getProof)
  return .visit { expr := r.expr, proof? := h }

simproc_decl scanCases (scan _ _ _) := fun e => do
  let #[_, f, i, n] := e.getAppArgs | return .continue
  let some i := i.nat? | return .continue
  let some n := n.nat? | return .continue
  let r ← scanFrom f i n
  if r.expr == e then return .continue
  return .visit { expr := r.expr, proof? := ← r.getProof }

/-- A closed number, for example `stepsTo 0#32 (12#32 - 1#32)`. -/
def closedNat (n : Expr) : MetaM (Option Nat) := do
  if let some n := n.nat? then return some n
  if n.hasFVar || n.hasMVar then return none
  match ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) n) with
  | .lit (.natVal n) => return some n
  | _ => return none

/-- A loop with a constant number of steps. -/
simproc_decl loopStep (loop _ _ _) := fun e => do
  let #[_, f, n, s] := e.getAppArgs | return .continue
  let some n ← closedNat n | return .continue
  if n = 0 then
    return .visit { expr := s, proof? := ← mkExpectedTypeHint (← mkEqRefl s) (← mkEq e s) }
  let r := mkApp2 f (mkNatLit (n-1)) (← mkAppM ``loop #[f, mkNatLit (n-1), s])
  return .visit { expr := r.headBeta
                  proof? := ← mkExpectedTypeHint (← mkAppM ``loop_step #[f, mkNatLit (n-1), s])
                    (← mkEq e r.headBeta) }

/-- `0` and `1` as in `x != 0`. -/
simproc_decl litWord ((OfNat.ofNat _ : BitVec _)) := fun e => do
  let some n := (e.getArg! 1).rawNatLit? | return .continue
  let some w := (← whnfR (← inferType e)).appArg!.nat? | return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

/-- An entry of a table of `Source.lean` at a constant place. -/
def entry (w : Nat) (e : Expr) : MetaM Simp.Step := do
  let some i := lit? e.appArg! | return .continue
  let t := e.appFn!.appArg!
  let closed := t.isConst || (match t.getAppFnArgs with
    | (``at2, #[T, j]) => T.isConst && (lit? j).isSome
    | _ => false)
  unless closed && i < 2^32 do return .continue
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx)
    (← mkAppM ``BitVec.toNat #[e]))
  let some v := v.rawNatLit? | return .continue
  let r := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit v)
  return .done { expr := r, proof? := ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq e r) }

simproc_decl entry32 (at1 _ _) := fun e => entry 32 e
simproc_decl entry64 (at64 _ _) := fun e => entry 64 e

/-! ### The tactic -/

structure Rules where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  /-- Theorems about a part of a program, whose conclusion is that part with free variables. -/
  pieces : Array Name := #[]

/-- The rules and the hypotheses about conditions. -/
def Rules.here (R : Rules) : MetaM Simp.Context := do
  let mut thms := R.ctx.simpTheorems
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let (``Span.Is, #[_, S]) := ty.getAppFnArgs then
      if let [(a, b)] ← setOf S then
        if a == b then
          thms ← thms.addTheorem (.fvar d.fvarId) (← mkAppM ``Span.Is.point #[d.toExpr])
    if let some (t, a, b) := ty.eq? then
      if a.isAppOfArity ``lo 1 && a.appArg!.isFVar then
        thms ← thms.addTheorem (.fvar d.fvarId) d.toExpr
      if t.isConstOf ``Bool && (b.isConstOf ``Bool.true || b.isConstOf ``Bool.false) then
        thms ← thms.addTheorem (.fvar d.fvarId) d.toExpr
  return R.ctx.setSimpTheorems thms

def Rules.simp (R : Rules) (e : Expr) : MetaM Simp.Result := do
  return (← Lean.Meta.simp e (← R.here) R.procs).1

/-- The first test in `c` that is about one word, or has no parts. -/
partial def firstTest (c : Expr) : MetaM Expr := do
  if (← view c).isSome then return c
  match c.getAppFnArgs with
  | (``Bool.and, #[a, _]) | (``Bool.or, #[a, _]) | (``Bool.not, #[a]) => firstTest a
  | (``BEq.beq, #[t, _, a, _]) | (``bne, #[t, _, a, _]) =>
    if t.isConstOf ``Bool then firstTest a else return c
  | _ => return c

/-- The first test of a `cond` or a `bit` in `e` that does not depend on a bound name. -/
def openCond (e : Expr) : MetaM (Option Expr) := do
  let known (c : Expr) := c.isConstOf ``Bool.true || c.isConstOf ``Bool.false
  let test (f : Name) (n i : Nat) := (e.find? fun t =>
      t.isAppOfArity f n && !(t.getArg! i).hasLooseBVars && !known (t.getArg! i)).map
    fun t => t.getArg! i
  (test ``cond 4 1 <|> test ``MathCore.bit 1 0).mapM firstTest

/-- Hypotheses `x ≠ c` are in the set and not needed as a rule. -/
def quiet (c : Expr) (v : Bool) : Bool :=
  !v && c.isAppOfArity ``BEq.beq 4 && (lit? c.appArg!).isSome

/-- Introduce the new set and the condition, without the old set. -/
def enter (g : MVarId) (old : Expr) (c : Expr) (v : Bool) : MetaM MVarId := do
  let (_, g) ← g.intro `range
  let g ← if old.isFVar then g.tryClear old.fvarId! else pure g
  let (h, g) ← g.intro `h
  if quiet c v then g.clear h else return g

/-- A comparison of two words, and its value. -/
def comparison? (ty : Expr) : Option (Expr × Bool) := do
  let (t, c, v) ← ty.eq?
  guard (t.isConstOf ``Bool)
  let v ← if v.isConstOf ``Bool.true then some true else if v.isConstOf
    ``Bool.false then some false else none
  guard (c.isAppOfArity ``BitVec.ult 3 || c.isAppOfArity ``BitVec.slt 3)
  guard ((lit? (c.getArg! 1)).isNone && (lit? (c.getArg! 2)).isNone)
  return (c, v)

/-- Smaller sets of values from the comparisons of two words, at most `n` of them. -/
partial def relate (g : MVarId) (n : Nat := 8) : MetaM MVarId := g.withContext do
  if n = 0 then return g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (c, v) := comparison? (← instantiateMVars d.type) | continue
    for (c', h) in ← compared d.toExpr c v do
      let some (some x, C) ← view c' | continue
      let (hx, S, s) ← known x
      let T := if v then Span.inter s C.set else Span.minus s C.set
      if T == s then continue
      let p ← mkAppM (if v then ``Span.Is.yes else ``Span.Is.no)
        #[hx, ← holds x C c', ← sets (if v then ``Span.inter else ``Span.minus) S C T, h]
      let g ← g.assert `range (isOf x T) p
      let (_, g) ← g.intro1P
      let g ← if hx.isFVar then g.tryClear hx.fvarId! else pure g
      return ← relate g (n-1)
  return g

/-- Both cases of the condition `c`. -/
def both (g : MVarId) (c : Expr) : MetaM (Option MVarId × Option MVarId) := g.withContext do
  let t ← g.getType
  if let some (some x, C) ← view c then
    let (h, S, s) ← known x
    let T := Span.inter s C.set
    let U := Span.minus s C.set
    let p := mkAppN (mkConst ``by_set) #[c, t, x, S, toExpr T, toExpr U, toExpr C, h, ← holds x C c,
      ← sets ``Span.inter S C T, ← sets ``Span.minus S C U]
    let [a, b] ← g.apply p | throwError "word_cases: two cases expected"
    return (some (← enter a h c true), some (← enter b h c false))
  let [a, b] ← g.apply (mkAppN (mkConst ``by_bool)
    #[c, t]) | throwError "word_cases: two cases expected"
  return (some (← a.intro `h).2, some (← b.intro `h).2)

/-- A word that has two to four values on this path. -/
def points? : MetaM (Option (Expr × Expr × Span)) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``Span.Is, #[x, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    let s ← setOf S
    if 1 < s.length && s.length ≤ 4 && s.all (fun (a, b) => a == b) then
      return some (d.toExpr, x, s)
  return none

/-- With `|x|` or `-x` also `x` is a NaN. -/
partial def bare (g : MVarId) (h : Expr) : MetaM MVarId := g.withContext do
  let (``Span.Is, #[x, _]) := (← instantiateMVars (← inferType h)).getAppFnArgs | return g
  let thm := match x.getAppFnArgs with
    | (``HAnd.hAnd, #[_, _, _, _, _, m]) =>
      if lit? m == some 0x7fffffff then some ``nans_abs else none
    | (``MathCore.fneg, #[_]) => some ``nans_neg
    | _ => none
  let some thm := thm | return g
  let p ← mkAppM thm #[h]
  let (f, g) ← (← g.assert `value (← inferType p) p).intro1
  bare g (.fvar f)

/-- `a` in `a ± c` for a constant `c`, with the operation and the theorem for the way back. -/
def shifted? (x : Expr) : Option (Expr × Name × Name) := match x.getAppFnArgs with
  | (``HSub.hSub, #[_, _, _, _, a, c]) =>
    if (lit? c).isSome && (lit? a).isNone then some (a, ``HAdd.hAdd, ``span_of_sub) else none
  | (``HAdd.hAdd, #[_, _, _, _, a, c]) =>
    if (lit? c).isSome && (lit? a).isNone then some (a, ``HSub.hSub, ``span_of_add) else none
  | _ => none

/-- The hypotheses `Span.Is e S`, also the parts of a conjunction, with `e` as the rules write it.
-/
partial def facts (R : Rules) (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let (``And, #[a, b]) := ty.getAppFnArgs then
      let g ← g.assert `fact b (← mkAppM ``And.right #[d.toExpr])
      let (_, g) ← g.intro1P
      let g ← g.assert `fact a (← g.withContext <| mkAppM ``And.left #[d.toExpr])
      let (_, g) ← g.intro1P
      return ← facts R (← g.clear d.fvarId)
    if let (``Span.Is, #[x, S]) := ty.getAppFnArgs then
      if x.isFVar then continue
      if let (``cond, #[_, _, a, b]) := x.getAppFnArgs then
        let s ← setOf S
        for (part, thm) in [(a, ``span_cond_no), (b, ``span_cond_yes)] do
          let (h, T, t) ← known part
          unless (Span.inter t s).isEmpty do continue
          let no : Span := []
          let e ← mkExpectedTypeHint (← mkEqRefl (toExpr no))
            (← mkEq (mkApp2 (mkConst ``Span.inter) T S) (toExpr no))
          let p ← mkAppM thm #[d.toExpr, h, e]
          let g ← g.assert `fact (← inferType p) p
          let (_, g) ← g.intro1P
          return ← facts R (← g.tryClear d.fvarId)
      if let some (a, back, thm) := shifted? x then
        if let some (h, T, t) ← sumSet? (← mkAppM back #[x, x.appArg!]) then
          let h ← mkAppM thm #[h]
          let (old, S, s) := (← assumed? a).getD
            (mkApp (mkConst ``Span.Is.start) a, mkConst ``Span.full, Span.full)
          unless (Span.minus s t).isEmpty do
            let u := Span.inter s t
            let e ← mkExpectedTypeHint (← mkEqRefl (toExpr u))
              (← mkEq (mkApp2 (mkConst ``Span.inter) S T) (toExpr u))
            let g ← g.assert `fact (isOf a u) (← mkAppM ``Span.Is.meet #[old, h, e])
            let (_, g) ← g.intro1P
            let g ← if old.isFVar then g.tryClear old.fvarId! else pure g
            return ← facts R g
      let r ← R.simp x
      if r.expr == x then continue
      -- a fact `x = a` is itself a rule for `x`
      if let [(a, b)] ← setOf S then if a == b && (lit? r.expr).isSome then continue
      let same ← mkCongrFun (← mkCongrArg (mkConst ``Span.Is) (← r.getProof)) S
      let old ← mkEqMP same d.toExpr
      -- together with what is known of the new form
      let (h, T, t) ← known r.expr
      let s ← setOf S
      let (h, U) ← if (Span.minus s t).isEmpty then pure (old, S) else do
        let u := Span.inter s t
        let e ← mkExpectedTypeHint (← mkEqRefl (toExpr u))
          (← mkEq (mkApp2 (mkConst ``Span.inter) S T) (toExpr u))
        pure (← mkAppM ``Span.Is.meet #[old, h, e], toExpr u)
      let g ← g.assert `fact (mkApp2 (mkConst ``Span.Is) r.expr U) h
      let (h, g) ← g.intro1P
      let g ← g.tryClear d.fvarId
      let g ← if (← setOf S) == Span.nans then bare g (.fvar h) else pure g
      return ← facts R g
  return g

/-- Close the goal of a path on which a word has no value. -/
def dead (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let (``Span.Is, #[x, S]) := (← instantiateMVars d.type).getAppFnArgs | continue
    let s ← setOf S
    for r in [← if (lit? x).isSome then some <$> known x else assumed? x, ← sumSet? x] do
      let some (h, T, t) := r | continue
      let u := Span.inter s t
      unless u.isEmpty do continue
      let e ← mkExpectedTypeHint (← mkEqRefl (toExpr u))
        (← mkEq (mkApp2 (mkConst ``Span.inter) S T) (toExpr u))
      let no ← mkAppM ``Span.Is.absurd #[← mkAppM ``Span.Is.meet #[d.toExpr, h, e]]
      g.assign (← mkAppOptM ``False.elim #[some (← g.getType), some no])
      return true
  return false

/-- `facts` after a new condition, if a hypothesis is about a `cond` or about `a - c`. -/
def again (R : Rules) (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let (``Span.Is, #[x, _]) := (← instantiateMVars d.type).getAppFnArgs then
      if (x.find? (·.isAppOfArity ``cond 4)).isSome || (shifted? x).isSome then return ← facts R g
  return g

/-- If the trace class `machine.cases` is on, print it at once, also if the run is killed later. -/
def progress (m : MessageData) : MetaM Unit := do
  if ← isTracingEnabledFor `machine.cases then
    (← IO.FS.Handle.mk "/dev/stderr" .append).putStrLn (← (← addMessageContext m).toString)

/-- The end of a path. A condition that is still open is split, at most `n` deep. -/
partial def leaf (R : Rules) (n : Nat) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t0 ← IO.monoMsNow
  let r ← tryCatchRuntimeEx (some <$> R.simp (← instantiateMVars (← g.getType))) fun e => do
    progress m!"no result after {(← IO.monoMsNow) - t0} ms: {e.toMessageData}\n{g}"
    logInfo m!"word_cases leaves a goal: {e.toMessageData}\n{g}"
    return none
  let some r := r | return [g]
  let left := if r.expr.isConstOf ``True then m!"closed" else m!"{r.expr}"
  progress m!"end of a path: {(← IO.monoMsNow) - t0} ms, {left}"
  if r.expr.isConstOf ``True then
    g.assign (← mkOfEqTrue (← r.getProof))
    return []
  if ← dead g then return []
  let g ← applySimpResultToTarget g (← g.getType) r
  if r.expr.isConstOf ``False then return [g]
  if let some (h, x, s) ← g.withContext points? then
    let mut out := []
    let mut g := g
    let mut h := h
    for i in [0 : s.length - 1] do
      let (a, _) := s[i]!
      let l := toExpr (s.drop (i+1))
      let p ← g.withContext <| mkAppOptM ``by_point #[← g.getType, x, mkNatLit a, l, h]
      let [yes, no] ← g.apply p | throwError "word_cases: two cases expected"
      let (_, yes) ← (← yes.tryClear h.fvarId!).intro `range
      out := out ++ (← leaf R n yes)
      let (f, no) ← (← no.tryClear h.fvarId!).intro `range
      g := no
      h := .fvar f
    return out ++ (← leaf R n g)
  if n > 0 then if let some c ← openCond r.expr then
    let (a, b) ← both g c
    let mut out := []
    for g in [a, b] do
      let some g := g | continue
      let g ← again R (← relate g)
      unless ← dead g do out := out ++ (← leaf R (n-1) g)
    return out
  return [g]

/-- A number of a statement. -/
partial def int? (e : Expr) : Option Int := match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, a]) => (int? a).map (- ·)
  | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit?.map Int.ofNat
  | _ => none

/-- Apply the first theorem of `R.pieces` whose conclusion is the goal `Branch c G H`. The result
has its premises, without those about an interval of a signed number that `signed` finds. -/
def piece? (R : Rules) (g : MVarId) (c G H : Expr) : MetaM (Option (List MVarId)) := do
  for thm in R.pieces do
    let s ← saveState
    let (ps, _, t) ← forallMetaTelescope (← inferType (mkConst thm))
    let (``Branch, #[c', G', H']) := (← whnfR t).getAppFnArgs
      | throwError "word_cases: {thm} is about no branch"
    if ← withReducibleAndInstances (isDefEq c' c) then
      if ← withReducibleAndInstances (isDefEq G' G <&&> isDefEq H' H) then
        g.assign (mkAppN (mkConst thm) ps)
        let mut left := []
        for p in ps do
          if ← p.mvarId!.isAssigned then continue
          unless ← interval p do left := left ++ [p.mvarId!]
        progress m!"piece: {thm}"
        return some left
      progress m!"piece: only the test of {thm}"
    s.restore
  return none
where
  interval (p : Expr) : MetaM Bool := do
    let ty ← instantiateMVars (← inferType p)
    let (``Word32.Signed, #[x, y, a]) := ty.getAppFnArgs | return false
    let (some x, some y) := (int? x, int? y) | return false
    let a' ← R.simp a
    let (h, u, v) ← find (signed a'.expr)
    progress m!"interval: {a'.expr} in [{u}, {v}]"
    unless x ≤ u && v ≤ y do return false
    let h ← mkAppOptM ``Word32.Signed.wider
      #[none, some (toExpr x), some (toExpr u), some (toExpr v), some (toExpr y), some h]
    let .forallE _ s (.forallE _ b _ _) _ ← inferType h | return false
    let same ← mkCongrArg (mkApp2 (mkConst ``Word32.Signed) (toExpr x) (toExpr y)) (← a'.getProof)
    let h ← mkEqMPR same (mkApp2 h (← mkDecideProof s) (← mkDecideProof b))
    p.mvarId!.assign (← mkExpectedTypeHint h ty)
    return true

partial def run (R : Rules) (depth : Nat) (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  match t with
  | .letE _ _ v b _ => run R depth (← g.replaceTargetDefEq (b.instantiate1 v))
  | .forallE .. =>
    -- a register whose upper half is not known, perhaps after some `let`
    let (_, g) ← (← g.replaceTargetDefEq t).intro `u
    g.withContext do
    let t ← instantiateMVars (← g.getType)
    if !t.isForall then return ← run R depth g
    if let (``Tag.Same, #[_, u, v]) := t.bindingDomain!.getAppFnArgs then
      if let some e := Goal.upArg? v then
        let G := t.bindingBody!
        let r ← R.simp e
        -- first a test in `e` that is still open
        if depth > 0 then if let some c ← openCond r.expr then
          let (_, g) ← g.revert #[(← getLCtx).lastDecl.get!.fvarId]
          let (a, b) ← both g c
          let mut out := []
          if let some a := a then out := out ++ (← run R (depth-1) (← again R a))
          if let some b := b then out := out ++ (← run R (depth-1) (← again R b))
          return out
        let step ← mkAppOptM ``of_same_simp #[G, u, e, r.expr, ← r.getProof]
        let sides := (← inferType step).bindingDomain!
        let no ← mkFreshExprSyntheticOpaqueMVar sides (← g.getTag)
        let step := mkApp step no
        let nan ← mkFreshExprSyntheticOpaqueMVar (← inferType step).bindingDomain! (← g.getTag)
        g.assign (mkApp step nan)
        let (_, no) ← no.mvarId!.introN 2 [`number, `low]
        let test := mkApp (mkConst ``isNaN32) r.expr
        let number (h : Simp.Result) : MetaM (List MVarId) := do
          nan.mvarId!.assign (← mkAppOptM ``number_nan #[G, u, r.expr, ← h.getProof])
          run R depth no
        let other : MetaM (List MVarId) := do
          let (hs, nan) ← nan.mvarId!.introN 2 [`word, `value]
          let nan ← bare nan (.fvar hs[1]!)
          run R depth nan
        let isNan ← withoutParts (R.simp test)
        if isNan.expr.isConstOf ``Bool.false then return ← number isNan
        -- a proof in parts is long and not needed if the path with a NaN can be proved
        let start ← saveState
        if (← other).isEmpty then return ← run R depth no
        start.restore
        let isNan ← R.simp test
        if isNan.expr.isConstOf ``Bool.false then return ← number isNan
        return (← run R depth no) ++ (← other)
    let (_, g) ← g.intro `low
    run R depth g
  | _ =>
  match t.getAppFnArgs with
  | (``And, #[a, b]) =>
    let x ← mkFreshExprSyntheticOpaqueMVar a (← g.getTag)
    let y ← mkFreshExprSyntheticOpaqueMVar b (← g.getTag)
    g.assign (mkApp4 (mkConst ``And.intro) a b x y)
    return (← run R depth x.mvarId!) ++ (← run R depth y.mvarId!)
  | (``Branch, #[c, G, H]) =>
    if let some gs ← piece? R g c G H then return (← gs.mapM (run R depth)).flatten
    let t0 ← IO.monoMsNow
    let r ← R.simp c
    let c' := r.expr
    progress m!"test: {(← IO.monoMsNow) - t0} ms, {c'}"
    let side (v : Bool) (h : Expr) : MetaM (List MVarId) := do
      let x ← mkFreshExprSyntheticOpaqueMVar (if v then G else H) (← g.getTag)
      g.assign (mkAppN (mkConst (if v then ``Branch.known_yes else ``Branch.known_no))
        #[c, G, H, h, x])
      run R depth x.mvarId!
    if c'.isConstOf ``Bool.true then return ← side true (← r.getProof)
    if c'.isConstOf ``Bool.false then return ← side false (← r.getProof)
    if let some (v, h) ← ask c' then return ← side v (← mkEqTrans (← r.getProof) h)
    let y ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``Branch) c' G H) (← g.getTag)
    g.assign (mkAppN (mkConst ``Branch.change) #[c, c', G, H, ← r.getProof, y])
    split R depth y.mvarId! c' G H
  | _ => leaf R depth g
where
  split (R : Rules) (depth : Nat) (g : MVarId) (c G H : Expr) : MetaM
    (List MVarId) := g.withContext do
    let next (g : MVarId) : MetaM (List MVarId) := do
      let g ← again R (← relate g)
      if ← dead g then return []
      run R depth g
    if let some (some x, C) ← view c then
      let (h, S, s) ← known x
      let T := Span.inter s C.set
      let U := Span.minus s C.set
      let p := mkAppN (mkConst ``Branch.set) #[c, G, H, x, S, toExpr T, toExpr U, toExpr C, h,
        ← holds x C c, ← sets ``Span.inter S C T, ← sets ``Span.minus S C U]
      let [a, b] ← g.apply p | throwError "word_cases: two cases expected"
      return (← next (← enter a h c true)) ++ (← next (← enter b h c false))
    let part (thm : Name) (ps : Array Expr) (t : Expr) : MetaM (List MVarId) := do
      let y ← mkFreshExprSyntheticOpaqueMVar t (← g.getTag)
      g.assign (mkAppN (mkConst thm) (ps ++ #[y]))
      run R depth y.mvarId!
    let br (c G H : Expr) := mkApp3 (mkConst ``Branch) c G H
    match c.getAppFnArgs with
    | (``Bool.and, #[a, b]) => part ``Branch.and #[a, b, G, H] (br a (br b G H) H)
    | (``Bool.or, #[a, b]) => part ``Branch.or #[a, b, G, H] (br a G (br b G H))
    | (``Bool.not, #[a]) => part ``Branch.not #[a, G, H] (br a H G)
    | _ =>
      let [a, b] ← g.apply (mkAppN (mkConst ``Branch.mk) #[c, G, H]) |
        throwError "word_cases: two cases expected"
      return (← next (← a.intro `h).2) ++ (← next (← b.intro `h).2)

/-- `∀ x, f x = body`, by unfolding `f` once. Lean's own equation for a long definition with loops
can take minutes. -/
def equation (f : Name) : MetaM Expr := do
  let info ← getConstInfoDefn f
  lambdaTelescope info.value fun xs body => do
    let l := mkAppN (mkConst f (info.levelParams.map .param)) xs
    mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl body) (← mkEq l body))

syntax depthOpt := atomic(" (" &"depth") " := " num ")"
syntax piecesOpt := atomic(" (" &"pieces") " := " "[" ident,* "]" ")"

/-- See the head of the file. `word_cases (depth := n) [f]` splits up to `n` tests at the end of a
path that the program does not have. `(pieces := [t, ..])` are theorems about a part of the program.
Where the program has such a part, the premises of the theorem are proved in place of its paths. -/
elab "word_cases" d:(depthOpt)? p:(piecesOpt)? " [" ls:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => withMainContext do
  let mut rules := #[]
  let mut defs := #[]
  for l in ls.getElems do
    if let `(Lean.Parser.Tactic.simpLemma| $i:ident) := l then
      let name ← realizeGlobalConstNoOverload i
      -- a simproc is a definition too, and it is a rule
      if let some (.defnInfo _) := (← getEnv).find? name then if !(← Simp.isSimproc name) then
        defs := defs.push (← realizeGlobalConstNoOverloadWithInfo i)
        continue
    rules := rules.push l
  let stx ← `(tactic| simp (maxSteps := 10000000) -implicitDefEqProofs only [machine_simp,
    machine_float, orderW32, orderX32,
    orderAnd32, orderOr32, orderXor32,
    litWord, askUlt, askUle, askSlt, askSle, askEq, askFlt, askFle, askFeq, askNan, askNot, askAnd,
    askOr,
    Alike.rfl', askAlike, cutX, cutA, clzUp, closedRead, closedHas, readPlace, hasPlace,
    lowMask, lowTop, amount, fieldShift, exponentUlt, noOver, sarShift, Word32.bit_yes,
    Word32.bit_no,
    ↓condFirst, ↓searchCases, ↓scanCases, ↓loopStep, entry32, entry64, askSpan, $rules,*])
  let r ← mkSimpContext stx (eraseLocal := false)
  let mut thms := r.ctx.simpTheorems
  for f in defs do thms ← thms.addTheorem (.other f) (← equation f)
  let depth := match d with
    | some d => match d with
      | `(depthOpt| (depth := $n)) => n.getNat
      | _ => 6
    | none => 6
  let pieces ← match p with
    | some p => match p with
      | `(piecesOpt| (pieces := [$ts,*])) =>
        ts.getElems.mapM fun t => realizeGlobalConstNoOverloadWithInfo t
      | _ => pure #[]
    | none => pure #[]
  let R : Rules := { ctx := r.ctx.setSimpTheorems thms, procs := r.simprocs, pieces }
  replaceMainGoal (← run R depth (← relate (← facts R (← getMainGoal))))

/-- For each goal that is left: the hypotheses about conditions, and where the two sides of the
equation differ. It changes nothing. -/
elab "word_diff" : tactic => do
  for g in ← getGoals do g.withContext do
    let e ← instantiateMVars (← g.getType)
    let mut m := m!"at {(← g.getTag).eraseMacroScopes}"
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOf ``Span.Is || ty.isAppOf ``Eq then m := m ++ m!"\n  {← cut 8 ty}"
    let sides := match e.getAppFnArgs with
      | (``Alike, #[a, b]) => some (a, b)
      | (``Eq, #[_, a, b]) => some (a, b)
      | _ => none
    if let some (a, b) := sides then
      let ((), l) ← (parts 6 a b).run #[]
      for (x, y) in l do m := m ++ m!"\n⊢ {← cut 12 x}\n= {← cut 12 y}"
    else m := m ++ m!"\n⊢ {← cut 20 e}"
    logInfo m

end Cases

end AsIf.Machine
