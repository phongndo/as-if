import AsIf.Optimizations.ChainOps
import AsIf.Semantics.Filter

/-!
Translation validation for chains with a constant comparison operand.
There are at most three distinct boundaries: the end of unordered
results, the end of strict inequality, and the end of equality. The
unordered prefix matters: a negative number can divide down to −0
before a square root, or a signed offset can move the domain boundary.
-/

namespace AsIf.Chain
open Ordered

def compare : Option Nat → Option Nat → Relation
  | some x, some y => if x < y then .lt else if y < x then .gt else .eq
  | _, _ => .uno

theorem compare_key (x y : Option Nat) :
    compare x y = if key x = 0 ∨ key y = 0 then .uno
      else if key x < key y then .lt else if key y < key x then .gt else .eq := by
  cases x <;> cases y <;> simp [compare, key]

structure Witness where
  invalid : List Nat
  strict : List Nat
  inclusive : List Nat

def valid (f : Format) (ops : List Step) (y : Nat) (w : Witness) : Bool :=
  y == 0 || (path f 0 ops w.invalid && path f (y-1) ops w.strict && path f y ops w.inclusive)

theorem witness_exists (f : Format) (ops : List Step) (y : Nat) :
    ∃ w, valid f ops y w = true :=
  ⟨⟨propose f 0 ops, propose f (y-1) ops, propose f y ops⟩, by simp [valid, propose_ok]⟩

def above (k : Nat) : Filter := if k = 0 then .ord else .gt (k-1)

theorem above_iff (x : Option Nat) (k : Nat) :
    Filter.eval x (above k) = true ↔ k < key x := by
  cases x <;> unfold above <;> split <;> simp [Filter.eval, key] <;> omega

def reference (p : BitVec 4) (y : Nat) (w : Witness) : Filter :=
  let bit r := Filter.lit (Relation.test p r)
  if y = 0 then bit .uno else
    .branch (above (w.invalid.headD 0))
      (.branch (above (w.strict.headD (y-1)))
        (.branch (above (w.inclusive.headD y)) (bit .gt) (bit .eq))
        (bit .lt)) (bit .uno)

theorem reference_correct {f : Format} {ops : List (Op f)} {x y : Nat} {w : Witness}
    (h : valid f (ops.map Op.lower) (word f y) w = true) (p : BitVec 4)
    (nans : Nat → NaN f) (hx : x < 2*f.sign) :
    Filter.eval (f.rank x) (reference p (word f y) w) =
      Relation.test p (compare (f.rank (execute nans ops x)) (f.rank y)) := by
  rw [compare_key]
  have pack (b : Nat) : key (f.rank b) = word f b := rfl
  simp only [pack, run_correct nans ops hx]
  unfold reference
  by_cases z : word f y = 0
  · simp [z, Filter.eval]
  rw [ite_eq_right z]
  simp only [valid, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true] at h
  have ⟨⟨bad, lt⟩, le⟩ := h.resolve_left z
  have invalid := path_sound bad (word_bound f x)
  have lower := path_sound lt (word_bound f x)
  have upper := path_sound le (word_bound f x)
  let result := run f (ops.map Op.lower) (word f x)
  have bad' : (result = 0 ∨ word f y = 0) ↔ ¬w.invalid.headD 0 < word f x := by
    unfold result; omega
  have lt' : result < word f y ↔ ¬w.strict.headD (word f y - 1) < word f x := by
    unfold result; omega
  have gt' : word f y < result ↔ w.inclusive.headD (word f y) < word f x := by
    unfold result; omega
  unfold result at bad' lt' gt'
  simp only [Filter.eval, above_iff, pack, bad', lt', gt', ite_not]
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

def check (f : Format) (ops : List (Op f)) (y : Nat) (p : BitVec 4)
    (w : Witness) (code : Filter) : Bool :=
  valid f (ops.map Op.lower) (word f y) w &&
    Filter.agrees (code.bounded (2*f.inf)) ((reference p (word f y) w).bounded (2*f.inf))

/-- All input words, all choices of NaN payloads at every step, both zero
signs, all 16 predicate masks. `code` denotes a reflected comparison;
handling LLVM poison, parsing IR and generating machine code are separate. -/
theorem sound {f : Format} {ops : List (Op f)} {y : Nat} {p : BitVec 4}
    {w : Witness} {code : Filter} (h : check f ops y p w code = true)
    (nans : Nat → NaN f) {x : Nat} (hx : x < 2*f.sign) :
    Filter.eval (f.rank x) code =
      Relation.test p (compare (f.rank (execute nans ops x)) (f.rank y)) := by
  rw [check, Bool.and_eq_true, Filter.agrees_iff] at h
  have eq := h.2 (f.rank x)
  rw [Filter.bounded_eval _ (f.rank_bound x), Filter.bounded_eval _ (f.rank_bound x)] at eq
  exact eq.trans (reference_correct h.1 p nans hx)

/-- Target syntax keeps the actual comparison constants as words. This
leaves conversion of their sign and magnitude into ranks inside Lean. -/
inductive Code where
  | lit (v : Bool)
  | fcmp (p : BitVec 4) (b : Nat)
  | both (a b : Code)
  | either (a b : Code)
  | invert (a : Code)

def Code.eval (f : Format) (x : Nat) : Code → Bool
  | .lit v => v
  | .fcmp p b => Relation.test p (compare (f.rank x) (f.rank b))
  | .both a b => eval f x a && eval f x b
  | .either a b => eval f x a || eval f x b
  | .invert a => !eval f x a

def Code.filter (f : Format) : Code → Filter
  | .lit v => .lit v
  | .fcmp p b => reference p (word f b) ⟨[], [], []⟩
  | .both a b => .both (filter f a) (filter f b)
  | .either a b => .either (filter f a) (filter f b)
  | .invert a => .invert (filter f a)

theorem Code.filter_correct {f : Format} (nans : Nat → NaN f)
    {x : Nat} (hx : x < 2*f.sign) (c : Code) :
    Filter.eval (f.rank x) (c.filter f) = c.eval f x := by
  induction c with
  | lit _ => rfl
  | fcmp p b =>
    have ok : valid f [] (word f b) ⟨[], [], []⟩ = true := by simp [valid, path]
    exact reference_correct (ops := []) ok p nans hx
  | both a b ih jh | either a b ih jh =>
    cases h : a.eval f x <;>
      simp [filter, eval, Filter.both, Filter.either, Filter.eval, ih, jh, h]
  | invert a ih =>
    cases h : a.eval f x <;> simp [filter, eval, Filter.invert, Filter.eval, ih, h]

def verify (f : Format) (ops : List (Op f)) (y : Nat) (p : BitVec 4)
    (w : Witness) (code : Code) : Bool :=
  check f ops y p w (code.filter f)

theorem verified {f : Format} {ops : List (Op f)} {y : Nat} {p : BitVec 4}
    {w : Witness} {code : Code} (h : verify f ops y p w code = true)
    (nans : Nat → NaN f) {x : Nat} (hx : x < 2*f.sign) :
    code.eval f x =
      Relation.test p (compare (f.rank (execute nans ops x)) (f.rank y)) := by
  rw [← Code.filter_correct nans hx]
  exact sound h nans hx

end AsIf.Chain
