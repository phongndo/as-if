import AsIf.Optimizations.SignedMixed

/-!
Prove that an exceptional term cannot hide in a successful magnitude
check. The NaN argument to IEEE754.fadd is part of the semantics. A
placeholder zero is sufficient for a tree of nonnegative finite inputs,
but can silently erase NaNs on arbitrary input words.
-/

namespace AsIf.Optimizations.SignedFinite
open Format IEEE754 SignedDistance
open X86.ISA.FloatOps (f32ToF64Nat)

variable {f : Format} {a b n : Nat} {xs : List Nat}

private theorem finite_add (hn : f.inf ≤ n % f.sign)
    (finite : fadd f .rn n a b % f.sign < f.inf) :
    a % f.sign < f.inf ∧ b % f.sign < f.inf ∧
      fadd f .rn n a b = fadd f .rn 0 a b := by
  have bad (s : Bool) : ¬ f.pack s f.inf % f.sign < f.inf := by
    rw [(Format.packed _ f.room).1]
    omega
  have h : ¬ n % f.sign < f.inf := Nat.not_lt.mpr hn
  have real {x z s} (he : Fused.read f x = .finite z s) : x % f.sign < f.inf := by
    simp only [Fused.read] at he
    split at he
    · contradiction
    split at he <;> first | contradiction | omega
  unfold fadd at *
  cases ha : Fused.read f a <;> cases hb : Fused.read f b <;>
    simp only [ha, hb, addExact, Fused.Exact.scale, writeMode, h, bad] at finite
  · rename_i s t
    cases s <;> cases t <;> simp [h, bad] at finite
  · exact ⟨real ha, real hb, rfl⟩

/-- The payload and sign may depend on the incoming operands. Even
mapping exceptional results to infinity suffices for this check. -/
structure NaNRule (f : Format) where
  word : Nat → Nat → Nat
  exceptional : ∀ a b, f.inf ≤ word a b % f.sign

private def norm (rule : NaNRule f) : Striped.Reduction Nat where
  zero := 0
  add a b := fadd f .rn (rule.word a b) a b
  valid x := x < f.sign
  result l a := a % f.sign < f.inf →
    (∀ i ∈ l, i < f.inf) ∧ OrderDistance.Sum f l a
  empty _ := ⟨by simp, .empty⟩
  leaf hx h := by
    rw [Nat.mod_eq_of_lt hx] at h
    exact ⟨by simpa, .leaf (Nat.le_of_lt h)⟩
  join left right finite := by
    obtain ⟨ha, hb, eq⟩ := finite_add (rule.exceptional _ _) finite
    obtain ⟨hl, L⟩ := left ha
    obtain ⟨hr, R⟩ := right hb
    rw [eq]
    exact ⟨fun i hi => (List.mem_append.mp hi).elim (hl i) (hr i), .join L R⟩
def reduce (rule : NaNRule f) (k : Nat) (xs : List Nat) :=
  Striped.tree (norm rule) k (xs.map (magnitude f))

theorem certified (rule : NaNRule f) (k : Nat) (words : ∀ x ∈ xs, x < 2 * f.sign)
    (pass : reduce rule k xs < f.inf) :
    (∀ x ∈ xs, valid f x) ∧
    ∃ zs, (xs.map (magnitude f)).Perm zs ∧ OrderDistance.Sum f zs (reduce rule k xs) := by
  have sign : 0 < f.sign := Nat.lt_trans f.pos f.room
  have good : ∀ x ∈ xs.map (magnitude f), x < f.sign := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ sign
  obtain ⟨zs, perm, guard⟩ := Striped.tree_correct (f := norm rule) k good
  obtain ⟨all, sum⟩ := guard (Nat.lt_of_le_of_lt (Nat.mod_le _ _) pass)
  exact ⟨fun x hx => ⟨words x hx, all _ (perm.mem_iff.mp (List.mem_map_of_mem hx))⟩,
    zs, perm, sum⟩

open X86.ISA.FloatOps (nan2 quietNaN isNaN qbit32 qnan32 qbit64 qnan64)

private theorem propagated {s : Nat} (sign : f.sign = 2^s) (q : Nat)
    (indef : f.inf ≤ n % f.sign) :
    f.inf ≤ nan2 f q n a b % f.sign := by
  have keep {x : Nat} (h : isNaN f x) : f.inf ≤ quietNaN q x % f.sign := by
    simp only [isNaN, decide_eq_true_eq] at h
    rw [quietNaN, sign, Nat.or_mod_two_pow, ← sign]
    exact Nat.le_trans (Nat.le_of_lt h) Nat.left_le_or
  unfold nan2
  split
  · exact keep ‹_›
  split
  · exact keep ‹_›
  exact indef

def x86_32 : NaNRule binary32 :=
  ⟨nan2 binary32 qbit32 qnan32, fun _ _ => propagated (s := 31) rfl _ (by decide)⟩

def x86_64 : NaNRule binary64 :=
  ⟨nan2 binary64 qbit64 qnan64, fun _ _ => propagated (s := 63) rfl _ (by decide)⟩

private abbrev D := binary64
private abbrev S := binary32

open SignedGuard (edge Certificate)

structure Instructions where
  contractLow : Bool
  contractHigh : Bool
  keepTree : Bool

/-- C can return the upper endpoint. A compiler can instead keep a
single conversion after the original and speculative paths merge. -/
def observe (op : Instructions) (a c u original : Nat) :=
  let lo := edge op.contractLow true c u a
  let hi := edge op.contractHigh false c u a
  if lo = hi ∧ lo % S.sign ≠ 0 then
    if op.keepTree then f64ToF32Mode .rn a else hi
  else original

theorem observe_correct (op : Instructions) {c u : Nat} (h : Certificate a b c u) :
    observe op a c u (f64ToF32Mode .rn b) = f64ToF32Mode .rn b := by
  unfold observe
  dsimp only
  split
  · rename_i pass
    obtain ⟨endpoint, tree⟩ := h.agree pass.1 pass.2
    split
    · exact tree
    · exact endpoint
  · rfl

/-- An unsuccessful finite check returns the original call. In
particular its behavior for NaNs can be arbitrary. The speculative
signed tree needs a specification only on the finite arm. -/
def mixed (op : Instructions) (rule : NaNRule S) (ks km : Nat) (xs : List Nat) (original : Nat) :=
  let u := reduce rule km xs
  if 32 ≤ xs.length ∧ xs.length ≤ 2^26 ∧ S.n ≤ u ∧ u < S.inf then
    let a := Striped.tree SignedStripes.signed ks (xs.map f32ToF64Nat)
    observe op a (SignedMixed.coefficient (xs.length-1)) (f32ToF64Nat u) original
  else original

theorem mixed_correct (op : Instructions) (rule : NaNRule S) (ks km : Nat)
    (words : ∀ x ∈ xs, x < 2 * S.sign)
    {original : Nat} (spec : (∀ x ∈ xs, valid S x) → original = SignedMixed.serial32 xs) :
    mixed op rule ks km xs original = original := by
  unfold mixed
  dsimp only
  split
  · rename_i guard
    obtain ⟨len, cap, normal, finite⟩ := guard
    obtain ⟨input, _, order, norm⟩ := certified rule km words finite
    obtain ⟨_, perm, _, tree⟩ := Striped.tree_correct (f := SignedStripes.signed) ks
      (SignedMixed.widened input)
    have h := SignedMixed.prepare input perm tree order norm normal finite rfl (by omega) (by omega)
    rw [spec input]
    exact observe_correct op h
  · rfl

def wide (op : Instructions) (rule : NaNRule D) (ks km : Nat) (xs : List Nat) (original : Nat) :=
  let u := reduce rule km xs
  if 32 ≤ xs.length ∧ xs.length < 2^32 ∧ D.n ≤ u ∧ u < D.inf - (xs.length-1) then
    let a := Striped.tree SignedStripes.signed ks xs
    observe op a (SignedGuard.coefficient (xs.length-1)) u original
  else original

theorem wide_correct (op : Instructions) (rule : NaNRule D) (ks km : Nat)
    (words : ∀ x ∈ xs, x < 2 * D.sign)
    {original : Nat} (spec : (∀ x ∈ xs, valid D x) →
      original = f64ToF32Mode .rn (xs.foldl (fadd D .rn 0) 0)) :
    wide op rule ks km xs original = original := by
  unfold wide
  dsimp only
  split
  · rename_i guard
    obtain ⟨len, cap, normal, finite⟩ := guard
    have lt : reduce rule km xs < D.inf := by omega
    obtain ⟨input, _, order, norm⟩ := certified rule km words lt
    obtain ⟨_, perm, _, tree⟩ := Striped.tree_correct (f := SignedStripes.signed) ks input
    have small : xs.length-1 ≤ D.n := by change xs.length-1 ≤ 2^52; omega
    have safe : reduce rule km xs + (xs.length-1) < D.inf := by omega
    have h := SignedGuard.prepare input perm tree order norm normal (by omega) small safe
    rw [spec input]
    exact observe_correct op h
  · rfl

/-- A model using a zero NaN payload word in the unconditional norm
would incorrectly allow a finite root after a signaling NaN. -/
theorem placeholder :
    let q := fadd S .rn 0 0 0x7f800001
    q = 0 ∧ fadd S .rn 0 q 0x3f800000 = 0x3f800000 ∧
    fadd S .rn (x86_32.word 0 0x7f800001) 0 0x7f800001 = 0x7fc00001 := by
  decide +kernel

end AsIf.Optimizations.SignedFinite
