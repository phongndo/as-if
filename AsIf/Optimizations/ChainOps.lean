import AsIf.Optimizations.Chain

/-!
Interchange-word source semantics for comparison chains. Add and subtract
operate on the subnormal grid. Multiplication and FMA use the squared grid,
division scales the numerator by the reciprocal of the grid unit. Encode
after **every** instruction. The denormal mode is gradual, traps are
masked, and FP status and errno are outside the observable.
-/

namespace AsIf.Chain
open Ordered Grid Fused

variable {f : Format}

structure Finite (f : Format) where
  bits : Nat
  fits : bits < 2*f.sign
  finite : bits % f.sign < f.inf

structure Positive (f : Format) where
  bits : Nat
  pos : 0 < bits
  finite : bits < f.inf

def Finite.z (b : Finite f) : Int :=
  if f.sign ≤ b.bits then -↑(value f.n (b.bits % f.sign))
  else ↑(value f.n (b.bits % f.sign))

def Positive.v (a : Positive f) := value f.n a.bits

theorem Positive.strict (a : Positive f) : 0 < a.v := by
  simpa [v, show value f.n 0 = 0 by simp [value]] using increasing f.nt a.pos

theorem Finite.read_eq (b : Finite f) :
    read f b.bits = .finite b.z (decide (f.sign ≤ b.bits)) := by
  have := b.finite
  simp [Fused.read, z, Nat.ne_of_lt this, Nat.not_lt.mpr (Nat.le_of_lt this)]

theorem Positive.read_eq (a : Positive f) :
    read f a.bits = .finite ↑a.v false := by
  have h := a.finite
  have lt := Nat.lt_trans h f.room
  simp [Fused.read, v, Nat.mod_eq_of_lt lt, Nat.not_le.mpr lt, Nat.ne_of_lt h,
    Nat.not_lt.mpr (Nat.le_of_lt h)]

inductive Op (f : Format) where
  | add (b : Finite f)
  | sub (b : Finite f)
  | mul (a : Positive f)
  | div (a : Positive f)
  | fma (a : Positive f) (b : Finite f)
  | root

/-- Generalize `Fused.write` to a rational with arbitrary positive
denominator. The caller supplies any representable NaN encoding. -/
def encode (f : Format) (nan d : Nat) : Exact → Nat
  | .nan => nan
  | .infinity s => f.pack s f.inf
  | .finite z sz => f.pack (negative z sz) (round f d z.natAbs)

theorem encode_product (f : Format) (nan : Nat) (a : Exact) :
    encode f nan (2^f.q) a = write f .nearest nan a := by
  cases a <;> rfl

theorem encoded {nan d : Nat} (hn : f.inf < nan % f.sign) (hd : 0 < d) (a : Exact) :
    word f (encode f nan d a) =
      match a with
      | .nan => 0
      | .infinity s => signed f s f.inf
      | .finite z _ => rounded f d z := by
  cases a with
  | nan => exact word_nan hn
  | infinity s => exact word_pack f s (Nat.le_refl _)
  | finite z sz =>
    rw [encode, word_pack f _ (round_correct f hd _).1]
    by_cases hz : z = 0
    · have e : round f d 0 = 0 := by
        simpa [value] using round_exact f hd (Nat.zero_le f.inf)
      simp [hz, rounded, signed, e]
    · simp [negative, hz, rounded]

private theorem fits_pack (s : Bool) {m : Nat} (h : m ≤ f.inf) :
    f.pack s m < 2*f.sign := by
  have := f.room
  unfold Format.pack
  split <;> omega

theorem encode_bound {nan d : Nat} (hn : nan < 2*f.sign) (hd : 0 < d) (a : Exact) :
    encode f nan d a < 2*f.sign := by
  cases a with
  | nan => exact hn
  | infinity s => exact fits_pack s (Nat.le_refl _)
  | finite z sz => exact fits_pack _ (round_correct f hd _).1

def Op.execute (op : Op f) (nan x : Nat) : Nat :=
  match op with
  | .add b => encode f nan 1 ((read f x).add .nearest (read f b.bits))
  | .sub b => encode f nan 1 ((read f x).add .nearest (read f b.bits).neg)
  | .mul a => write f .nearest nan ((read f x).mul (read f a.bits))
  | .div a => encode f nan a.v ((read f x).scale f.q)
  | .fma a b => Fused.fma f .nearest nan (read f x) (read f a.bits) (read f b.bits)
  | .root =>
    match f.classify x with
    | .nonneg m => f.pack (decide (f.sign ≤ x ∧ m = 0)) (RootCompare.sqrt f m)
    | _ => nan

theorem Op.execute_bound (op : Op f) {nan : Nat} (hn : nan < 2*f.sign) (x : Nat) :
    op.execute nan x < 2*f.sign := by
  cases op with
  | add _ | sub _ => exact encode_bound hn (by decide : 0 < 1) _
  | mul _ | fma _ _ => exact write_bound hn _ _
  | div a => exact encode_bound hn a.strict _
  | root =>
    simp only [execute]
    split
    · exact fits_pack _ (Preimage.root_bound f (Format.classified (by assumption)))
    · exact hn

def Op.lower : Op f → Step
  | .add b => .affine ⟨1, b.z, 1, by decide, by decide⟩
  | .sub b => .affine ⟨1, -b.z, 1, by decide, by decide⟩
  | .mul a => .affine ⟨a.v, 0, 2^f.q, a.strict, Nat.pow_pos (by decide)⟩
  | .div a => .affine ⟨2^f.q, 0, a.v, Nat.pow_pos (by decide), a.strict⟩
  | .fma a b => .affine ⟨a.v, b.z * ↑(2^f.q : Nat), 2^f.q, a.strict, Nat.pow_pos (by decide)⟩
  | .root => .root

private theorem signed_inf (f : Format) (s : Bool) :
    signed f s f.inf = if s then 1 else top f := by
  cases s <;> simp [signed, zero, top] <;> omega

private theorem root_eq {nan : Nat} (hn : f.inf < nan % f.sign) (x : Nat) :
    word f ((Op.root (f := f)).execute nan x) = eval f .root (word f x) := by
  rw [Op.execute, eval]
  cases h : f.classify x with
  | nan =>
    rw [word_nan hn]
    simp [word, Format.rank, h, key, zero]
  | negative =>
    have := Format.negative_rank h
    have := f.endpoint
    rw [word_nan hn]
    simp only [word, Format.rank, h, key, zero]
    rw [ite_eq_left (by omega)]
  | nonneg m =>
    have hs : (decide (f.sign ≤ x ∧ m = 0)) = true → RootCompare.sqrt f m = 0 := by
      intro z
      have e := (decide_eq_true_iff.mp z).2
      exact Nat.eq_zero_of_le_zero ((RootCompare.cut_iff f (Format.classified h) 0).mpr (by omega))
    rw [word_pack f _ (Preimage.root_bound f (Format.classified h))]
    have eq : word f x = zero f + m := by simp [word, Format.rank, h, key, zero]; omega
    rw [eq, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
    unfold signed
    split
    · rw [hs (by assumption)]; omega
    · rfl

theorem Op.lower_correct (op : Op f) {x nan : Nat} (hx : x < 2*f.sign)
    (hn : f.inf < nan % f.sign) :
    word f (op.execute nan x) = eval f op.lower (word f x) := by
  have sign (a : Positive f) : negative ↑a.v false = false := by
    simp [negative]
  have casesX : word f x = 0 ∨ word f x = 1 ∨ word f x = top f ∨
      (word f x ≠ 0 ∧ word f x ≠ 1 ∧ word f x ≠ top f ∧ ¬word f x ≤ 1) := by
    have := word_bound f x
    omega
  have one : 1 < top f := by unfold top; have := f.pos; omega
  cases op with
  | root => exact root_eq hn x
  | add b | sub b =>
    simp only [execute, b.read_eq, encoded hn (by decide : 0 < 1), Ordered.read_eq hx,
      lower, eval, Affine.eval, Affine.numerator]
    rcases casesX with h | h | h | ⟨h₀, h₁, ht, h⟩ <;>
      simp [Exact.add, Exact.neg, signed_inf, show top f ≠ 0 by omega, Nat.ne_of_gt one,
        Nat.not_le.mpr one, *]
  | div a =>
    simp only [execute, encoded hn a.strict, Ordered.read_eq hx,
      lower, eval, Affine.eval, Affine.numerator]
    rcases casesX with h | h | h | ⟨h₀, h₁, ht, h⟩ <;>
      simp [Exact.scale, signed_inf, show top f ≠ 0 by omega, Nat.ne_of_gt one,
        Nat.not_le.mpr one, *]
  | mul a | fma a _ =>
    simp only [execute, Fused.fma, a.read_eq, Finite.read_eq, word_write hn, Ordered.read_eq hx,
      lower, eval, Affine.eval, Affine.numerator]
    have nz := Nat.ne_of_gt a.strict
    rcases casesX with h | h | h | ⟨h₀, h₁, ht, h⟩ <;>
      simp [Exact.mul, Exact.add, Exact.scale, signed_inf, show top f ≠ 0 by omega,
        Nat.ne_of_gt one, Nat.not_le.mpr one, *]

abbrev NaN (f : Format) := {b : Nat // b < 2*f.sign ∧ f.inf < b % f.sign}

/-- `nans` supplies a potentially different NaN result for each instruction.
The proof works for every such sequence. -/
def execute (nans : Nat → NaN f) : List (Op f) → Nat → Nat
  | [], x => x
  | op :: rest, x => execute nans rest (op.execute (nans rest.length).val x)

theorem run_correct (nans : Nat → NaN f) (ops : List (Op f)) {x : Nat} (hx : x < 2*f.sign) :
    word f (execute nans ops x) = run f (ops.map Op.lower) (word f x) := by
  induction ops generalizing x with
  | nil => rfl
  | cons op rest ih =>
    rw [execute, List.map_cons, run,
      ih (op.execute_bound (nans rest.length).property.1 _),
      op.lower_correct hx (nans rest.length).property.2]

end AsIf.Chain
