import AsIf.Semantics.Observation
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
How many messages does an exact correction need when the receiver also
learns k fixed parities of a binary32 input?

The lower bound assumes the receiver sees one common main result on the
logarithm fiber below. The upper bound recovers the correction on *every*
word, without using a main result. This module only concerns the word
relation. The Apple capture tests which computations realize that relation.
-/

namespace AsIfReal.NaNMessage

open AsIf.Observation (Sufficient)
open Fintype (card)

/-- Sign, biased exponent, high fraction bit, remaining fraction. -/
abbrev Word := Bool × BitVec 8 × Bool × BitVec 22
abbrev Tag := Bool × BitVec 22

def raw (x : Word) : Tag := (x.1, x.2.2.2)
def canonical : Tag := (false, 0)

def nan (x : Word) : Bool :=
  x.2.1 == 255 && (x.2.2.1 || x.2.2.2 != 0)

def tag (x : Word) : Tag := if nan x then raw x else canonical

def quiet (t : Tag) : Word := (t.1, 255, true, t.2)

/-- NaNs and all negative inputs except negative zero. The reference
word on this fiber is the quiet NaN with the indicated sign and payload. -/
def Fiber (x : Word) : Prop :=
  nan x = true ∨ (x.1 = true ∧ x.2 ≠ (0, false, 0))

def diff (x y : Word) : Word :=
  (x.1 ^^ y.1, x.2.1 ^^^ y.2.1, x.2.2.1 ^^ y.2.2.1, x.2.2.2 ^^^ y.2.2.2)

variable {V M : Type}

/-- Equality of the public observations depends only on the XOR difference.
This holds for any selection of coordinates or parities, even after a
fixed change of labels. There is no linearity condition on the message. -/
def LinearView (view : Word → V) : Prop :=
  ∀ a b x y, diff a b = diff x y → view a = view b → view x = view y

/-- A necessary condition when all words on the fiber give the same
device result. It allows arbitrary observations outside the fiber. -/
def Separates (view : Word → V) (send : Word → M) : Prop :=
  ∀ x y, Fiber x → Fiber y → view x = view y → send x = send y → tag x = tag y

/-- A sufficient condition even if the device result gives no information. -/
def Recovers (view : Word → V) (send : Word → M) : Prop :=
  Sufficient (fun x => (view x, send x)) tag

theorem Recovers.separates {v : Word → V} {s : Word → M} (h : Recovers v s) :
    Separates v s := fun x y _ _ a b => h y x (Prod.ext a b)

section Interface

variable {F Result : Type} {v : Word → V} {s : Word → M}
  {device reference : F → Word → Result}

/-- A single encoder for all functions. Its argument excludes the
function identity. The decoder sees the chosen function and its result
in addition to the public and private messages. -/
def Correct (device reference : F → Word → Result) (v : Word → V) (s : Word → M) : Prop :=
  Sufficient (fun p : F × Word => (p.1, device p.1 p.2, v p.2, s p.2))
    (fun p => reference p.1 p.2)

theorem Recovers.correct (h : Recovers v s) (decode : F → Result → Tag → Result)
    (restore : ∀ f x, reference f x = decode f (device f x) (tag x)) :
    Correct device reference v s := by
  rintro ⟨f, x⟩ ⟨g, y⟩ same
  change (g, device g y, v y, s y) = (f, device f x, v x, s x) at same
  obtain ⟨rfl, a⟩ := Prod.mk.inj same
  obtain ⟨out, info⟩ := Prod.mk.inj a
  exact (restore g y).trans (by rw [out, h x y info, ← restore])

/-- A single function with one constant device word and an injective
encoding of the tag in the reference word forces the lower bound. -/
theorem Correct.separates (h : Correct device reference v s)
    (log : F) (fixed : Result) (encode : Tag → Result)
    (injective : Function.Injective encode)
    (on_device : ∀ x, Fiber x → device log x = fixed)
    (on_cpu : ∀ x, Fiber x → reference log x = encode (tag x)) :
    Separates v s := by
  intro x y hx hy a b
  have same : reference log x = reference log y :=
    h (log,y) (log,x) (Prod.ext rfl (Prod.ext
      ((on_device x hx).trans (on_device y hy).symm) (Prod.ext a b)))
  rw [on_cpu x hx, on_cpu y hy] at same
  exact injective same

end Interface

@[simp] theorem fiber_quiet (t : Tag) : Fiber (quiet t) :=
  Or.inl (by simp [nan, quiet])

@[simp] theorem tag_quiet (t : Tag) : tag (quiet t) = t := by
  simp [tag, nan, quiet, raw]

-- Keep the actual enumeration opaque. Only its size is needed.
noncomputable local instance wordFintype (n : Nat) : Fintype (BitVec n) :=
  Classical.choice ⟨Fintype.ofEquiv (Fin (2^n))
    ⟨BitVec.ofFin, BitVec.toFin, by intro x; simp, by intro x; simp⟩⟩

theorem bits_card (n : Nat) : card (BitVec n) = 2^n := by
  let e : BitVec n ≃ Fin (2^n) :=
    ⟨BitVec.toFin, BitVec.ofFin, by intro x; simp, by intro x; simp⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

theorem tag_card : card Tag = 2^23 := by
  rw [Fintype.card_prod, Fintype.card_bool, bits_card]
  decide

theorem word_card : card Word = 2^32 := by
  simp only [Word, Fintype.card_prod, Fintype.card_bool, bits_card]
  decide

section Lower

variable {v : Word → V} {s : Word → M}

/-- All sign and payload combinations occur on one common outcome. -/
theorem quiet_injective (ok : Separates v s) :
    Function.Injective (fun t => (v (quiet t), s (quiet t))) := by
  intro a b e
  obtain ⟨h, g⟩ := Prod.mk.inj e
  simpa using ok _ _ (fiber_quiet a) (fiber_quiet b) h g

/-- If every ordinary negative argument looks like the canonical
quiet NaN, translation invariance forces all quiet NaNs to look alike.
The exponents 1, 2 and 252 have XOR 255. -/
private theorem collapse (lin : LinearView v)
    (forced : ∀ x, Fiber x → tag x = canonical → v x = v (quiet canonical)) :
    ∀ t, v (quiet t) = v (quiet canonical) := by
  rintro ⟨sign, p⟩
  have first : v (true, 1, true, 0) = v (quiet canonical) :=
    forced _ (Or.inr ⟨rfl, by decide⟩) (by decide)
  cases sign
  · apply lin (true, 1, true, p) (true, 1, true, 0)
    · simp [diff, quiet, canonical]
    exact (forced _ (Or.inr ⟨rfl, by simp⟩) (by simp [nan, tag, canonical])).trans first.symm
  · have last : v (true, 252, true, 0) = v (quiet canonical) :=
      forced _ (Or.inr ⟨rfl, by decide⟩) (by decide)
    rw [← last]
    apply lin (true, 2, true, p) (true, 1, true, 0)
    · simp [diff, quiet]
    exact (forced _ (Or.inr ⟨rfl, by simp⟩) (by simp [nan, tag, canonical])).trans first.symm

/-- Equality in the elementary counting bound would use every pair of
public and private symbols on quiet NaNs. This forces collapse. -/
theorem strict_product [Fintype V] [Fintype M] (more : 1 < card V)
    (lin : LinearView v) (ok : Separates v s) : 2^23 < card V * card M := by
  rw [← tag_card, ← Fintype.card_prod]
  apply Fintype.card_lt_of_injective_not_surjective _ (quiet_injective ok)
  intro onto
  have all := collapse lin (by
    intro x hx ht
    obtain ⟨t, pair⟩ := onto (v x, s x)
    obtain ⟨a, b⟩ := Prod.mk.inj pair
    have e := ok _ _ (fiber_quiet t) hx a b
    rw [tag_quiet, ht] at e
    exact a.symm.trans (congrArg (v ∘ quiet) e))
  have equal : ∀ u, u = v (quiet canonical) := by
    intro u
    obtain ⟨t, pair⟩ := onto (u, s (quiet canonical))
    exact (Prod.mk.inj pair).1.symm.trans (all t)
  have small := Fintype.card_le_one_iff.mpr (fun a b => (equal a).trans (equal b).symm)
  exact (Nat.not_le_of_lt more) small

/-- Every nonzero XOR difference occurs between two words on the
fiber which require different corrections. In particular, the quiet
bit alone distinguishes negative infinity from a negative quiet NaN. -/
theorem difference_witness (d : Word) (ne : d ≠ (false, 0, false, 0)) :
    ∃ x y, diff x y = d ∧ Fiber x ∧ Fiber y ∧ tag x ≠ tag y := by
  rcases d with ⟨sign, e, q, p⟩
  by_cases he : e = 0
  · subst e
    by_cases hp : p = 0#22
    · subst p
      cases sign
      · cases q
        · exact (ne rfl).elim
        exact ⟨quiet (true, 0), (true, 255, false, 0), by decide, fiber_quiet _,
          Or.inr ⟨rfl, by decide⟩, by decide⟩
      · refine ⟨quiet (false, 1), (true, 255, !q, 1), ?_, fiber_quiet _, ?_, ?_⟩
        · simp [diff, quiet]
        · exact Or.inl (by simp [nan])
        · simp [tag, nan, quiet, raw]
    · refine ⟨quiet canonical, (sign, 255, !q, p), ?_, fiber_quiet _, ?_, ?_⟩
      · simp [diff, quiet, canonical]
      · exact Or.inl (by simp [nan, hp])
      · simp [tag, nan, hp, quiet, raw, canonical, Ne.symm hp]
  · obtain ⟨a, nz, different⟩ : ∃ a : BitVec 22, a ≠ 0#22 ∧ a ≠ p := by
      by_cases h : p = 1
      · exact ⟨2, by decide, by rw [h]; decide⟩
      exact ⟨1, by decide, Ne.symm h⟩
    have exp : 255#8 ^^^ e ≠ 255#8 := by
      intro eq
      apply he
      exact (BitVec.xor_right_inj (255 : BitVec 8)).mp (by simpa using eq)
    refine ⟨quiet (!sign, a), (true, 255 ^^^ e, !q, a ^^^ p), ?_, fiber_quiet _, ?_, ?_⟩
    · simp [diff, quiet, ← BitVec.xor_assoc]
    · exact Or.inr ⟨rfl, by simp [different]⟩
    · simp [tag, nan, exp, quiet, raw, canonical, nz]

theorem no_message [Subsingleton M] (lin : LinearView v) (ok : Separates v s) :
    Function.Injective v := by
  intro x y same
  by_contra ne
  have nz : diff x y ≠ (false, 0, false, 0) := by
    rcases x with ⟨a, b, c, d⟩
    rcases y with ⟨w, z, u, t⟩
    simp [diff, BitVec.xor_eq_zero_iff] at ne ⊢
    exact ne
  obtain ⟨a, b, eq, ha, hb, wrong⟩ := difference_witness _ nz
  exact wrong (ok a b ha hb (lin x y a b eq.symm same) (Subsingleton.elim _ _))

end Lower

/-- Size of the message alphabet, counting the ordinary symbol once. -/
def minimum (k : Nat) : Nat :=
  if k = 0 then 2^23 else if k = 32 then 1 else 2^(23-k) + 1

theorem lower [Fintype V] [Fintype M] {v : Word → V} {s : Word → M}
    {k : Nat} (h : k ≤ 32) (size : card V = 2^k)
    (lin : LinearView v) (ok : Separates v s) : minimum k ≤ card M := by
  unfold minimum
  split
  · rename_i zero
    have count := Fintype.card_le_of_injective _ (quiet_injective ok)
    rwa [tag_card, Fintype.card_prod, size, zero, Nat.pow_zero, Nat.one_mul] at count
  rename_i pos
  split
  · exact Fintype.card_pos_iff.mpr ⟨s (quiet canonical)⟩
  rename_i short
  by_cases small : k ≤ 23
  · have many : 1 < card V := by
      rw [size]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 0 < k)
    have strict := strict_product many lin ok
    rw [size] at strict
    have step : 2^k * 2^(23-k) < 2^k * card M := by
      rwa [← Nat.pow_add, Nat.add_sub_of_le small]
    exact Nat.lt_of_mul_lt_mul_left step
  · rw [Nat.sub_eq_zero_of_le (by omega : 23 ≤ k), Nat.pow_zero]
    by_contra little
    have : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have count := Fintype.card_le_of_injective _ (no_message lin ok)
    rw [word_card, size] at count
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) (by omega : k < 32))) count

section Upper

def pack (t : Tag) : BitVec (1+22) := BitVec.ofBool t.1 ++ t.2

theorem pack_injective : Function.Injective pack := by
  intro x y eq
  apply Prod.ext
  · have first (t : Tag) : (pack t).msb = t.1 := by
      exact (BitVec.msb_append (x := BitVec.ofBool t.1) (y := t.2)).trans
        ((ite_eq_right (by decide : (1 : Nat) ≠ 0)).trans (BitVec.msb_ofBool _))
    exact (first x).symm.trans ((congrArg BitVec.msb eq).trans (first y))
  · exact (BitVec.setWidth_append_eq_right (a := BitVec.ofBool x.1) (b := x.2)).symm.trans
      ((congrArg (BitVec.setWidth 22) eq).trans BitVec.setWidth_append_eq_right)

/-- Publish the low k bits of the raw tag without testing the exponent. -/
def reveal (k : Nat) (x : Word) : BitVec k := (pack (raw x)).setWidth k

/-- Send the remaining bits on NaNs. Reserve a separate symbol for every
other word. Past 23 public bits this costs just a single flag. -/
def residual (k : Nat) (x : Word) : Option (BitVec (23-k)) :=
  if nan x then some ((pack (raw x)).extractLsb' k (23-k)) else none

theorem reveal_linear (k : Nat) : LinearView (reveal k) := by
  have split (a b : Word) : reveal k (diff a b) = reveal k a ^^^ reveal k b := by
    simp only [reveal, raw, pack, diff, ← BitVec.setWidth_xor, BitVec.xor_append,
      BitVec.ofBool_xor_ofBool]
  intro a b x y eq same
  have := congrArg (reveal k) eq
  rw [split, split, same, BitVec.xor_self] at this
  exact BitVec.xor_eq_zero_iff.mp this.symm

theorem parts {k : Nat} {a b : BitVec 23}
    (lo : a.setWidth k = b.setWidth k)
    (hi : a.extractLsb' k (23-k) = b.extractLsb' k (23-k)) : a = b := by
  ext i lt
  by_cases h : i < k
  · have e := congrArg (fun w : BitVec k => w[i]) lo
    simpa [← BitVec.getLsbD_eq_getElem, h] using e
  · have index : i-k < 23-k := by omega
    have e := congrArg (fun w : BitVec (23-k) => w[i-k]) hi
    simpa [show k + (i-k) = i by omega, ← BitVec.getLsbD_eq_getElem, index] using e

theorem upper (k : Nat) : Recovers (reveal k) (residual k) := by
  intro x y eq
  obtain ⟨a, b⟩ := Prod.mk.inj eq
  unfold residual at b
  unfold tag
  split <;> split <;> simp_all only [↓reduceIte, Option.some.injEq, reduceCtorEq]
  exact pack_injective (parts a b)

private theorem identity : LinearView (id : Word → Word) := by
  intro a b x y eq same
  change a = b at same
  subst b
  rcases x with ⟨s, e, q, p⟩
  rcases y with ⟨t, f, r, u⟩
  have zero : diff (s,e,q,p) (t,f,r,u) = (false,0,false,0) := eq.symm.trans (by simp [diff])
  simp [diff, BitVec.xor_eq_zero_iff] at zero
  simp [zero]

/-- The optimum for the common-result fiber is attainable even if
no other input is excluded and the receiver needs the tag itself. -/
theorem attainable (k : Nat) :
    ∃ (A B : Type) (a : Fintype A) (b : Fintype B) (v : Word → A) (s : Word → B),
      @card A a = 2^k ∧ @card B b = minimum k ∧ LinearView v ∧ Recovers v s := by
  by_cases zero : k = 0
  · subst k
    refine ⟨Unit, Tag, inferInstance, inferInstance, fun _ => (), tag, ?_, tag_card, ?_, ?_⟩
    · simp
    · exact fun _ _ _ _ _ _ => rfl
    · exact fun _ _ e => (Prod.mk.inj e).2
  by_cases full : k = 32
  · subst k
    refine ⟨Word, Unit, inferInstance, inferInstance, id, fun _ => (), word_card, ?_, identity, ?_⟩
    · simp [minimum]
    · exact fun _ _ e => congrArg tag (Prod.mk.inj e).1
  refine ⟨BitVec k, Option (BitVec (23-k)), inferInstance, inferInstance,
    reveal k, residual k, bits_card k, ?_, reveal_linear k, upper k⟩
  rw [Fintype.card_option, bits_card]
  simp [minimum, zero, full]

end Upper

/-! The actual public view in the Apple sweep. The most significant byte
of the slot is the input's high byte XOR payload bits 4 through 11. -/

def batch (x : Word) : BitVec 8 :=
  (BitVec.ofBool x.1 ++ x.2.1.extractLsb' 1 7) ^^^ x.2.2.2.extractLsb' 4 8

abbrev Short := Option (Bool × BitVec 10 × BitVec 4)

def short (x : Word) : Short :=
  if nan x then some (x.1, x.2.2.2.extractLsb' 12 10, x.2.2.2.extractLsb' 0 4)
  else none

theorem batch_linear : LinearView batch := by
  have pair (x y : Word) : batch (diff x y) = batch x ^^^ batch y := by
    simp only [batch, diff, BitVec.extractLsb'_xor]
    rw [← BitVec.ofBool_xor_ofBool, ← BitVec.xor_append]
    ac_rfl
  intro a b x y eq same
  have e := congrArg batch eq
  rw [pair, pair, same, BitVec.xor_self] at e
  exact BitVec.xor_eq_zero_iff.mp e.symm

private theorem payload (x : BitVec 22) :
    (x.extractLsb' 12 10 ++ x.extractLsb' 4 8 ++ x.extractLsb' 0 4) = x := by
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem batch_upper : Recovers batch short := by
  intro x y both
  obtain ⟨a, b⟩ := Prod.mk.inj both
  unfold short at b
  unfold tag
  split <;> split <;> simp_all only [↓reduceIte, Option.some.injEq, reduceCtorEq]
  rename_i hy hx
  obtain ⟨sign, tail⟩ := Prod.mk.inj b
  obtain ⟨hi, lo⟩ := Prod.mk.inj tail
  simp only [nan, Bool.and_eq_true, beq_iff_eq] at hy hx
  unfold batch at a
  rw [hy.1, hx.1, sign] at a
  have mid := (BitVec.xor_right_inj _).mp a
  exact Prod.ext sign (by
    change y.2.2.2 = x.2.2.2
    calc
      _ = _ := (payload y.2.2.2).symm
      _ = _ := by rw [hi, mid, lo]
      _ = _ := payload x.2.2.2)

theorem batch_exact :
    (∀ {B : Type} [Fintype B] (s : Word → B), Separates batch s → 32769 ≤ card B) ∧
    (card Short = 32769 ∧ Recovers batch short) := by
  refine ⟨fun s ok => lower (by decide : 8 ≤ 32) (bits_card 8) batch_linear ok, ?_, batch_upper⟩
  simp only [Short, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, bits_card]
  decide

/-! Change one assumption. What if the main result reveals whether the
argument itself was a NaN? A domain error and a NaN input can both give
quiet NaNs but retain different words. -/

section Flag

variable {v : Word → V} {s : Word → M}

def WithFlag (v : Word → V) (s : Word → M) : Prop :=
  Sufficient (fun x => (v x, nan x, s x)) tag

/-- The flag can be obtained from the main result at the decoder. -/
theorem WithFlag.recover {R : Type} {main out : Word → R}
    (enough : WithFlag v s) (flag : R → Bool) (decode : R → Tag → R)
    (detect : ∀ x, flag (main x) = nan x)
    (restore : ∀ x, decode (main x) (tag x) = out x) :
    Sufficient (fun x => (main x, v x, s x)) out := by
  intro x y same
  obtain ⟨result, info⟩ := Prod.mk.inj same
  obtain ⟨obs, msg⟩ := Prod.mk.inj info
  have status : nan y = nan x := by rw [← detect, ← detect, result]
  have eq := enough x y (Prod.ext obs (Prod.ext status msg))
  exact (restore y).symm.trans (by rw [result, eq, restore])

/-- The flag does not separate two quiet NaNs. This lower bound only
uses the quiet inputs, so any public view of k bits obeys it. -/
theorem quiet_lower [Fintype V] [Fintype M] {k : Nat}
    (size : card V = 2^k)
    (inj : Function.Injective (fun t => (v (quiet t), s (quiet t)))) :
    2^(23-k) ≤ card M := by
  by_cases small : k ≤ 23
  · have count := Fintype.card_le_of_injective _ inj
    rw [tag_card, Fintype.card_prod, size] at count
    have step : 2^k * 2^(23-k) ≤ 2^k * card M := by
      rwa [← Nat.pow_add, Nat.add_sub_of_le small]
    exact Nat.le_of_mul_le_mul_left step (Nat.two_pow_pos _)
  · rw [Nat.sub_eq_zero_of_le (by omega : 23 ≤ k), Nat.pow_zero]
    exact Fintype.card_pos_iff.mpr ⟨s (quiet canonical)⟩

/-- This bound is about the actual output protocol. The result can reveal
arbitrary extra information on every input except the quiet NaNs. -/
theorem result_lower [Fintype V] [Fintype M] {k : Nat} {R : Type}
    {main out : Word → R} (size : card V = 2^k)
    (ok : Sufficient (fun x => (main x, v x, s x)) out)
    (fixed : ∀ a b, main (quiet a) = main (quiet b))
    (inj : Function.Injective (fun t => out (quiet t))) :
    2^(23-k) ≤ card M := by
  apply quiet_lower (v := v) (s := s) size
  intro a b same
  exact inj (ok (quiet b) (quiet a) (Prod.ext (fixed a b) same))

theorem WithFlag.inj (ok : WithFlag v s) :
    Function.Injective (fun t => (v (quiet t), s (quiet t))) := by
  intro a b same
  obtain ⟨u, w⟩ := Prod.mk.inj same
  have h := ok (quiet b) (quiet a) (Prod.ext u (Prod.ext (by simp [quiet, nan]) w))
  simpa using h

private theorem remove_flag (s : Word → M)
    (ok : Recovers v (fun x => if nan x then some (s x) else none)) :
    WithFlag v s := by
  intro x y same
  obtain ⟨obs, info⟩ := Prod.mk.inj same
  obtain ⟨flag, msg⟩ := Prod.mk.inj info
  exact ok x y (Prod.ext obs (by simp only [flag, msg]))

theorem flagged_upper (k : Nat) :
    WithFlag (reveal k) (fun x => (pack (raw x)).extractLsb' k (23-k)) :=
  remove_flag _ (upper k)

abbrev Payload := Bool × BitVec 10 × BitVec 4

def compact (x : Word) : Payload :=
  (x.1, x.2.2.2.extractLsb' 12 10, x.2.2.2.extractLsb' 0 4)

theorem flagged_batch :
    (∀ {B : Type} [Fintype B] (s : Word → B), WithFlag batch s → 32768 ≤ card B) ∧
    (card Payload = 32768 ∧ WithFlag batch compact) := by
  refine ⟨fun s ok => quiet_lower (bits_card 8) ok.inj, ?_, remove_flag _ batch_upper⟩
  simp only [Payload, Fintype.card_prod, Fintype.card_bool, bits_card]
  decide

end Flag

end AsIfReal.NaNMessage
