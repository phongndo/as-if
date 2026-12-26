import AsIfReal.NaNJoint
import AsIfReal.SparseCapacity

/-!
A caller saves one message for a whole packet. The receiver then selects
a *single* (processor, operation) pair and runs it at every position.
This order of quantifiers matters. No lower bound assumes that calls on
different positions can be chosen independently.
-/

namespace AsIfReal.NaNMessage.Packet

open AsIf.Observation (Sufficient)
open AsIfReal.SparseCode
open Fintype (card)
open Joint (Exceptional wanted)

attribute [local instance] wordFintype

variable {F R V M α : Type} {n r : Nat} {dev host : F → Word → R}
  {v : Word → V}

/-- Preserve the difference between an ordinary argument and a NaN
whose sign and payload happen to equal the default tag. -/
def profile (x : Word) : Option Tag := if nan x then some (raw x) else none

@[simp] theorem profile_some (x : Word) : (profile x).isSome = nan x := by
  unfold profile
  split <;> simp_all

abbrev Input (n r : Nat) :=
  {x : Fin n → Word // weight (profile ∘ x) ≤ r}

def profiles (x : Input n r) : Pattern Tag n r := ⟨profile ∘ x.val, x.property⟩

/-- The only hypothesis for achievability. The device output and the
profile determine the paired host's word for each allowed call. -/
def Repairable (dev host : F → Word → R) : Prop :=
  ∀ f x y, dev f x = dev f y → profile x = profile y → host f x = host f y

/-- The two calls used for lower bounds, with their respective
constant-device domains and the distinctions made by the host. -/
structure Probes (dev host : F → Word → R) where
  log : F
  sine : F
  log_fixed : ∀ x y, Fiber x → Fiber y → dev log x = dev log y
  log_tag : ∀ x y, Fiber x → Fiber y → host log x = host log y → tag x = tag y
  sine_fixed : ∀ x y, Exceptional x → Exceptional y → dev sine x = dev sine y
  sine_tag : ∀ x y, Exceptional x → Exceptional y → host sine x = host sine y →
    wanted x = wanted y

def Valid (dev host : F → Word → R) (v : Word → V) (s : Input n r → M) : Prop :=
  ∀ f, Sufficient (fun x => (v ∘ x.val, dev f ∘ x.val, s x)) (fun x => host f ∘ x.val)

variable {s : Input n r → M}

theorem recover (repair : Repairable dev host)
    (ok : Sufficient (fun x => (v ∘ x.val, s x)) (fun x => profile ∘ x.val)) :
    Valid dev host v s := by
  intro f x y eq
  obtain ⟨pub, h⟩ := Prod.mk.inj eq
  obtain ⟨main, sent⟩ := Prod.mk.inj h
  exact funext fun i => repair f _ _ (congrFun main i)
    (congrFun (ok x y (Prod.ext pub sent)) i)

theorem Valid.test (ok : Valid dev host v s)
    (P : Word → Prop) (f : F) (answer : Word → Tag)
    (fixed : ∀ x y, P x → P y → dev f x = dev f y)
    (distinguish : ∀ x y, P x → P y → host f x = host f y → answer x = answer y)
    {x y : Input n r} (hx : ∀ i, P (x.val i)) (hy : ∀ i, P (y.val i))
    (pub : v ∘ x.val = v ∘ y.val) (sent : s x = s y) (i : Fin n) :
    answer (x.val i) = answer (y.val i) := by
  have flat : dev f ∘ x.val = dev f ∘ y.val :=
    funext fun j => fixed _ _ (hx j) (hy j)
  exact distinguish _ _ (hx i) (hy i)
    (congrFun (ok f y x (Prod.ext pub (Prod.ext flat sent))) i)

/-- Log identifies an ordinary argument with positive canonical. Sine
identifies infinity with negative canonical. The pair separates them. -/
theorem separate {x y : Word} (l : tag x = tag y) (a : wanted x = wanted y) :
    profile x = profile y := by
  cases hx : nan x <;> cases hy : nan y <;>
    simp [profile, tag, wanted, hx, hy, canonical] at l a ⊢
  · exact (by have : (false, 0#22) = (true, 0#22) := l.trans a.symm; cases this)
  · exact (by have : (false, 0#22) = (true, 0#22) := l.symm.trans a; cases this)
  · exact l

def negInf : Word := (true, 255, false, 0)

@[simp] theorem inf_fiber : Fiber negInf := Or.inr ⟨rfl, by decide⟩
@[simp] theorem inf_exceptional : Exceptional negInf := rfl
@[simp] theorem inf_nan : nan negInf = false := rfl
@[simp] theorem inf_profile : profile negInf = none := rfl

/-- One NaN for each tag used in the lower bound. The raw words may
include signaling inputs. Negative infinity is the ordinary symbol. -/
structure Samples (α : Type) where
  word : α → Word
  valid : ∀ a, nan (word a) = true
  unique : Function.Injective (raw ∘ word)

namespace Samples

def rep (a : Samples α) : Option α → Word
  | none => negInf
  | some t => a.word t

variable (a : Samples α)

theorem in_log (x : Option α) : Fiber (a.rep x) := by
  cases x with
  | none => exact inf_fiber
  | some t => exact Or.inl (a.valid t)

theorem in_sine (x : Option α) : Exceptional (a.rep x) := by
  cases x with
  | none => exact inf_exceptional
  | some t =>
    have h := a.valid t
    simp [nan] at h
    exact h.1

theorem injective : Function.Injective (profile ∘ a.rep) := by
  intro x y h
  cases x <;> cases y <;> simp [rep, profile, a.valid] at h ⊢
  exact a.unique h

def inputs (x : Pattern α n r) : Input n r :=
  ⟨a.rep ∘ x.val, by
    refine (weight_eq (y := x.val) ?_).trans_le x.property
    intro i
    cases h : x.val i <;> simp [rep, h, a.valid]⟩

theorem lossless (probes : Probes dev host) (ok : Valid dev host v s) :
    Lossless (v ∘ a.rep) (s ∘ a.inputs) := by
  intro x y eq
  obtain ⟨pub, sent⟩ := Prod.mk.inj eq
  funext i
  apply a.injective
  apply separate
  · exact ok.test Fiber probes.log tag probes.log_fixed probes.log_tag
      (x := a.inputs y) (y := a.inputs x)
      (fun j => a.in_log _) (fun j => a.in_log _) pub sent i
  · exact ok.test Exceptional probes.sine wanted probes.sine_fixed probes.sine_tag
      (x := a.inputs y) (y := a.inputs x)
      (fun j => a.in_sine _) (fun j => a.in_sine _) pub sent i

theorem lower [Fintype α] [Fintype M] (probes : Probes dev host)
    (ok : Valid dev host v s) (common : ∀ t, v (a.word t) = v negInf) :
    sparse (card α) n r ≤ card M := by
  have fixed (t : Option α) : v (a.rep t) = v negInf := by
    cases t with
    | none => rfl
    | some t => exact common t
  have inj : Function.Injective (s ∘ a.inputs) := by
    intro x y h
    exact Subtype.ext (a.lossless probes ok y x (Prod.ext
      (funext fun i => (fixed (x.val i)).trans (fixed (y.val i)).symm) h))
  rw [← pattern_card (α := α)]
  exact Fintype.card_le_of_injective _ inj

end Samples

def allTags : Samples Tag :=
  ⟨quiet, fun _ => by simp [nan, quiet], fun _ _ h => h⟩

/-- A converse for raw word protocols. A public map can inspect all
32 bits. Restrict it to negative infinity and the quiet NaN of each
tag to obtain a lossless code of the same size. -/
theorem Valid.fits [Fintype V] [Fintype M] (ok : Valid dev host v s)
    (probes : Probes dev host) : Fits (2^23) (card V - 1) n r (card M) := by
  classical
  rw [← tag_card]
  exact (allTags.lossless probes ok).fits _

theorem from_code (repair : Repairable dev host)
    {view : Option Tag → V} {send : Pattern Tag n r → M} (ok : Lossless view send) :
    Valid dev host (view ∘ profile) (send ∘ profiles) :=
  recover repair (fun x y eq => ok (profiles x) (profiles y) eq)

/-- Exact feasibility with any choice of one public function, shared
between positions. Every size p+1 is represented by Option (Fin p). -/
theorem arbitrary [Fintype M] (probes : Probes dev host) (repair : Repairable dev host)
    (p n r : Nat) :
    (∃ (view : Word → Option (Fin p)) (send : Input n r → M), Valid dev host view send) ↔
    Fits (2^23) p n r (card M) := by
  constructor
  · rintro ⟨view,send,ok⟩
    simpa using ok.fits probes
  intro h
  rw [← tag_card] at h
  obtain ⟨view,send,ok⟩ := h.attainable
  exact ⟨_, _, from_code repair ok⟩

theorem one [Fintype M] (probes : Probes dev host) (repair : Repairable dev host)
    (p n : Nat) :
    (∃ (view : Word → Option (Fin p)) (send : Input n 1 → M), Valid dev host view send) ↔
    1 + n*2^23 ≤ (1+n*p)*card M :=
  (arbitrary probes repair p n 1).trans (fits_one _ _ _ _)

end AsIfReal.NaNMessage.Packet
