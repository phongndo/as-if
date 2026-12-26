import AsIfReal.NaNMessage

/-!
A result word can identify input NaNs for one function and merge
them with infinities for another. This module treats the two functions
as a single protocol, with one encoder chosen before either call.

The hypotheses about the main and reference results are explicit.
The experiment in tests/colab/nan_words.cu checks those hypotheses for
two particular compiled functions on one device and its host.
-/

namespace AsIfReal.NaNMessage.Joint

open Fintype (card)
attribute [local instance] wordFintype

variable {V M : Type} {v : Word → V} {s : Word → M}

/-- All exponent bits are set. Both infinities are in this class. -/
def Exceptional (x : Word) : Prop := x.2.1 = 255

/-- At a marker, carry sign and low payload on input NaNs. Substitute
the tag of negative canonical for either infinity. -/
def wanted (x : Word) : Tag :=
  if nan x then raw x else (true, 0)

/-- The sine call alone requires separation on the entire class. -/
def Enough (v : Word → V) (s : Word → M) : Prop :=
  ∀ x y, Exceptional x → Exceptional y → v x = v y → s x = s y → wanted x = wanted y

@[simp] theorem quiet_exceptional (a : Tag) : Exceptional (quiet a) := rfl
@[simp] theorem wanted_quiet (a : Tag) : wanted (quiet a) = a := by
  simp [wanted, quiet, nan, raw]

section Relation

variable {F R : Type} {main out : F → Word → R}

theorem necessary (ok : Correct main out v s)
    (sine : F) (marker : R) (encode : Tag → R) (inj : Function.Injective encode)
    (same : ∀ x, Exceptional x → main sine x = marker)
    (ref : ∀ x, Exceptional x → out sine x = encode (wanted x)) :
    Enough v s := by
  intro x y hx hy a b
  have eq : out sine x = out sine y :=
    ok (sine, y) (sine, x) (Prod.ext rfl (Prod.ext
      ((same x hx).trans (same y hy).symm) (Prod.ext a b)))
  rw [ref x hx, ref y hy] at eq
  exact inj eq

/-- Any added function may use the marker on a subset of the class.
It must agree with the reference off the marker and have the stated
response to the tag on the marker. -/
theorem Enough.correct (ok : Enough v s)
    (marker : R) (encode : Tag → R)
    (on_marker : ∀ f x, main f x = marker →
      Exceptional x ∧ out f x = encode (wanted x))
    (off_marker : ∀ f x, main f x ≠ marker → out f x = main f x) :
    Correct main out v s := by
  rintro ⟨f, x⟩ ⟨g, y⟩ same
  change (g, main g y, v y, s y) = (f, main f x, v x, s x) at same
  obtain ⟨rfl, pair⟩ := Prod.mk.inj same
  obtain ⟨h, body⟩ := Prod.mk.inj pair
  obtain ⟨a, b⟩ := Prod.mk.inj body
  change out g y = out g x
  by_cases mark : main g x = marker
  · obtain ⟨hy, ey⟩ := on_marker _ _ (h.trans mark)
    obtain ⟨hx, ex⟩ := on_marker _ _ mark
    rw [ey, ex, ok y x hy hx a b]
  · rw [off_marker g x mark, off_marker g y (by rwa [h]), h]

end Relation

theorem Enough.inj (ok : Enough v s) :
    Function.Injective (fun t => (v (quiet t), s (quiet t))) := by
  intro a b eq
  obtain ⟨h, g⟩ := Prod.mk.inj eq
  simpa using ok _ _ (quiet_exceptional a) (quiet_exceptional b) h g

/-- If quiet inputs exhaust the entire product alphabet, every
exceptional input must use the pair of its quiet representative. -/
theorem Enough.saturated [Fintype V] [Fintype M] (ok : Enough v s)
    (full : card V * card M ≤ 2^23) {x : Word} (hx : Exceptional x) :
    v x = v (quiet (wanted x)) ∧ s x = s (quiet (wanted x)) := by
  have onto : Function.Surjective (fun t => (v (quiet t), s (quiet t))) := by
    by_contra h
    have lt := Fintype.card_lt_of_injective_not_surjective _ ok.inj h
    rw [tag_card, Fintype.card_prod] at lt
    exact Nat.not_lt_of_le full lt
  obtain ⟨t, eq⟩ := onto (v x, s x)
  obtain ⟨a, b⟩ := Prod.mk.inj eq
  have same := ok _ _ (quiet_exceptional t) hx a b
  rw [wanted_quiet] at same
  rw [← same]
  exact ⟨a.symm, b.symm⟩

def posInf : Word := (false, 255, false, 0)
def signaling : Word := (false, 255, false, 1)

/-- The quiet bit must be invisible to each linear component of a
saturated encoding. Compare a signaling NaN with its quiet image. -/
private theorem invisible (lin : LinearView v)
    (signal : v signaling = v (quiet (wanted signaling))) :
    v posInf = v (quiet canonical) :=
  lin _ _ _ _ (by decide : diff signaling (quiet (wanted signaling)) =
    diff posInf (quiet canonical)) signal

/-- No pair of linear maps achieves 23 bits. The lost quiet bit
changes the required sign at +infinity. -/
theorem nonlinear [Fintype V] [Fintype M] (ok : Enough v s)
    (pub : LinearView v) (priv : LinearView s) :
    2^23 < card V * card M := by
  by_contra h
  have signal := ok.saturated (Nat.le_of_not_lt h) (x := signaling) rfl
  have eq := ok posInf (quiet canonical) rfl rfl
    (invisible pub signal.1) (invisible priv signal.2)
  exact (by decide : wanted posInf ≠ wanted (quiet canonical)) eq

/-- At this public byte, +infinity and its required quiet representative
are in different batches. This rules out 15 private bits even if the
encoder can be nonlinear. -/
theorem batch_lower [Fintype M] (ok : Enough batch s) : 32769 ≤ card M := by
  by_contra small
  have full : card (BitVec 8) * card M ≤ 2^23 := by
    rw [bits_card]
    omega
  have pair := ok.saturated full (x := posInf) rfl
  exact (by decide : batch posInf ≠ batch (quiet (wanted posInf))) pair.1

theorem batch_upper : Enough batch short := by
  intro x y _ _ a b
  have same := NaNMessage.batch_upper y x (Prod.ext a b)
  unfold tag at same
  unfold short at b
  unfold wanted
  split <;> split <;> simp_all

/-- Change a single word in the raw encoder. The negative infinity
tag already has the required sign. All ordinary words pass through. -/
def corrected (x : Word) : Tag :=
  if x = posInf then (true, 0) else raw x

theorem corrected_eq {x : Word} (hx : Exceptional x) :
    corrected x = wanted x := by
  rcases x with ⟨s, e, q, p⟩
  change e = 255 at hx
  subst e
  cases s <;> cases q <;> by_cases h : p = 0 <;>
    simp [corrected, wanted, nan, raw, posInf, h]

/-- For public widths through 22, choose low payload bits and put
the remaining high bits of the corrected tag in the private message. -/
def high (k : Nat) (x : Word) : BitVec (23-k) :=
  (pack (corrected x)).extractLsb' k (23-k)

private theorem observed {k : Nat} (small : k ≤ 22) {x : Word} (hx : Exceptional x) :
    (pack (wanted x)).setWidth k = reveal k x := by
  unfold wanted reveal
  split
  · rfl
  rename_i h
  simp [nan, show x.2.1 = 255 from hx] at h
  have hz : x.2.2.2 = 0 := h.2
  rw [← BitVec.setWidth_setWidth_of_le _ small,
      ← BitVec.setWidth_setWidth_of_le (pack (raw x)) small]
  simp only [pack, BitVec.setWidth_append_eq_right, raw, hz]

theorem low_upper {k : Nat} (small : k ≤ 22) :
    Enough (reveal k) (high k) := by
  intro x y hx hy a b
  unfold high at b
  rw [corrected_eq hx, corrected_eq hy] at b
  apply pack_injective
  exact parts (by rw [observed small hx, observed small hy, a]) b

theorem low_byte :
    (∀ {A B : Type} [Fintype A] [Fintype B] (view : Word → A) (send : Word → B),
      card A = 256 → Enough view send → 32768 ≤ card B) ∧
    (card (BitVec (23-8)) = 32768 ∧ Enough (reveal 8) (high 8)) := by
  refine ⟨fun _ _ size ok => quiet_lower (k := 8) size ok.inj, ?_, low_upper (by decide)⟩
  rw [bits_card]
  decide

def qbit (x : Word) : Bool := x.2.2.1

private theorem both_linear (a : LinearView v) (b : LinearView s) :
    LinearView (fun x => (v x, s x)) := by
  intro w z x y eq same
  obtain ⟨p, q⟩ := Prod.mk.inj same
  exact Prod.ext (a _ _ _ _ eq p) (b _ _ _ _ eq q)

theorem raw_linear : LinearView raw := by
  intro a b x y eq same
  have h := congrArg raw eq
  simp only [raw, diff, Prod.mk.injEq] at h same ⊢
  rw [same.1, same.2] at h
  constructor
  · simpa using h.1.symm
  · simpa [BitVec.xor_eq_zero_iff] using h.2.symm

theorem qbit_linear : LinearView qbit := by
  intro a b x y eq same
  have h := congrArg qbit eq
  simp only [qbit, diff] at h same ⊢
  rw [same] at h
  simpa using h.symm

/-- Keeping the extra quiet bit attains 24 linear bits in total. -/
theorem raw_upper : Enough raw qbit := by
  intro x y hx hy a b
  obtain ⟨sign, payload⟩ := Prod.mk.inj a
  unfold qbit at b
  unfold Exceptional at hx hy
  simp only [wanted, nan, raw, hx, hy, sign, payload, b]

/-- Best cost over public linear views of the given width. A budget
of exactly 23 bits leaves a flag to pay even with an unrestricted message. -/
def minimum (k : Nat) := if k = 23 then 2 else 2^(23-k)

theorem lower [Fintype V] [Fintype M] {k : Nat}
    (size : card V = 2^k) (lin : LinearView v) (ok : Enough v s) :
    minimum k ≤ card M := by
  unfold minimum
  split
  · rename_i eq
    subst k
    by_contra small
    have sub : Subsingleton M := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have lt := nonlinear ok lin (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    rw [size] at lt
    omega
  · exact quiet_lower size ok.inj

theorem attainable (k : Nat) :
    ∃ (A B : Type) (a : Fintype A) (b : Fintype B) (v : Word → A) (s : Word → B),
      @card A a = 2^k ∧ @card B b = minimum k ∧ LinearView v ∧ Enough v s := by
  by_cases small : k ≤ 22
  · refine ⟨BitVec k, BitVec (23-k), inferInstance, inferInstance, reveal k, high k,
      bits_card k, ?_, reveal_linear k, low_upper small⟩
    simp [minimum, bits_card, show k ≠ 23 by omega]
  by_cases eq : k = 23
  · subst k
    exact ⟨Tag, Bool, inferInstance, inferInstance, raw, qbit, tag_card,
      Fintype.card_bool, raw_linear, raw_upper⟩
  let zero := fun (_ : Word) => (0 : BitVec (k-24))
  have lin : LinearView zero := fun _ _ _ _ _ _ => rfl
  refine ⟨Tag × Bool × BitVec (k-24), Unit, inferInstance, inferInstance,
    fun x => (raw x, qbit x, zero x), fun _ => (), ?_, ?_,
    both_linear raw_linear (both_linear qbit_linear lin), ?_⟩
  · rw [Fintype.card_prod, tag_card, Fintype.card_prod, Fintype.card_bool, bits_card,
        ← Nat.mul_assoc, show 2^23 * 2 = 2^24 by decide, ← Nat.pow_add]
    rw [Nat.add_sub_of_le (by omega : 24 ≤ k)]
  · simp [minimum, eq, Nat.sub_eq_zero_of_le (by omega : 23 ≤ k)]
  · intro x y hx hy same _
    obtain ⟨a, q⟩ := Prod.mk.inj same
    exact raw_upper x y hx hy a (Prod.mk.inj q).1

end AsIfReal.NaNMessage.Joint
