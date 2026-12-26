import AsIfReal.NaNFiber

/-!
Sharp costs for parity views with a packet budget. Until the last two
input bits are revealed, a public class can hide both an ordinary word
and a NaN. With one bit missing it can be better to hide only a sign.
-/

namespace AsIfReal.NaNMessage.Packet

open AsIfReal.SparseCode
open Fintype (card)
open Joint (Exceptional wanted)

attribute [local instance] wordFintype

variable {F R V M α : Type} {n r k : Nat}
  {dev host : F → Word → R} {v : Word → V} {s : Input n r → M}

def sign : Word := (true, 0, false, 0)

theorem nonzero {x y : Word} (ne : x ≠ y) :
    diff x y ≠ (false, 0, false, 0) := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨w, z, u, t⟩
  simp [diff, BitVec.xor_eq_zero_iff] at ne ⊢
  exact ne

/-- A difference other than a sign flip can hide the location of
a NaN. The non-NaN is negative and nonzero, even if the exponent part
of the difference flips every bit. -/
private theorem cross (d : Word) (nz : d ≠ (false,0,false,0)) (ne : d ≠ sign) :
    ∃ x y, diff x y = d ∧ nan x = false ∧ nan y = true ∧ Fiber x ∧
      (tag x ≠ tag y ∨ Exceptional x) := by
  rcases d with ⟨u,e,q,p⟩
  by_cases he : e = 0
  · subst e
    have diffBit : q = true ∨ p ≠ 0 := by
      cases u <;> cases q <;> simp_all [sign]
    refine ⟨negInf, (!u,255,q,p), ?_, rfl, ?_, inf_fiber, Or.inr rfl⟩
    · simp [diff, negInf]
    · simpa [nan] using diffBit
  obtain ⟨a,nza,other⟩ : ∃ a : BitVec 22, a ≠ 0#22 ∧ a ≠ p := by
    by_cases h : p = 1
    · exact ⟨2, by decide, by rw [h]; decide⟩
    exact ⟨1, by decide, Ne.symm h⟩
  have exp : 255#8 ^^^ e ≠ 255#8 := by
    intro eq
    apply he
    exact (BitVec.xor_right_inj (255 : BitVec 8)).mp (by simpa using eq)
  refine ⟨(true,255 ^^^ e,!q,a ^^^ p), quiet (!u,a), ?_, ?_, ?_, ?_, Or.inl ?_⟩
  · simp [diff, quiet]
    rw [BitVec.xor_comm (255#8 ^^^ e) (255#8), BitVec.xor_comm (a ^^^ p) a]
    simp [← BitVec.xor_assoc]
  · simp [nan, exp]
  · simp [nan, quiet]
  · exact Or.inr ⟨rfl, by simp [other]⟩
  · simp [tag, quiet, nan, raw, canonical, exp, Ne.symm nza]

/-- Keep only the choice of which positions get the second argument. -/
private def select (x y : Word) : Option Unit → Word
  | none => x
  | some _ => y

private theorem place (x y : Word) (hx : nan x = false) (hy : nan y = true)
    (p : Pattern Unit n r) : weight (profile ∘ (select x y ∘ p.val)) ≤ r := by
  refine (weight_eq (y := p.val) ?_).trans_le p.property
  intro i
  cases h : p.val i <;> simp [h, select, hx, hy]

theorem hidden_positions [Fintype M] (probes : Probes dev host) (ok : Valid dev host v s)
    (lin : LinearView v) {a b : Word} (same : v a = v b) (ne : a ≠ b)
    (other : diff a b ≠ sign) : sparse 1 n r ≤ card M := by
  obtain ⟨x,y,xy,hx,hy,fx,sep⟩ := cross _ (nonzero ne) other
  have label : v x = v y := lin _ _ _ _ xy.symm same
  let f (p : Pattern Unit n r) : Input n r :=
    ⟨select x y ∘ p.val, place x y hx hy p⟩
  have all (u : Option Unit) : v (select x y u) = v x := by
    cases u
    · rfl
    · exact label.symm
  have fiber (u : Option Unit) : Fiber (select x y u) := by
    cases u
    · exact fx
    · exact Or.inl hy
  have inj : Function.Injective (s ∘ f) := by
    intro p q sent
    have pub : v ∘ (f p).val = v ∘ (f q).val :=
      funext fun i => (all _).trans (all _).symm
    have log := ok.test Fiber probes.log tag probes.log_fixed probes.log_tag
      (x := f p) (y := f q) (fun i => fiber _) (fun i => fiber _) pub sent
    apply Subtype.ext
    funext i
    rcases sep with hard | exceptional
    · have h : tag (select x y (p.val i)) = tag (select x y (q.val i)) := log i
      cases hp : p.val i <;> cases hq : q.val i <;> simp [hp,hq,select,hard,Ne.symm hard] at h ⊢
    · have special (u : Option Unit) : Exceptional (select x y u) := by
        cases u
        · exact exceptional
        · simp [nan] at hy
          exact hy.1
      have sine := ok.test Exceptional probes.sine wanted probes.sine_fixed probes.sine_tag
        (x := f p) (y := f q) (fun j => special _) (fun j => special _) pub sent i
      have h : nan (select x y (p.val i)) = nan (select x y (q.val i)) := by
        simpa [f] using congrArg Option.isSome (separate (log i) sine)
      cases hp : p.val i <;> cases hq : q.val i <;> simp [hp,hq,select,hx,hy] at h ⊢
  have := Fintype.card_le_of_injective _ inj
  rwa [pattern_card, Fintype.card_unit] at this

/-- Fewer than 31 public bits force a collision between two negative
arguments, which cannot be explained by a sign flip. -/
theorem medium_lower [Fintype V] [Fintype M] (probes : Probes dev host)
    (ok : Valid dev host v s) (size : card V < 2^31) (lin : LinearView v) :
    sparse 1 n r ≤ card M := by
  let f : BitVec 8 × Bool × BitVec 22 → V := fun t => v (true,t)
  have bad : ¬Function.Injective f := by
    intro inj
    have bound := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, bits_card, bits_card] at bound
    exact Nat.not_le_of_lt size bound
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp bad
  exact hidden_positions probes ok lin (a := (true,a)) (b := (true,b)) e
    (fun h => ne (Prod.mk.inj h).2) (by simp [diff,sign])

/-- The receiver knows the mask of exceptions. Its only missing
information in each occupied position is one Boolean. -/
def mask : Option Bool → Option Unit := Option.map (fun _ => ())

private theorem occupied : card (Bucket mask (some ())) = 2 := by
  let e : Bucket mask (some ()) ≃ Bool :=
    ⟨Subtype.val, fun b => ⟨b, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_bool]

private theorem empty : card (Bucket mask (mask none)) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨by rintro ⟨a,h⟩; cases h⟩

private theorem no_tags (n r : Nat) : sparse 0 n r = 1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r => rw [sparse, Nat.zero_mul, Nat.add_zero, ih]

theorem sign_cost [Fintype M] :
    (∃ send : Pattern Bool n r → M, Lossless mask send) ↔ 2^min n r ≤ card M := by
  rw [lossless_iff]
  constructor
  · intro h
    obtain ⟨y, eq⟩ := count_mixed mask r (min n r) (some ()) (by decide)
      (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have bound := h y
    rwa [eq, occupied, empty, no_tags, Nat.mul_one] at bound
  intro bound y
  rw [count_eq, empty, no_tags, Nat.mul_one]
  split
  · rename_i fit
    have cap (u : Option Unit) (ne : mask none ≠ u) : card (Bucket mask u) ≤ 2 := by
      rcases u with _ | ⟨⟩
      · exact (ne rfl).elim
      · exact Nat.le_of_eq occupied
    exact (choices_le mask cap y).trans ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_min.mpr ⟨forced_le _ _,fit⟩)).trans bound)
  exact Nat.zero_le _

private theorem sparse_bound (n r : Nat) : 2^min n r ≤ sparse 1 n r := by
  induction n generalizing r with
  | zero => simp [sparse]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [sparse, Nat.one_mul, Nat.succ_min_succ, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (show min n r ≤ min n (r+1) by omega)).trans (ih _)) (ih _)

/-- Hiding a position is strictly more expensive than hiding a sign
whenever at least one but fewer than all positions can be NaNs. -/
theorem sparse_strict (some : 0 < r) (few : r < n) : 2^r < sparse 1 n r := by
  cases n with
  | zero => omega
  | succ n =>
    cases r with
    | zero => omega
    | succ r =>
      rw [sparse, Nat.one_mul, Nat.pow_succ, Nat.mul_two]
      have right := sparse_bound n r
      rw [Nat.min_eq_right (by omega : r ≤ n)] at right
      have left := sparse_bound n (r+1)
      rw [Nat.min_eq_right (by omega : r+1 ≤ n), Nat.pow_succ, Nat.mul_two] at left
      have := Nat.two_pow_pos r
      omega

private def signedTags : Samples Bool :=
  ⟨fun b => quiet (b,0), by simp [nan,quiet], fun _ _ h => (Prod.mk.inj h).1⟩

theorem last_lower [Fintype V] [Fintype M] (probes : Probes dev host)
    (ok : Valid dev host v s) (size : card V < 2^32) (lin : LinearView v) :
    2^min n r ≤ card M := by
  have bad : ¬Function.Injective v := by
    intro inj
    have bound := Fintype.card_le_of_injective v inj
    rw [word_card] at bound
    exact Nat.not_le_of_lt size bound
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp bad
  by_cases d : diff a b = sign
  · have same : v (quiet (false,0)) = v (quiet (true,0)) := lin _ _ _ _ d e
    let pub : Option Unit → V := fun t => if t.isSome then v (quiet (false,0)) else v negInf
    have rewrite (x : Option Bool) : v (signedTags.rep x) = pub (mask x) := by
      rcases x with _ | (_ | _)
      · rfl
      · rfl
      · exact same.symm
    apply (sign_cost (n := n) (r := r)).mp
    refine ⟨s ∘ signedTags.inputs, ?_⟩
    intro x y h
    obtain ⟨labels, sent⟩ := Prod.mk.inj h
    exact signedTags.lossless probes ok x y (Prod.ext
      (funext fun i => (rewrite _).trans
        ((congrArg pub (congrFun labels i)).trans (rewrite _).symm)) sent)
  exact (sparse_bound n r).trans (hidden_positions probes ok lin e ne d)

theorem only_sign [Fintype M] (probes : Probes dev host) (ok : Valid dev host v s)
    (lin : LinearView v) (pos : 0 < r) (few : r < n) (optimal : card M ≤ 2^r)
    {a b : Word} (same : v a = v b) (ne : a ≠ b) : diff a b = sign := by
  by_contra h
  exact Nat.not_le_of_lt (sparse_strict pos few)
    ((hidden_positions probes ok lin same ne h).trans optimal)

end AsIfReal.NaNMessage.Packet
