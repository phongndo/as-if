import AsIf.Machine.Float
import AsIf.Machine.RangeOps

/-!
The low word of `asif_m64_fast_two_sum` is `b - (s - a)` in the source and `b + (a - s)` in both
programs. The two are equal unless `b` is `-0`: for `a = s` the first is then `-0` and the second
`+0`.
A compiler may do this for a `b` that cannot be `-0`, and the theorems here say the same.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range Grid Format Fused

set_option exponentiation.threshold 4000

/-- The word of a result. -/
def word (e : Exact) : W64 := BitVec.ofNat 64 (write Float64.F .nearest 0x7ff8000000000000 e)

/-- A result whose word is not negative. -/
def Plus : Exact → Prop
  | .nan => True
  | .infinity s => s = false
  | .finite v z => negative v z = false

def minus0 : W64 := 0x8000000000000000#64

/-- The code without the sign. -/
theorem word_finite (v : Int) (z : Bool) : ∃ m : Nat, m ≤ 0x7ff0000000000000 ∧
    m = round Float64.F (2^1074) v.natAbs ∧
      (word (.finite v z)).toNat = if negative v z then 2^63 + m else m := by
  have hm : round Float64.F (2^1074) v.natAbs ≤ 0x7ff0000000000000 :=
    (round_correct Float64.F (Nat.pow_pos (by decide)) _).1
  refine ⟨_, hm, rfl, ?_⟩
  show (if negative v z = true then 2^63 + _ else _) % 2^64 = _
  change (if negative v z = true then 2^63 + round Float64.F (2^1074) v.natAbs else
    round Float64.F (2^1074) v.natAbs) % 2^64 = _
  split <;> omega

theorem word_plus {e : Exact} (h : Plus e) : (word e).toNat < 2^63 := by
  cases e with
  | nan => decide +kernel
  | infinity s => cases h; decide +kernel
  | finite v z =>
    obtain ⟨m, hm, -, e⟩ := word_finite v z
    rw [e, show negative v z = false from h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

theorem see_plus {a : W64} (h : a.toNat < 2^63) : Plus (see a) := by
  have s : decide (Float64.F.sign ≤ a.toNat) = false := decide_eq_false (by
    change ¬ 2^63 ≤ a.toNat; omega)
  unfold see Fused.read
  dsimp only
  rw [s]
  split
  · trivial
  · split
    · rfl
    · show negative _ false = false
      unfold negative
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.or_false,
        decide_eq_false_iff_not]
      omega

/-- A product of two words that are not negative. -/
theorem dmul_plus {a b : W64} (ha : a.toNat < 2^63) (hb : b.toNat < 2^63) :
    (dmul a b).toNat < 2^63 := by
  have pa := see_plus ha
  have pb := see_plus hb
  refine word_plus (e := (see a).mul (see b)) ?_
  revert pa pb
  generalize see a = x
  generalize see b = y
  intro pa pb
  have nonneg {v : Int} {z : Bool} (h : negative v z = false) : 0 ≤ v := by
    unfold negative at h
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    omega
  cases x with
  | nan => cases y <;> trivial
  | infinity s =>
    cases pa
    cases y with
    | nan => trivial
    | infinity t => cases pb; rfl
    | finite v z =>
      show Plus (if v = 0 then .nan else .infinity (false ^^ negative v z))
      split
      · trivial
      · exact (congrArg (false ^^ ·) pb).trans rfl
  | finite u w =>
    cases y with
    | nan => trivial
    | infinity t =>
      cases pb
      show Plus (if u = 0 then .nan else .infinity (false ^^ negative u w))
      split
      · trivial
      · exact (congrArg (false ^^ ·) pa).trans rfl
    | finite v z =>
      show negative (u * v) (negative u w ^^ negative v z) = false
      rw [show negative u w = false from pa, show negative v z = false from pb]
      have := Int.mul_nonneg (nonneg pa) (nonneg pb)
      unfold negative
      simp only [Bool.xor_self, Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
      omega

theorem u64d_plus (a : W64) : (u64d a).toNat < 2^63 := by
  refine word_plus (e := (Exact.finite ((a.toNat : Int) * 2^1074) false).scale Float64.F.q) ?_
  show negative _ false = false
  unfold negative
  have : (0:Int) ≤ (a.toNat : Int) * 2^1074 * ((2^Float64.F.q : Nat) : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt two1074))
      (Int.natCast_nonneg _)
  simp only [Bool.and_false, Bool.or_false, decide_eq_false_iff_not]
  omega

theorem ne_minus0 {a : W64} (h : a.toNat < 2^63) : a ≠ minus0 := by
  rintro rfl
  exact absurd h (by decide)

/-- Only `-0` is read as a negative zero. -/
theorem see_zero {b : W64} (h : b ≠ minus0) {z : Bool} (e : see b = .finite 0 z) : z = false := by
  cases z with
  | false => rfl
  | true =>
    exfalso
    apply h
    apply BitVec.eq_of_toNat_eq
    show b.toNat = 2^63
    have l := b.isLt
    unfold see Fused.read at e
    dsimp only at e
    split at e
    · cases e
    · split at e
      · cases e
      · obtain ⟨v, s⟩ := Exact.finite.inj e
        have s : 2^63 ≤ b.toNat := of_decide_eq_true s
        rw [decide_eq_true (show Float64.F.sign ≤ b.toNat from s)] at v
        simp only [↓reduceIte] at v
        by_cases m : b.toNat % 2^63 = 0
        · omega
        · exfalso
          have := mag_lt (i := 0) (j := b.toNat % 2^63) (by omega)
          rw [mag_eq, mag_eq] at this
          change (-((value Float64.F.n (b.toNat % 2^63) : Nat) : Int)) = 0 at v
          omega

theorem dadd_word (a b : W64) :
    dadd a b = word (((see a).add .nearest (see b)).scale Float64.F.q) := rfl

theorem pos1074 : (0:Int) < ((2^Float64.F.q : Nat) : Int) := by decide +kernel

/-- A sum with a number that is not `-0` is not `-0`. -/
theorem dadd_ne (a : W64) {b : W64} (hb : b ≠ minus0) : dadd a b ≠ minus0 := by
  have hz := @see_zero b hb
  rw [dadd_word]
  revert hz
  generalize see a = x
  generalize see b = y
  intro hz h
  have inf (s : Bool) : word (.infinity s) ≠ minus0 := by cases s <;> decide +kernel
  have nan : word .nan ≠ minus0 := by decide +kernel
  cases x with
  | nan => cases y <;> exact nan h
  | infinity s =>
    cases y with
    | nan => exact nan h
    | infinity t =>
      change word (Exact.scale _ (if s = t then .infinity s else .nan)) = _ at h
      split at h
      · exact inf _ h
      · exact nan h
    | finite v z => exact inf _ h
  | finite u w =>
    cases y with
    | nan => exact nan h
    | infinity t => exact inf _ h
    | finite v z =>
      change word (.finite ((u + v) * ((2^Float64.F.q : Nat) : Int))
        (negative u w && negative v z)) = _ at h
      obtain ⟨m, hm, em, e⟩ := word_finite ((u + v) * ((2^Float64.F.q : Nat) : Int))
        (negative u w && negative v z)
      rw [h, show minus0.toNat = 2^63 from rfl] at e
      by_cases c : u + v = 0
      · rw [c, Int.zero_mul] at e
        have n : negative 0 (negative u w && negative v z) = false := by
          unfold negative
          by_cases v0 : v = 0
          · subst v0; rw [hz rfl]; simp
          · by_cases p : v < 0
            · simp [show ¬ u < 0 by omega, show ¬ u = 0 by omega]
            · simp [p, v0]
        rw [n] at e
        simp only [Bool.false_eq_true, ↓reduceIte] at e
        omega
      · have : 1 ≤ m := by
          rw [em, Int.natAbs_mul, Int.natAbs_natCast]
          refine round_ge (Nat.pow_pos (by decide)) (by decide) ?_
          rw [show mag 1 = 1 by decide +kernel]
          exact Nat.mul_le_mul_right _ (by omega)
        split at e <;> omega

/-- The sign of a result that is no NaN. -/
theorem word_neg {e : Exact} (h : e ≠ .nan) : dneg (word e) = word e.neg := by
  cases e with
  | nan => exact absurd rfl h
  | infinity s => cases s <;> decide +kernel
  | finite v z =>
    obtain ⟨m, hm, em, e⟩ := word_finite v z
    obtain ⟨m', hm', em', e'⟩ := word_finite (-v) (!z)
    rw [Int.natAbs_neg, ← em] at em'
    subst em'
    obtain ⟨p, q⟩ := neg_parts (word (.finite v z))
    have l := (dneg (word (.finite v z))).isLt
    apply BitVec.eq_of_toNat_eq
    show _ = (word (.finite (-v) (!z))).toNat
    rw [e']
    rw [negative_neg]
    revert p q
    rw [e]
    cases negative v z <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- A sum with a zero of either sign. -/
theorem dadd_zero {b c d : W64} (hb : b ≠ minus0) (hc : c.toNat % 2^63 = 0)
    (hd : d.toNat % 2^63 = 0) :
    dadd b c = dadd b d := by
  have zero {c : W64} (h : c.toNat % 2^63 = 0) : ∃ z, see c = .finite 0 z := by
    have := c.isLt
    have : c = 0#64 ∨ c = minus0 := by
      by_cases s : c.toNat = 0
      · exact .inl (BitVec.eq_of_toNat_eq s)
      · exact .inr (BitVec.eq_of_toNat_eq (by show _ = 2^63; omega))
    rcases this with rfl | rfl
    · exact ⟨false, by decide +kernel⟩
    · exact ⟨true, by decide +kernel⟩
  obtain ⟨s, hc⟩ := zero hc
  obtain ⟨t, hd⟩ := zero hd
  have hz := @see_zero b hb
  rw [dadd_word, dadd_word, hc, hd]
  revert hz
  generalize see b = x
  intro hz
  cases x with
  | nan => rfl
  | infinity _ => rfl
  | finite v z =>
    obtain ⟨m, hm, em, e⟩ := word_finite ((v + 0) * ((2^Float64.F.q : Nat) : Int))
      (negative v z && negative 0 s)
    obtain ⟨m', hm', em', e'⟩ := word_finite ((v + 0) * ((2^Float64.F.q : Nat) : Int))
      (negative v z && negative 0 t)
    apply BitVec.eq_of_toNat_eq
    refine e.trans (Eq.trans ?_ e'.symm)
    rw [em, em']
    congr 2
    by_cases v0 : v = 0
    · subst v0; rw [hz rfl]; rfl
    · unfold negative
      have := pos1074
      have : (v + 0) * ((2^Float64.F.q : Nat) : Int) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
      rw [decide_eq_false this, Bool.false_and, Bool.false_and]

/-- **The low word of a sum in another order.** -/
theorem flip_sub {b : W64} (hb : b ≠ minus0) (s a : W64) :
    dsub b (dsub s a) = dadd b (dsub a s) := by
  show dadd b (dneg (dsub s a)) = _
  have es : dsub s a = word (((see s).add .nearest (see a).neg).scale Float64.F.q) := by
    rw [← see_neg]; rfl
  have ea : dsub a s = word (((see a).add .nearest (see s).neg).scale Float64.F.q) := by
    rw [← see_neg]; rfl
  have nan : dadd b (dneg (word .nan)) = dadd b (word .nan) := by
    rw [dadd_word, dadd_word, show see (dneg (word .nan)) = .nan by decide +kernel,
      show see (word .nan) = .nan by decide +kernel]
  rw [es, ea]
  generalize see s = x
  generalize see a = y
  cases x with
  | nan => cases y <;> exact nan
  | infinity p =>
    cases y with
    | nan => exact nan
    | infinity q => cases p <;> cases q <;> first | exact nan | exact congrArg _ (word_neg nofun)
    | finite v z => exact congrArg _ (word_neg nofun)
  | finite u w =>
    cases y with
    | nan => exact nan
    | infinity q =>
      refine congrArg _ (show dneg (word (.infinity (!q))) = word (.infinity q) from ?_)
      cases q <;> decide +kernel
    | finite v z =>
      show dadd b (dneg (word (.finite ((u + -v) * _) _))) =
        dadd b (word (.finite ((v + -u) * _) _))
      by_cases c : u = v
      · subst c
        have zero (t : Bool) : (word (.finite ((u + -u) * ((2^Float64.F.q : Nat) : Int)) t)).toNat %
            2^63 = 0 := by
          rw [Int.add_right_neg, Int.zero_mul]
          cases t <;> decide +kernel
        exact dadd_zero hb ((neg_parts _).1.trans (zero _)) (zero _)
      · rw [word_neg (e := .finite _ _) (fun h => nomatch h)]
        congr 1
        have := pos1074
        have n : (v + -u) * ((2^Float64.F.q : Nat) : Int) ≠ 0 :=
          Int.mul_ne_zero (by omega) (by omega)
        obtain ⟨m, hm, em, e⟩ := word_finite (-((u + -v) * ((2^Float64.F.q : Nat) : Int)))
          (!(negative u w && negative (-v) (!z)))
        obtain ⟨m', hm', em', e'⟩ := word_finite ((v + -u) * ((2^Float64.F.q : Nat) : Int))
          (negative v z && negative (-u) (!w))
        apply BitVec.eq_of_toNat_eq
        refine e.trans (Eq.trans ?_ e'.symm)
        rw [em, em', ← Int.neg_mul, show -(u + -v) = v + -u by omega]
        unfold negative
        rw [decide_eq_false n, Bool.false_and, Bool.false_and]

end AsIf.Machine.Math64.Trig
