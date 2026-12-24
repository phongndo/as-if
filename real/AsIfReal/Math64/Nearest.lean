import AsIf.Math64.C
import AsIfReal.Nearest

/-!
Correct rounding of a real number to any binary interchange format, ties to even, with gradual
underflow and overflow to infinity. Words appear as natural numbers here: the code of a word is its
encoding, and the codes below `f.inf` are the finite magnitudes in increasing order.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid

set_option exponentiation.threshold 2200

/-- The number that the code `i` stands for. The code `f.inf` stands for the power of two that
follows the largest finite number. -/
noncomputable def point (f : Format) (i : ℕ) : ℝ := (value f.n i : ℝ) / 2^f.q

/-- The midpoint between the codes `i` and `i+1`. -/
noncomputable def cut (f : Format) (i : ℕ) : ℝ := (value f.n i + value f.n (i+1) : ℕ) / 2^(f.q+1)

/-- **IEEE-754 rounding to nearest, ties to even**, for a real `v ≥ 0` and a code `m` without a
sign bit. A code `i` is below the result when `v` is above the midpoint that follows `i`, or equal
to it when `i` is odd. `f.inf` is infinity. Every `v < 0` gives the code 0, so a statement with
`Nearest` alone should be about a number from 0 on. -/
def Nearest (f : Format) (v : ℝ) (m : ℕ) : Prop := m ≤ f.inf ∧
  ∀ i < f.inf, i < m ↔ cut f i < v ∨ (cut f i = v ∧ i % 2 = 1)

/-- Correct rounding of a nonzero real number of either sign. The result carries the sign of
`v`, also when it underflows to zero. Zero results of `v = 0` are stated separately. -/
def Rounds (f : Format) (v : ℝ) (y : ℕ) : Prop :=
  (0 < v ∧ Nearest f v y) ∨ (v < 0 ∧ f.sign ≤ y ∧ Nearest f (-v) (y - f.sign))

variable {f : Format} {v w : ℝ} {i j m k : ℕ}

theorem two_pow_pos (n : ℕ) : (0:ℝ) < 2^n := by positivity

theorem point_lt (h : i < j) : point f i < point f j := by
  unfold point
  have : (value f.n i : ℝ) < value f.n j := by exact_mod_cast increasing f.nt h
  gcongr

theorem point_le (h : i ≤ j) : point f i ≤ point f j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  exacts [le_rfl, (point_lt h).le]

theorem point_zero : point f 0 = 0 := by simp [point, value]

theorem point_nonneg (i : ℕ) : 0 ≤ point f i := by unfold point; positivity

theorem cut_eq (i : ℕ) : cut f i = (point f i + point f (i+1))/2 := by
  unfold cut point
  rw [pow_succ]
  push_cast
  field_simp

theorem point_lt_cut (i : ℕ) : point f i < cut f i := by
  rw [cut_eq]; linarith [point_lt (f := f) (Nat.lt_succ_self i)]

theorem cut_lt_point (h : i < j) : cut f i < point f j := by
  have := point_le (f := f) (Nat.succ_le_of_lt h)
  rw [cut_eq]
  linarith [point_lt (f := f) (Nat.lt_succ_self i), this]

theorem cut_lt (h : i < j) : cut f i < cut f j := (cut_lt_point h).trans (point_lt_cut j)

theorem cut_le (h : i ≤ j) : cut f i ≤ cut f j := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  exacts [le_rfl, (cut_lt h).le]

theorem cut_pos (i : ℕ) : 0 < cut f i := (point_nonneg i).trans_lt (point_lt_cut i)

/-- The definition selects one code. -/
theorem Nearest.unique (hm : Nearest f v m) (hk : Nearest f v k) : m = k := by
  rcases Nat.lt_trichotomy m k with h | h | h
  · have h1 := (hk.2 m (by have := hk.1; omega)).mp h
    exact absurd ((hm.2 m (by have := hk.1; omega)).mpr h1) (Nat.lt_irrefl _)
  · exact h
  · have h1 := (hm.2 k (by have := hm.1; omega)).mp h
    exact absurd ((hk.2 k (by have := hm.1; omega)).mpr h1) (Nat.lt_irrefl _)

/-- Rounding is monotone. -/
theorem Nearest.mono (hm : Nearest f v m) (hk : Nearest f w k) (le : v ≤ w) : m ≤ k := by
  by_contra h
  have lt : k < m := by omega
  have i := hm.1
  have a := (hm.2 k (by omega)).mp lt
  refine Nat.lt_irrefl k ((hk.2 k (by omega)).mpr ?_)
  rcases a with a | ⟨a, o⟩
  · exact .inl (a.trans_le le)
  · rcases (a.le.trans le).lt_or_eq with c | c
    exacts [.inl c, .inr ⟨c, o⟩]

/-- **The rounding test.** If both ends of an interval round to the same code, then so does every
number in the interval. -/
theorem Nearest.between {a b : ℝ} (ha : Nearest f a m) (hb : Nearest f b m) (av : a ≤ v)
    (vb : v ≤ b) : Nearest f v m := by
  refine ⟨ha.1, fun i hi => ⟨fun lt => ?_, fun c => ?_⟩⟩
  · rcases (ha.2 i hi).mp lt with c | ⟨c, o⟩
    · exact .inl (c.trans_le av)
    · rcases (c.le.trans av).lt_or_eq with d | d
      exacts [.inl d, .inr ⟨d, o⟩]
  · refine (hb.2 i hi).mpr ?_
    rcases c with c | ⟨c, o⟩
    · exact .inl (c.trans_le vb)
    · rcases (c.le.trans vb).lt_or_eq with d | d
      exacts [.inl d, .inr ⟨d, o⟩]

/-- Rounding of a number between two adjacent codes, by its side of their midpoint. -/
theorem nearest_of_side (hi : i < f.inf) (lo : point f i ≤ v) (hv : v ≤ point f (i+1)) :
    (cut f i < v → Nearest f v (i+1)) ∧ (v < cut f i → Nearest f v i) ∧
      (cut f i = v → Nearest f v (i + i%2)) := by
  have low {j : ℕ} (h : j < i) : cut f j < v := (cut_lt_point h).trans_le lo
  have high {j : ℕ} (h : i < j) : v < cut f j := hv.trans_lt ((point_le h).trans_lt (point_lt_cut j))
  refine ⟨fun c => ⟨hi, fun j _ => ?_⟩, fun c => ⟨hi.le, fun j _ => ?_⟩, fun c => ⟨by omega, fun j _ => ?_⟩⟩ <;>
    rcases Nat.lt_trichotomy j i with lt | rfl | gt
  · exact ⟨fun _ => .inl (low lt), fun _ => by omega⟩
  · exact ⟨fun _ => .inl c, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun h => by rcases h with h | h <;> linarith [high gt, h]⟩
  · exact ⟨fun _ => .inl (low lt), fun _ => lt⟩
  · exact ⟨fun h => absurd h (Nat.lt_irrefl _), fun h => by rcases h with h | h <;> linarith [h]⟩
  · exact ⟨fun _ => by omega, fun h => by rcases h with h | h <;> linarith [high gt, h]⟩
  · exact ⟨fun _ => .inl (low lt), fun _ => by omega⟩
  · exact ⟨fun h => .inr ⟨c, by omega⟩, fun h => by
      rcases h with h | h
      · linarith
      · omega⟩
  · exact ⟨fun _ => by omega, fun h => by rcases h with h | h <;> linarith [high gt, h]⟩

/-- A finite result is at least as close to `v` as every other finite code. -/
theorem Nearest.closest (h : Nearest f v m) (fm : m < f.inf) (_hi : i < f.inf) :
    |v - point f m| ≤ |v - point f i| := by
  rcases Nat.lt_trichotomy i m with lt | rfl | gt
  · have c := (h.2 (m-1) (by omega)).mp (by omega)
    have c : cut f (m-1) ≤ v := by rcases c with c | c; exacts [c.le, c.1.le]
    rw [cut_eq, show m-1+1 = m by omega] at c
    have m1 := point_le (f := f) (show i ≤ m-1 by omega)
    have m2 := point_le (f := f) (show m-1 ≤ m by omega)
    rw [abs_le]
    constructor <;> cases abs_cases (v - point f i) <;> linarith
  · exact le_refl _
  · have c := mt (h.2 m fm).mpr (Nat.lt_irrefl _)
    have c : v ≤ cut f m := by
      by_contra n
      exact c (.inl (not_le.mp n))
    rw [cut_eq] at c
    have m1 := point_le (f := f) (show m+1 ≤ i by omega)
    have m2 := point_le (f := f) (show m ≤ m+1 by omega)
    rw [abs_le]
    constructor <;> cases abs_cases (v - point f i) <;> linarith

/-- The integer rounding of the project is the rounding of the real quotient. -/
theorem nearest_round (f : Format) {d : ℕ} (hd : 0 < d) (z : ℕ) :
    Nearest f ((z:ℝ)/(d*2^f.q)) (round f d z) := by
  obtain ⟨b, c⟩ := round_correct f hd z
  refine ⟨b, fun i hi => (c i hi).trans ?_⟩
  have p : (0:ℝ) < d*2^f.q := by have : (0:ℝ) < d := by exact_mod_cast hd
                                 positivity
  have e : cut f i = ((d*value f.n i + d*value f.n (i+1) : ℕ) : ℝ)/2/(d*2^f.q) := by
    have : (0:ℝ) < d := by exact_mod_cast hd
    unfold cut
    push_cast
    rw [pow_succ]
    field_simp
  rw [e, div_lt_div_iff_of_pos_right p, div_left_inj₀ p.ne', div_lt_iff₀ (by norm_num),
    div_eq_iff (by norm_num)]
  unfold Above
  have a : ((d*value f.n i + d*value f.n (i+1) : ℕ) : ℝ) < z*2 ↔
      d*value f.n i + d*value f.n (i+1) < 2*z := by
    rw [Nat.mul_comm 2 z, ← Nat.cast_lt (α := ℝ)]; push_cast; rfl
  have b : ((d*value f.n i + d*value f.n (i+1) : ℕ) : ℝ) = z*2 ↔
      d*value f.n i + d*value f.n (i+1) = 2*z := by
    rw [Nat.mul_comm 2 z, ← Nat.cast_inj (R := ℝ)]; push_cast; rfl
  rw [a, b]

/-- Every real number has a rounding. Below 0 it is the code 0, which means nothing. -/
theorem exists_nearest (f : Format) (v : ℝ) : ∃ m, Nearest f v m := by
  classical
  let p (m : ℕ) : Prop := m = f.inf ∨ ¬(cut f m < v ∨ (cut f m = v ∧ m % 2 = 1))
  have ex : ∃ m, p m := ⟨f.inf, .inl rfl⟩
  have spec := Nat.find_spec ex
  have least : Nat.find ex ≤ f.inf := Nat.find_min' ex (.inl rfl)
  refine ⟨Nat.find ex, least, fun i hi => ⟨fun lt => ?_, fun c => ?_⟩⟩
  · have := Nat.find_min ex lt
    exact not_not.mp (not_or.mp this).2
  · by_contra n
    have le : Nat.find ex ≤ i := by omega
    rcases spec with e | e
    · omega
    · apply e
      rcases Nat.eq_or_lt_of_le le with e | lt
      · rwa [e]
      · left
        have := cut_lt (f := f) lt
        rcases c with c | c <;> linarith [c]

/-! The two formats of this directory, on words. -/

/-- The value of a finite binary64 word. -/
noncomputable def real64 (w : BitVec 64) : ℝ := (Float64.val w : ℝ) / 2^1074

abbrev Nearest64 (v : ℝ) (y : BitVec 64) : Prop := Nearest .binary64 v y.toNat
abbrev Rounds64 (v : ℝ) (y : BitVec 64) : Prop := Rounds .binary64 v y.toNat
abbrev Nearest32 (v : ℝ) (y : BitVec 32) : Prop := Nearest .binary32 v y.toNat
abbrev Rounds32 (v : ℝ) (y : BitVec 32) : Prop := Rounds .binary32 v y.toNat

/-- The definition for binary32 is the one that the 100 functions of one argument use. -/
theorem nearest32_iff {v : ℝ} {y : BitVec 32} : Nearest32 v y ↔ AsIfReal.Nearest v y := by
  have e : ∀ i, cut .binary32 i = AsIfReal.cut i := fun i => rfl
  unfold Nearest32 Nearest AsIfReal.Nearest
  simp only [e]
  rfl

theorem rounds32_iff {v : ℝ} {y : BitVec 32} : Rounds32 v y ↔ AsIfReal.Rounds v y := by
  have h : ∀ y : BitVec 32, 2^31 ≤ y.toNat → (y &&& 0x7fffffff#32).toNat = y.toNat - 2^31 := by
    intro y hy
    have := y.isLt
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2^31-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  unfold Rounds32 Rounds AsIfReal.Rounds
  constructor <;> rintro (⟨p, n⟩ | ⟨p, s, n⟩)
  · exact .inl ⟨p, nearest32_iff.mp n⟩
  · exact .inr ⟨p, s, nearest32_iff.mp (by unfold Nearest32; rw [h y s]; exact n)⟩
  · exact .inl ⟨p, nearest32_iff.mpr n⟩
  · refine .inr ⟨p, s, ?_⟩
    have := nearest32_iff.mpr n
    unfold Nearest32 at this
    rwa [h y s] at this

/-- One nonzero real number has one rounding. -/
theorem Rounds.unique {y z : ℕ} (hy : Rounds f v y) (hz : Rounds f v z) : y = z := by
  rcases hy with ⟨p, n⟩ | ⟨p, s, n⟩ <;> rcases hz with ⟨q, m⟩ | ⟨q, t, m⟩
  · exact n.unique m
  · linarith
  · linarith
  · have := n.unique m; omega

theorem real64_pos {w : BitVec 64} (h : w.toNat < 2^63) : real64 w = point .binary64 w.toNat := by
  unfold real64 point Float64.val EFT.signedVal
  have s : Format.binary64.sign = 2^63 := rfl
  rw [s, ite_eq_right (by omega), Nat.mod_eq_of_lt h]
  push_cast
  rfl

end AsIfReal.Math64
