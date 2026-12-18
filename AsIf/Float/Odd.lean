import AsIf.Float.Dyadic
import AsIf.Float.Round

/-!
Round to odd via directed rounding. If the lower endpoint has an odd
encoding take it, otherwise take the upper endpoint. An exact point is
unchanged. An inexact point cannot land on an even code. Thus the choice
preserves the trichotomy with respect to every even finite code, including
all midpoints of a sufficiently coarser binary format.
-/

namespace AsIf.Odd
open Grid AsIf.Dyadic

def pick (a b : Nat) := if a%2 = 1 then a else b

variable {f g : Format}

def lower (g : Format) (z : Nat) := down g.n g.q g.last z
def upper (g : Format) (z : Nat) := up g.n g.q g.last z
def odd (g : Format) (z : Nat) := pick (lower g z) (upper g z)

theorem neighbors (g : Format) (z : Nat) :
    lower g z ≤ upper g z ∧ upper g z ≤ lower g z + 1 := by
  have ⟨b, lo, next⟩ := down_maximal g.nt g.q g.last z
  have ⟨u, hi⟩ := up_correct g.nt g.q g.last z
  unfold lower upper
  constructor
  · apply Nat.le_of_not_gt
    intro lt
    have h := (hi _ (Nat.le_trans (Nat.le_of_lt lt) b)).mp (Nat.le_refl _)
    have := Nat.mul_lt_mul_of_pos_right (increasing g.nt lt)
      (Nat.pow_pos (n := g.q) (by decide : 0 < 2))
    omega
  · rcases Nat.eq_or_lt_of_le b with eq | lt
    · omega
    · exact (hi _ lt).mpr (Nat.le_of_lt (next.resolve_left (Nat.ne_of_lt lt)))

theorem reversed (g : Format) (z : Nat) :
    pick (upper g z) (lower g z) = odd g z := by
  have := neighbors g z
  unfold odd pick
  split <;> split <;> omega

theorem finite (h : g.last%2 = 1) (z : Nat) : odd g z ≤ g.last := by
  have b : lower g z ≤ g.last := (down_correct g.nt g.q g.last z).1
  have := neighbors g z
  unfold odd pick
  split <;> omega

theorem even_cut (z : Nat) {i : Nat} (hi : i ≤ g.last) (even : i%2 = 0) :
    (i < odd g z ↔ value g.n i * 2^g.q < z) ∧
    (odd g z < i ↔ z < value g.n i * 2^g.q) := by
  have a : i ≤ lower g z ↔ value g.n i * 2^g.q ≤ z :=
    (down_correct g.nt g.q g.last z).2 i hi
  have b : upper g z ≤ i ↔ z ≤ value g.n i * 2^g.q :=
    (up_correct g.nt g.q g.last z).2 i hi
  have := neighbors g z
  unfold odd pick
  split <;> omega

/-- `gap` counts additional powers of two in the wide format's
subnormal scale. `room` includes the virtual overflow neighbor. -/
structure Extension (f g : Format) where
  gap : Nat
  units : g.q = f.q + gap
  spare : 2 ≤ gap
  precision : 4*f.n ≤ g.n
  even : g.n%2 = 0
  sign : g.sign%2 = 0
  last : g.last%2 = 1
  room : 2^gap * value f.n f.inf ≤ value g.n g.inf

def half : Extension .binary16 .binary32 :=
  ⟨125, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def bfloat : Extension .bfloat16 .binary32 :=
  ⟨16, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem even_repr {n : Nat} (hn : 0 < n) (even : n%2 = 0) (e : Nat)
    {m : Nat} (hi : m < 2*n) (hm : m%2 = 0) :
    ∃ j, value n j = m * 2^e ∧ j%2 = 0 := by
  induction e generalizing m with
  | zero => exact ⟨n*0 + m, (encoding hn hi (.inl rfl)).1, by simpa⟩
  | succ e ih =>
    by_cases h : n ≤ m
    · refine ⟨n*(e+1)+m, (encoding hn hi (.inr h)).1, ?_⟩
      simp [Nat.add_mod, Nat.mul_mod, even, hm]
    · rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact ih (by omega) (by omega)

private theorem small_repr (h : Extension f g) {m e : Nat}
    (hm : m < 4*f.n) (he : 0 < e) (lt : m * 2^e < value g.n g.inf) :
    ∃ j, j ≤ g.last ∧ j%2 = 0 ∧ value g.n j = m * 2^e := by
  have := h.precision
  have eq : m * 2^e = (m*2) * 2^(e-1) := by
    rw [Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel he]
  obtain ⟨j, v, even⟩ := even_repr g.nt h.even (e-1) (m := m*2) (by omega) (by omega)
  rw [← eq] at v
  have bound : j < g.inf := Nat.lt_of_not_ge fun ge =>
    Nat.not_lt.mpr (monotone g.nt ge) (by rw [v]; exact lt)
  exact ⟨j, by unfold Format.last; omega, even, v⟩

theorem point (h : Extension f g) {i : Nat} (hi : i < f.inf) :
    ∃ j, j ≤ g.last ∧ value g.n j = 2^h.gap * value f.n i := by
  have lt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (increasing f.nt hi)
    (Nat.pow_pos (n := h.gap) (by decide : 0 < 2))) h.room
  have m : mant f.n i < 4*f.n := by
    have := Nat.mod_lt i f.nt
    unfold mant; split <;> omega
  have eq : 2^h.gap * value f.n i = mant f.n i * 2^(h.gap + shift f.n i) := by
    rw [fields, Nat.pow_add, Nat.mul_left_comm]
  rw [eq] at lt ⊢
  obtain ⟨j, b, _, v⟩ := small_repr h m (by have := h.spare; omega) lt
  exact ⟨j, b, v⟩

theorem midpoint (h : Extension f g) {i : Nat} (hi : i < f.inf) :
    ∃ j, j ≤ g.last ∧ j%2 = 0 ∧
      2 * value g.n j = 2^h.gap * (value f.n i + value f.n (i+1)) := by
  have m : 2 * mant f.n i + 1 < 4*f.n := by
    have := Nat.mod_lt i f.nt
    unfold mant; split <;> omega
  have e := h.spare
  have eq : 2^h.gap * (value f.n i + value f.n (i+1)) =
      2 * ((2 * mant f.n i + 1) * 2^(h.gap-1 + shift f.n i)) := by
    rw [step f.nt, ← Nat.add_assoc, ← Nat.two_mul, fields]
    change 2^h.gap * (2 * (mant f.n i * 2^shift f.n i) + 2^shift f.n i) = _
    rw [← Nat.mul_assoc 2, ← Nat.succ_mul, Nat.pow_add, Nat.mul_left_comm 2,
      ← Nat.mul_assoc 2 (2^(h.gap-1)), ← Nat.pow_succ',
      show (h.gap-1).succ = h.gap by omega,
      Nat.mul_left_comm]
  have lt := Nat.mul_lt_mul_of_pos_left (increasing f.nt hi)
    (Nat.pow_pos (n := h.gap) (by decide : 0 < 2))
  have le := Nat.mul_le_mul_left (2^h.gap) (monotone f.nt (show i+1 ≤ f.inf from hi))
  rw [Nat.mul_add] at eq
  have := h.room
  obtain ⟨j, b, even, v⟩ := small_repr h m (e := h.gap-1 + shift f.n i)
    (by omega) (by omega)
  exact ⟨j, b, even, by rw [v, Nat.mul_add]; exact eq.symm⟩

private theorem value_lt {n i j : Nat} (hn : 0 < n) :
    value n i < value n j ↔ i < j :=
  ⟨fun h => Nat.lt_of_not_ge fun le => Nat.not_lt.mpr (monotone hn le) h, increasing hn⟩

/-- Exact input `z` counts squared small-format subnormal units.
The intermediate directed operations use the squared wide-format unit.
After selecting the odd endpoint a single narrowing gives the direct
nearest-even result, including underflow, ties and overflow. -/
theorem round_odd (h : Extension f g) (z : Nat) :
    round f (2^h.gap) (value g.n (odd g (z * 2^(h.gap + h.gap)))) =
      round f (2^f.q) z := by
  let k := odd g (z * 2^(h.gap + h.gap))
  have ⟨ba, a⟩ := round_correct f (Nat.pow_pos (by decide : 0 < 2) (n := h.gap)) (value g.n k)
  have ⟨bb, b⟩ := round_correct f (Nat.pow_pos (by decide : 0 < 2) (n := f.q)) z
  have same (i : Nat) (hi : i < f.inf) :
      i < round f (2^h.gap) (value g.n k) ↔ i < round f (2^f.q) z := by
    obtain ⟨j, bound, even, mid⟩ := midpoint h hi
    have scaled : 2 * (value g.n j * 2^g.q) =
        (2^f.q * (value f.n i + value f.n (i+1))) * 2^(h.gap+h.gap) := by
      rw [← Nat.mul_assoc, mid, h.units, Nat.pow_add, Nat.pow_add]
      ac_rfl
    have ⟨gt, lt⟩ := even_cut (z * 2^(h.gap + h.gap)) bound even
    have hg : value g.n j < value g.n k ↔ value g.n j * 2^g.q < z * 2^(h.gap+h.gap) :=
      (value_lt g.nt).trans gt
    have hl : value g.n k < value g.n j ↔ z * 2^(h.gap+h.gap) < value g.n j * 2^g.q :=
      (value_lt g.nt).trans lt
    have pos : 0 < 2^(h.gap+h.gap) := Nat.pow_pos (by decide)
    let r := 2^f.q * (value f.n i + value f.n (i+1))
    have cmp : r * 2^(h.gap+h.gap) < 2*z * 2^(h.gap+h.gap) ↔ r < 2*z :=
      Nat.mul_lt_mul_right pos
    have rev : 2*z * 2^(h.gap+h.gap) < r * 2^(h.gap+h.gap) ↔ 2*z < r :=
      Nat.mul_lt_mul_right pos
    unfold r at cmp rev
    rw [Nat.mul_assoc 2 z] at cmp rev
    rw [a _ hi, b _ hi, Above, Above, ← Nat.mul_add, ← Nat.mul_add, ← mid]
    omega
  change round f (2^h.gap) (value g.n k) = round f (2^f.q) z
  rcases Nat.lt_trichotomy (round f (2^h.gap) (value g.n k)) (round f (2^f.q) z) with lt|eq|gt
  · exact False.elim (Nat.lt_irrefl _ ((same _ (Nat.lt_of_lt_of_le lt bb)).mpr lt))
  · exact eq
  · exact False.elim (Nat.lt_irrefl _ ((same _ (Nat.lt_of_lt_of_le gt ba)).mp gt))

end AsIf.Odd
