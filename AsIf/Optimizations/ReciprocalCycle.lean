import AsIf.Optimizations.ReciprocalUpper
import AsIf.Optimizations.ReciprocalPower

/-!
For a fixed finite nonzero numerator, how quickly does repeated
nearest-even division by the preceding output enter a two-cycle?

Write y = RN(a/x), z = RN(a/y) on nonnegative magnitudes. The only
obstruction to RN(a/z) = y is overflow of the second division. On the
positive finite interior, antitonicity gives one inequality. The other
uses adjacent rounding cuts in opposite directions according as x < z
(below) or z < x (ReciprocalUpper). A spacing change at y in the first
case requires the numerator to be representable (ReciprocalPower).

The signed theorems use actual fdiv result words. They concern no
exception flags, traps, timing or compiler permissions.
-/

namespace AsIf.Optimizations.ReciprocalCycle
open Grid IEEE754

private theorem same_step {n i : Nat} (hn : 0 < n) (h : i % n ≠ 0) :
    spacing n (i-1) = spacing n i := by
  have t := Nat.div_add_mod i n
  rw [Nat.mul_comm] at t
  have := Nat.mod_lt i hn
  have eq : (i-1) / n = i / n :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  simp only [spacing, eq]

private theorem enough {n y z : Nat} (hn : 0 < n) (hy : 0 < y)
    (he : y % n = 0)
    (h : value n y * spacing n (z-1) ≤ value n (z-1) * spacing n y) :
    n < z := by
  have ny : n ≤ y := Nat.le_of_not_lt fun lt => by
    rw [Nat.mod_eq_of_lt lt] at he
    omega
  have top : n * spacing n y ≤ value n y :=
    Nat.mul_le_mul_right _ (Division.normal hn ny)
  have bound := Nat.le_trans (Nat.mul_le_mul_right _ top) h
  have g : n * spacing n (z-1) ≤ value n (z-1) := by
    apply Nat.le_of_mul_le_mul_right _ (spacing_pos n y)
    rwa [Nat.mul_right_comm]
  apply Nat.lt_of_not_ge
  intro lt
  have small : z-1 < n := by omega
  have step : value n (z-1) < n * spacing n (z-1) := by
    change Dyadic.mant n (z-1) * _ < _
    apply Nat.mul_lt_mul_of_pos_right _ (spacing_pos _ _)
    simpa [Dyadic.mant, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small] using small
  exact Nat.not_le_of_lt step g

/-- P and P+H bracket the second division. Y is the first output
and K its forward spacing. If K also gives its backward spacing,
the third division is strictly above Y's lower midpoint. -/
private theorem straddle {P Y H K C : Nat} (h : 0 < H) (k : 0 < K)
    (lo : Y * P + Y * (P + H) ≤ 2*C)
    (hi : 2*C ≤ P * Y + P * (Y + K)) :
    Y * H ≤ P * K ∧
      ∀ A, Y = A + K → (P + H) * A + (P + H) * Y < 2*C := by
  rw [Nat.mul_add, Nat.mul_comm Y P] at lo
  rw [Nat.mul_add] at hi
  have t : Y * H ≤ P * K := by omega
  refine ⟨t, ?_⟩
  rintro A rfl
  rw [Nat.add_mul, Nat.mul_comm A H, Nat.mul_comm K H] at t
  have := Nat.mul_pos h k
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm A H, Nat.mul_comm K H] at lo ⊢
  omega

private theorem lower (f : Format) {C x y z : Nat}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (fy : y < f.inf) (fz : z < f.inf) (lt : x < z)
    (xy : round f (value f.n x) C = y)
    (yz : round f (value f.n y) C = z)
    (edge : y % f.n = 0 → f.n < z → value f.n y * value f.n z ≤ C) :
    y ≤ round f (value f.n z) C := by
  have low := (round_correct f (Division.positive f.nt hy) C).2 (z-1) (by omega)
  have high := (round_correct f (Division.positive f.nt hx) C).2 y fy
  have out := (round_correct f (Division.positive f.nt hz) C).2 (y-1) (by omega)
  rw [xy] at high
  rw [yz, Nat.sub_add_cancel hz] at low
  rw [Nat.sub_add_cancel hy] at out
  have hl := low.mp (by omega)
  have hh : ¬ _ := (not_congr high).mp (Nat.lt_irrefl y)
  unfold Above at hl hh
  have zl : value f.n (z-1) + spacing f.n (z-1) = value f.n z := by
    rw [← step f.nt, Nat.sub_add_cancel hz]
  have yl : value f.n (y-1) + spacing f.n (y-1) = value f.n y := by
    rw [← step f.nt, Nat.sub_add_cancel hy]
  have small := monotone f.nt (show x ≤ z-1 by omega)
  have bound := Nat.add_le_add (Nat.mul_le_mul_right (value f.n y) small)
    (Nat.mul_le_mul_right (value f.n (y+1)) small)
  obtain ⟨compare,strict⟩ := straddle (P := value f.n (z-1)) (Y := value f.n y)
    (C := C) (spacing_pos f.n (z-1)) (spacing_pos f.n y) (by rw [zl]; omega)
    (by rw [← step f.nt]; omega)
  suffices value f.n z * value f.n (y-1) + value f.n z * value f.n y < 2*C from
    Nat.le_of_not_lt fun l => by have := out.mpr (.inl this); omega
  by_cases he : y % f.n = 0
  · have ex := edge he (enough f.nt hy he compare)
    rw [Nat.mul_comm] at ex
    have := Nat.mul_lt_mul_of_pos_left (increasing f.nt (show y-1 < y by omega))
      (Division.positive f.nt hz)
    omega
  · rw [zl] at strict
    exact strict (value f.n (y-1)) (by rw [← same_step f.nt he]; exact yl.symm)


private theorem is_even (f : Format) (hp : ∃ p : Nat, f.n = 2^p) :
    f.n % 2 = 0 := by
  obtain ⟨p,eq⟩ := hp
  cases p with
  | zero => have := f.precision; simp at eq; omega
  | succ p => rw [eq, Nat.pow_succ, Nat.mul_mod_left]

/-- The second division cannot underflow to zero if both operands
of the first division and its result are positive finite. -/
private theorem second_pos (f : Format) {C x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (fy : y < f.inf)
    (xy : round f (value f.n x) C = y) : 0 < round f (value f.n y) C := by
  have hxv := Division.positive f.nt hx
  have lt := ((round_correct f hxv C).2 (y-1) (by omega)).mp
    (by rw [xy]; omega)
  rw [Nat.sub_add_cancel hy] at lt
  have hle := Nat.mul_le_mul_right (value f.n y) hxv
  rw [Nat.one_mul] at hle
  have h : value f.n y < 2*C := by
    unfold Above at lt
    rcases Nat.eq_or_lt_of_le hy with h | h
    · have : (y-1) % 2 = 0 := by omega
      omega
    · have := Nat.mul_pos hxv (Division.positive f.nt (show 0 < y-1 by omega))
      omega
  apply ((round_correct f (Division.positive f.nt hy) C).2 0 f.pos).mpr
  have eq : value f.n 1 = 1 := by
    have := f.precision
    simp [value, spacing, Nat.div_eq_of_lt (by omega : 1 < f.n),
      Nat.mod_eq_of_lt (by omega : 1 < f.n)]
  exact Or.inl (by rw [eq, Nat.mul_one, show value f.n 0 = 0 by simp [value], Nat.mul_zero,
    Nat.zero_add]; exact h)

theorem interior (f : Format) {a x y z : Nat} (hp : ∃ p : Nat, f.n = 2^p)
    (hx : 0 < x) (hy : 0 < y) (fy : y < f.inf) (fz : z < f.inf)
    (xy : round f (value f.n x) (value f.n a * 2^f.q) = y)
    (yz : round f (value f.n y) (value f.n a * 2^f.q) = z) :
    round f (value f.n z) (value f.n a * 2^f.q) = y := by
  have hz := yz ▸ second_pos f hx hy fy xy
  rcases Nat.lt_trichotomy x z with xz | eq | zx
  · refine Nat.le_antisymm ?_ (lower f hx hy hz fy fz xz xy yz
      (fun e n => power_lower f hp hy e n yz))
    rw [← xy]
    exact round_mono f (Division.positive f.nt hz) (Division.positive f.nt hx)
      (Nat.mul_le_mul_right _ (monotone f.nt (Nat.le_of_lt xz)))
  · rwa [← eq]
  · refine Nat.le_antisymm (upper f (is_even f hp) hx hy hz fy fz zx xy yz) ?_
    rw [← xy]
    exact round_mono f (Division.positive f.nt hx) (Division.positive f.nt hz)
      (Nat.mul_le_mul_right _ (monotone f.nt (Nat.le_of_lt zx)))

/-- Fixed positive finite numerator, nonnegative denominator, result word. -/
def divide (f : Format) (a x : Nat) : Nat :=
  if x = 0 then f.inf else if x = f.inf then 0 else
  round f (value f.n x) (value f.n a * 2^f.q)

variable {f : Format} {a x : Nat}

theorem bound (f : Format) (a x : Nat) : divide f a x ≤ f.inf := by
  unfold divide
  split
  · exact Nat.le_refl _
  · rename_i pos
    split
    · exact Nat.zero_le _
    · exact (round_correct f (Division.positive f.nt (Nat.pos_of_ne_zero pos)) _).1

theorem zero (f : Format) (a : Nat) : divide f a 0 = f.inf := rfl
theorem inf (f : Format) (a : Nat) : divide f a f.inf = 0 := by
  simp [divide,Nat.ne_of_gt f.pos]

theorem finite (a : Nat) (hx : 0 < x) (fx : x < f.inf) :
    divide f a x = round f (value f.n x) (value f.n a * 2^f.q) := by
  simp [divide, Nat.ne_of_gt hx, Nat.ne_of_lt fx]

private theorem third {y z : Nat} (hp : ∃ p : Nat, f.n = 2^p)
    (h : x ≤ f.inf) (xy : divide f a x = y) (yz : divide f a y = z) (fz : z < f.inf) :
    divide f a z = y := by
  have fy : y ≤ f.inf := xy ▸ bound f a x
  rcases Nat.eq_or_lt_of_le fy with fy | fy
  · rw [fy,inf] at yz
    rw [← yz,zero,fy]
  have hy : 0 < y := Nat.pos_of_ne_zero fun eq => by
    rw [eq,zero] at yz
    omega
  have hx : 0 < x := Nat.pos_of_ne_zero fun eq => by
    rw [eq,zero] at xy
    omega
  have fx : x < f.inf := Nat.lt_of_le_of_ne h fun eq => by
    rw [eq,inf] at xy
    omega
  rw [finite a hx fx] at xy
  rw [finite a hy fy] at yz
  rw [finite a (yz ▸ second_pos f hx hy fy xy) fz]
  exact interior f hp hx hy fy fz xy yz

/-- Three divisions return the first word unless the second overflows.
If the first word is already zero, that branch agrees as well. -/
theorem three (a : Nat) (hp : ∃ p : Nat, f.n = 2^p) (hx : x ≤ f.inf) :
    divide f a (divide f a (divide f a x)) =
    if divide f a (divide f a x) = f.inf then 0 else divide f a x := by
  split
  · rename_i eq
    rw [eq,inf]
  · rename_i ne
    exact third hp hx rfl rfl (Nat.lt_of_le_of_ne (bound f a (divide f a x)) ne)

theorem four (a : Nat) (hp : ∃ p : Nat, f.n = 2^p) (hx : x ≤ f.inf) :
    divide f a (divide f a (divide f a (divide f a x))) = divide f a (divide f a x) := by
  rw [three a hp hx]
  split
  · rename_i eq
    exact (zero f a).trans eq.symm
  · rfl

theorem packed (nan : Nat) (s t : Bool) (ha : 0 < a) (fa : a < f.inf) (hx : x ≤ f.inf) :
    fdiv f .rn nan (f.pack s a) (f.pack t x) = f.pack (s ^^ t) (divide f a x) := by
  have ⟨va,sa⟩ := Format.packed (f := f) s (Nat.lt_trans fa f.room)
  have ⟨vx,sx⟩ := Format.packed (f := f) t (Nat.lt_of_le_of_lt hx f.room)
  simp only [fdiv, va, vx, sa, sx, Nat.not_lt.mpr hx, Nat.not_lt.mpr (Nat.le_of_lt fa),
    Nat.ne_of_lt fa, Nat.ne_of_gt ha, false_or, false_and, ↓reduceIte, divide, roundMag]
  split
  · rfl
  · split <;> rfl

/-- Drop two divisions in an IEEE nearest-even sequence. The fixed
signed numerator is finite and nonzero. The initial denominator may
be signed zero or infinity. Flags and traps are outside the contract. -/
theorem fdiv_four (nan : Nat) (s t : Bool) (hp : ∃ p : Nat, f.n = 2^p)
    (ha : 0 < a) (fa : a < f.inf) (hx : x ≤ f.inf) :
    let r := fdiv f .rn nan (f.pack s a)
    r (r (r (r (f.pack t x)))) = r (r (f.pack t x)) := by
  dsimp only
  have h := bound f a x
  have h2 := bound f a (divide f a x)
  rw [packed nan s t ha fa hx, packed nan s _ ha fa h, packed nan s _ ha fa h2,
    packed nan s _ ha fa (bound f a (divide f a (divide f a x))), four a hp hx]
  cases s <;> cases t <;> rfl

theorem antitone (a : Nat) {x y : Nat} (le : x ≤ y) (fy : y ≤ f.inf) :
    divide f a y ≤ divide f a x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [zero]
    exact bound f a y
  rcases Nat.eq_or_lt_of_le fy with rfl | fy
  · rw [inf]
    exact Nat.zero_le _
  have hy := Nat.lt_of_lt_of_le hx le
  rw [finite a hy fy,finite a hx (Nat.lt_of_le_of_lt le fy)]
  exact round_mono f (Division.positive f.nt hy) (Division.positive f.nt hx)
    (Nat.mul_le_mul_right _ (monotone f.nt le))

/-- Any constant numerator admits a single cutoff, in the original
input. It suffices to check two adjacent words when specializing. -/
theorem threshold (hp : ∃ p : Nat, f.n = 2^p)
    {c : Nat} (hc : 0 < c) (fc : c ≤ f.inf)
    (lo : divide f a (divide f a (c-1)) < f.inf)
    (hi : divide f a (divide f a c) = f.inf)
    (hx : x ≤ f.inf) :
    divide f a (divide f a (divide f a x)) =
      if c ≤ x then 0 else divide f a x := by
  rw [three a hp hx]
  have inc {i j : Nat} (h : i ≤ j) (h' : j ≤ f.inf) :
      divide f a (divide f a i) ≤ divide f a (divide f a j) :=
    antitone _ (antitone _ h h') (bound f a i)
  by_cases h : c ≤ x
  · have hit := inc h hx
    rw [hi] at hit
    rw [ite_eq_left (Nat.le_antisymm (bound _ _ _) hit),ite_eq_left h]
  · have l := inc (by omega : x ≤ c-1) (by omega)
    rw [ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt l lo)), ite_eq_right h]

theorem fdiv_three (nan : Nat) (s t : Bool) (hp : ∃ p : Nat, f.n = 2^p)
    (ha : 0 < a) (fa : a < f.inf) (hx : x ≤ f.inf)
    {c : Nat} (hc : 0 < c) (fc : c ≤ f.inf)
    (lo : divide f a (divide f a (c-1)) < f.inf)
    (hi : divide f a (divide f a c) = f.inf) :
    let r := fdiv f .rn nan (f.pack s a)
    r (r (r (f.pack t x))) =
      if c ≤ x then f.pack (s ^^ t) 0 else r (f.pack t x) := by
  dsimp only
  rw [packed nan s t ha fa hx, packed nan s _ ha fa (bound f a x),
    packed nan s _ ha fa (bound f a (divide f a x)), threshold hp hc fc lo hi hx]
  split <;> cases s <;> cases t <;> rfl

/-- At unit magnitude the only finite exceptions are the three
largest magnitudes. Signed infinity also maps to signed zero. -/
def UnitRule (g : Format) (one cut : Nat) : Prop :=
  (∀ (nan : Nat) (s t : Bool) (x : Nat), x ≤ g.inf →
    let r := fdiv g .rn nan (g.pack s one)
    let input := g.pack t x
    r (r (r input)) = if cut ≤ x then g.pack (s ^^ t) 0 else r input) ∧
  cut + 3 = g.inf ∧ 0 < divide g one g.last

private theorem unit_rule {one cut : Nat} (hp : ∃ p : Nat, f.n = 2^p)
    (fixed : 0 < one ∧ one < f.inf ∧ 0 < cut ∧ cut + 3 = f.inf ∧
      divide f one (divide f one (cut-1)) < f.inf ∧
      divide f one (divide f one cut) = f.inf ∧ 0 < divide f one f.last) :
    UnitRule f one cut := by
  obtain ⟨ha,fa,hc,eq,lo,hi,last⟩ := fixed
  exact ⟨fun nan s t _ hx => fdiv_three nan s t hp ha fa hx hc (by omega) lo hi, eq,last⟩

theorem unit16 : UnitRule .binary16 0x3c00 0x7bfd :=
  unit_rule ⟨10,rfl⟩ (by decide +kernel)

theorem unitBF16 : UnitRule .bfloat16 0x3f80 0x7f7d :=
  unit_rule ⟨7,rfl⟩ (by decide +kernel)

theorem unit32 : UnitRule .binary32 0x3f800000 0x7f7ffffd :=
  unit_rule ⟨23,rfl⟩ (by decide +kernel)

theorem unit64 : UnitRule .binary64 0x3ff0000000000000 0x7feffffffffffffd :=
  unit_rule ⟨52,rfl⟩ (by decide +kernel)

end AsIf.Optimizations.ReciprocalCycle
