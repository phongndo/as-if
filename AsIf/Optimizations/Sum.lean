import AsIf.Optimizations.DivideWide

/-!
When does narrow → wide → add → narrow preserve a single narrow
nearest-even addition? Close exponents give an exact wide sum. With
a larger exponent gap, even two rounding errors the size of the smaller
operand cannot reach a narrow rounding boundary. This also accounts
for the smaller gap below a power of two.
-/

namespace AsIf.Sum
open Grid AsIf.Dyadic

structure Extension (f g : Format) extends Odd.Extension f g where
  power : ∃ p, f.n = 2^p
  digits : (2*f.n)*(8*f.n) ≤ 2*g.n
  range : 2^gap * (2 * value f.n f.inf) ≤ value g.n g.last

def half : Extension .binary16 .binary32 :=
  ⟨Odd.half, ⟨10, rfl⟩, by decide, by decide⟩

set_option exponentiation.threshold 4096 in
def single : Extension .binary32 .binary64 :=
  ⟨Division.single.toExtension, ⟨23, rfl⟩, by decide, by decide⟩

variable {f g : Format} {x y d z : Nat}

theorem rescale (f : Format) (z : Nat) (hd : 0 < d) :
    round f d (d*z) = round f 1 z := by
  apply Nat.le_antisymm
  · apply round_mono f hd (by decide)
    simp
  · apply round_mono f (by decide) hd
    simp

private theorem spacing_next {n : Nat} (hn : 0 < n) (i : Nat) :
    spacing n (i+1) ≤ 2 * spacing n i := by
  have le : (i+1)/n ≤ i/n + 1 := by
    have := Nat.lt_mul_div_succ i hn
    exact Nat.div_le_of_le_mul (by omega)
  rw [spacing, spacing, ← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A displacement less than one quarter of the upward gap leaves
the nearest grid point unchanged, even at a binade boundary. -/
private theorem stable (hx : x < f.inf) (hd : 0 < d)
    (lo : 4*z < 4*(d*value f.n x) + d*spacing f.n x)
    (hi : 4*(d*value f.n x) < 4*z + d*spacing f.n x) :
    round f d z = x := by
  have ⟨_, cut⟩ := round_correct f hd z
  rcases Nat.lt_trichotomy (round f d z) x with lt|eq|gt
  · have prev := (not_congr (cut (x-1) (by omega))).mp (show ¬ x-1 < round f d z by omega)
    have space := Nat.mul_le_mul_left d (spacing_next f.nt (x-1))
    have gap := congrArg (d * ·) (step f.nt (x-1))
    rw [Nat.sub_add_cancel (by omega)] at space gap prev
    rw [Nat.mul_add] at gap
    rw [Nat.mul_left_comm d] at space
    unfold Above at prev
    omega
  · exact eq
  · have above := (cut x hx).mp gt
    rw [Above, step f.nt, Nat.mul_add] at above
    omega

def wide (h : Extension f g) (z : Nat) := round g 1 (2^h.gap * z)

theorem wide_finite (h : Extension f g) (limit : z ≤ 2 * value f.n f.inf) :
    wide h z ≤ g.last := by
  have bound := Nat.le_trans (Nat.mul_le_mul_left (2^h.gap) limit) h.range
  have exact' := round_exact g (by decide : 0 < 1) (i := g.last) (Nat.sub_le _ _)
  unfold wide
  rw [← exact']
  apply round_mono g (by decide) (by decide)
  simpa using bound

private theorem far (h : Extension f g) (hx : x < f.inf)
    (tiny : 8*value f.n y < spacing f.n x)
    (lo : z ≤ value f.n x + value f.n y)
    (hi : value f.n x ≤ z + value f.n y) :
    round f (2^h.gap) (value g.n (wide h z)) = round f 1 z := by
  have stableX : round f 1 z = x := stable hx (by decide)
    (by simp only [Nat.one_mul]; omega) (by simp only [Nat.one_mul]; omega)
  rw [stableX]
  let d := 2^h.gap
  have pos : 0 < d := Nat.pow_pos (by decide)
  have l := Nat.mul_le_mul_left d lo
  have u := Nat.mul_le_mul_left d hi
  have a := Nat.mul_lt_mul_of_pos_left tiny pos
  rw [Nat.mul_add] at l u
  rw [Nat.mul_left_comm] at a
  obtain ⟨j, bound, v⟩ := Odd.point h.toExtension hx
  have near : distance (d*z) (value g.n (wide h z)) ≤ distance (d*z) (d*value f.n x) := by
    by_cases eq : j = wide h z
    · rw [← eq, v]; exact Nat.le_refl _
    have cmp := round_optimal g (by decide : 0 < 1) (d*z) j
      (Nat.le_trans bound (Nat.sub_le _ _)) eq
    simp only [Nat.one_mul, v] at cmp
    exact cmp.elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1)
  unfold distance at near
  apply stable hx pos <;> omega

private theorem close (h : Extension f g)
    (order : y ≤ x) (near : spacing f.n x ≤ 8*value f.n y)
    (sum : z = value f.n x + value f.n y ∨ z = value f.n x - value f.n y) :
    ∃ j, value g.n j = 2^h.gap * z := by
  let d := shift f.n x - shift f.n y
  let a := mant f.n x
  let b := mant f.n y
  have ha : a < 2*f.n := Division.mant_lt f.nt x
  have hb : b < 2*f.n := Division.mant_lt f.nt y
  have eq : 2^d * spacing f.n y = spacing f.n x := by
    have le : shift f.n y ≤ shift f.n x := Nat.sub_le_sub_right
      (Nat.div_le_div_right order) _
    exact Nat.pow_sub_mul_pow 2 le
  have le : 2^d < 16*f.n := by
    apply (Nat.mul_lt_mul_right (spacing_pos f.n y)).mp
    rw [eq]
    apply Nat.lt_of_le_of_lt near
    change 8*(b*spacing f.n y) < _
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (spacing_pos ..)
  have scale : 2^d ≤ 8*f.n := by
    obtain ⟨p, hp⟩ := h.power
    rw [hp, show 16 = 2^4 from rfl, ← Nat.pow_add] at le
    rw [hp, show 8 = 2^3 from rfl, ← Nat.pow_add]
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have size : a * 2^d + b < 2*g.n := by
    have t := Nat.mul_le_mul_left a scale
    have r := Nat.mul_le_mul_right (8*f.n) (show a+1 ≤ 2*f.n by omega)
    rw [Nat.succ_mul] at r
    have := h.digits
    have := f.nt
    omega
  have factor : value f.n x = (a*2^d) * spacing f.n y := by
    rw [Nat.mul_assoc, eq]; rfl
  have make (m : Nat) (bound : m < 2*g.n) (form : z = m * spacing f.n y) :
      ∃ j, value g.n j = 2^h.gap * z := by
    rw [form, Nat.mul_comm (2^h.gap), Nat.mul_assoc, spacing, ← Nat.pow_add]
    exact Division.repr g.nt _ bound
  rcases sum with plus|minus
  · apply make _ size
    rw [Nat.add_mul, plus, factor]; rfl
  · apply make (a*2^d-b) (by omega)
    rw [Nat.sub_mul, minus, factor]; rfl

private theorem ordered (h : Extension f g) (hx : x < f.inf)
    (order : y ≤ x) (sum : z = value f.n x + value f.n y ∨ z = value f.n x - value f.n y) :
    round f (2^h.gap) (value g.n (wide h z)) = round f 1 z := by
  have := monotone f.nt order
  by_cases tiny : 8*value f.n y < spacing f.n x
  · exact far h hx tiny (by omega) (by omega)
  obtain ⟨j, hj⟩ := close h order (Nat.le_of_not_gt tiny) sum
  have bound : j ≤ g.last := by
    rw [← Division.le_value g.nt, hj]
    have := increasing f.nt hx
    exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) h.range
  have exact' := round_exact g (by decide : 0 < 1) (Nat.le_trans bound (Nat.sub_le _ _))
  rw [Nat.one_mul, hj] at exact'
  rw [wide, exact', hj, rescale f _ (Nat.pow_pos (by decide))]

theorem round_add (h : Extension f g) {a b : Int}
    (hx : x < f.inf) (hy : y < f.inf)
    (ea : a.natAbs = value f.n x) (eb : b.natAbs = value f.n y) :
    round f (2^h.gap) (value g.n (wide h (a+b).natAbs)) = round f 1 (a+b).natAbs := by
  rcases Nat.le_total y x with le|le
  · have := monotone f.nt le
    exact ordered h hx le (by omega)
  · have := monotone f.nt le
    exact ordered h hy le (by omega)

end AsIf.Sum
