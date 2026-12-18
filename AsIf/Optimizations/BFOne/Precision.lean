import AsIf.Optimizations.BFOne.Float
import AsIf.Float.Binary

/-!
How much intermediate precision is enough? `t` counts bits beyond
BF16's eight significant bits. The intermediate format has at least
the normal exponent range of BF16. At a normal BF16 midpoint, both
intermediate neighbor gaps are exactly 2⁻ᵗ BF16 steps, even when the
upper BF16 endpoint denotes overflow. Below the first normal BF16
binade this gives only an upper bound, which will suffice.
-/

namespace AsIf.BFOne.Precision
open AsIf.Dyadic Grid Fused

variable {g : Format} {h : Odd.Extension .bfloat16 g} {t : Nat}

structure Width (h : Odd.Extension .bfloat16 g) (t : Nat) : Prop where
  digits : g.n = 128 * 2^t
  scale : t ≤ h.gap

theorem binary {bias : Nat} (h : Odd.Extension .bfloat16 g)
    (b : Format.Binary g (7+t) bias) (lo : 127 ≤ bias) : Width h t := by
  have q : g.q = 133 + h.gap := h.units
  exact ⟨by rw [b.digits, Nat.pow_add], by have := b.unit; omega⟩

set_option exponentiation.threshold 512 in
/-- The exponent and precision conditions alone suffice for an ordinary
binary interchange format. No additional range hypothesis is required. -/
def ofBinary {bias : Nat} (b : Format.Binary g (7+t) bias) (lo : 127 ≤ bias)
    (spare : 2 ≤ t) : Odd.Extension .bfloat16 g where
  gap := bias-127+t
  units := by have := b.unit; change g.q = 133 + _; omega
  spare := by omega
  precision := by
    rw [b.digits, Nat.pow_add]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) spare
    change 4*128 ≤ 128 * 2^t
    omega
  even := Nat.mod_eq_zero_of_dvd b.even
  sign := by
    rw [b.sign, b.last, ← Nat.mul_succ]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd b.even _)
  last := by
    have e : g.inf%2 = 0 := by
      rw [b.last]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd b.even _)
    have := g.endpoint
    omega
  room := by
    rw [Format.Binary.bfloat.virtual, b.virtual, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A concrete family for *every* width in the theorem. Retain the
eight exponent bits and bias 127 of BF16 and extend the fraction. -/
def expanded (t : Nat) : Format where
  n := 128 * 2^t
  q := 133 + t
  inf := (128 * 2^t) * 255
  sign := (128 * 2^t) * 256
  precision := by have := Nat.pow_pos (n := t) (by decide : 0 < 2); omega
  pos := by have := Nat.pow_pos (n := t) (by decide : 0 < 2); omega
  nanSpace := by have := Nat.pow_pos (n := t) (by decide : 0 < 2); omega
  oneFinite := by
    let n := 128 * 2^t
    have hn : 0 < n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    have one : value n (n * 127) = 2^(133+t) := by
      rw [show n*127 = n*126+n by omega, (encoding hn (by omega)
        (.inr (Nat.le_refl _))).1]
      unfold n
      rw [Nat.mul_right_comm, Nat.pow_add 2 133]
    rw [← one]
    exact monotone hn (show n*127 ≤ n*255-1 by omega)

def extend (t : Nat) (lo : 2 ≤ t) : Odd.Extension .bfloat16 (expanded t) where
  gap := t
  units := rfl
  spare := lo
  precision := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) lo
    change 4*128 ≤ 128 * 2^t
    omega
  even := by change (128 * 2^t)%2 = 0; omega
  sign := by change (128 * 2^t * 256)%2 = 0; omega
  last := by
    have := Nat.pow_pos (n := t) (by decide : 0 < 2)
    change (128 * 2^t * 255 - 1)%2 = 1
    omega
  room := by
    let n := 128 * 2^t
    have hn : 0 < n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    change 2^t * (128 * 2^254) ≤ value n (n*255)
    rw [show n*255 = n*254+n by omega, (encoding hn (by omega)
      (.inr (Nat.le_refl _))).1]
    unfold n
    rw [Nat.mul_comm 128 (2^t), Nat.mul_assoc]
    exact Nat.le_refl _

theorem expanded_width (t : Nat) (lo : 2 ≤ t) : Width (extend t lo) t :=
  ⟨rfl, Nat.le_refl _⟩

def center (h : Odd.Extension .bfloat16 g) (i j : Nat) :=
  2 * value g.n j = 2^h.gap * (value 128 i + value 128 (i+1))

private theorem scaled {i j : Nat} (v : center h i j) :
    2^133 * value g.n j = mid i * 2^h.gap := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [Nat.mul_left_comm, v, Nat.mul_left_comm (2^133), Nat.mul_add (2^133), mid_sum,
    Nat.mul_comm (2^h.gap), Nat.mul_assoc]

private theorem power_point (g : Format) (e : Nat) :
    value g.n (g.n * (e+1)) = g.n * 2^e := by
  rw [Nat.mul_succ]
  exact (encoding g.nt (by have := g.nt; omega) (.inr (Nat.le_refl _))).1

private theorem gaps (w : Width h t) {i j : Nat} (v : center h i j)
    {k : Nat} (a : k ≤ j) (b : j ≤ k+1) :
    let u := 2^(shift 128 i + h.gap - t)
    spacing g.n k ≤ u ∧ (128 ≤ i → spacing g.n k = u) := by
  let e := shift 128 i + h.gap - t
  have bin : g.n * 2^e = 128 * 2^(shift 128 i + h.gap) := by
    rw [w.digits, Nat.mul_assoc, ← Nat.pow_add,
      show t+e = shift 128 i + h.gap by have := w.scale; unfold e; omega]
  have m : 2 * value g.n j = (2 * mant 128 i + 1) * 2^(shift 128 i + h.gap) := by
    rw [v, step (by decide : 0 < 128), fields]
    change 2^h.gap * (_ + (_ + 2^shift 128 i)) = _
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
      Nat.two_mul, Nat.mul_comm (2^h.gap), Nat.add_assoc]
  have hi : j < g.n * (e+1+1) := by
    apply Nat.lt_of_not_ge
    intro ge
    have step := monotone g.nt ge
    rw [power_point, Nat.pow_succ, ← Nat.mul_assoc, bin] at step
    have := Nat.mul_lt_mul_of_pos_right
      (show 2*mant 128 i + 1 < 512 by have := mant_bound i; omega)
      (Nat.pow_pos (n := shift 128 i + h.gap) (by decide : 0 < 2))
    omega
  have up : k / g.n < e+1+1 := by
    apply (Nat.div_lt_iff_lt_mul g.nt).mpr
    rw [Nat.mul_comm]; omega
  refine ⟨Nat.pow_le_pow_right (by decide) (show k/g.n - 1 ≤ e by omega), ?_⟩
  intro normal
  have lo : g.n * (e+1) < j := by
    apply Nat.lt_of_not_ge
    intro le
    have step := monotone g.nt le
    rw [power_point, bin] at step
    have := Nat.mul_lt_mul_of_pos_right (show 256 < 2*mant 128 i + 1 by
      simp only [mant, show i/128 ≠ 0 by omega, ↓reduceIte]; omega)
      (Nat.pow_pos (n := shift 128 i + h.gap) (by decide : 0 < 2))
    omega
  have down : e+1 ≤ k / g.n := by
    apply (Nat.le_div_iff_mul_le g.nt).mpr
    rw [Nat.mul_comm]; omega
  rw [spacing, show k/g.n - 1 = e by omega]

def rounded (h : Odd.Extension .bfloat16 g) (z : Nat) :=
  round g (2^133) (z * 2^h.gap)

def twice (h : Odd.Extension .bfloat16 g) (z : Nat) :=
  round .bfloat16 (2^h.gap) (value g.n (rounded h z))

def hidden (t i z : Nat) :=
  2 * distance z (mid i) * 2^t ≤ 65536 * ulp i

private theorem cancel {a b k : Nat} (p : 0 < k) : a * k ≤ b * k ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h p, Nat.mul_le_mul_right _⟩

private theorem rescale (w : Width h t) {i j : Nat} (v : center h i j) (z : Nat) :
    hidden t i z ↔ 2 * distance (z * 2^h.gap) (2^133 * value g.n j) ≤
      2^133 * 2^(shift 128 i + h.gap - t) := by
  have e : 65536 * ulp i = 2^133 * 2^shift 128 i := by rw [ulp, Nat.pow_add, ← Nat.mul_assoc]
  have a : distance (z * 2^h.gap) (mid i * 2^h.gap) = distance z (mid i) * 2^h.gap := by
    rw [distance, distance, Nat.add_mul, Nat.sub_mul, Nat.sub_mul]
  rw [hidden, e, scaled v, a, ← Nat.mul_assoc 2,
    ← cancel (Nat.pow_pos (n := h.gap) (by decide : 0 < 2)),
    ← cancel (Nat.pow_pos (n := t) (by decide : 0 < 2))
      (a := 2 * distance z (mid i) * 2^h.gap)]
  rw [Nat.mul_right_comm _ (2^t), ← Nat.pow_add 2 133, ← Nat.pow_add,
    ← Nat.pow_add, ← Nat.pow_add, show 133 + (shift 128 i + h.gap - t) + t =
      133 + shift 128 i + h.gap by have := w.scale; omega]

/-- A wide RN result at a BF16 midpoint comes from the indicated closed
interval. At a normal midpoint the converse also holds. -/
theorem window (w : Width h t) {i j : Nat} (v : center h i j)
    (bound : j ≤ g.last) (even : j%2 = 0) (z : Nat) :
    (rounded h z = j → hidden t i z) ∧ (128 ≤ i → hidden t i z → rounded h z = j) := by
  have pos : 0 < j := by
    have e := scaled v
    have a : 0 < mid i * 2^h.gap := Nat.mul_pos
      (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    by_cases eq : j = 0
    · simp [eq, value] at e; omega
    omega
  have cut := (round_correct g (by decide : 0 < 2^133) (z * 2^h.gap)).2
  have a := cut (j-1) (by have := g.endpoint; omega)
  have b := cut j (by have := g.endpoint; omega)
  rw [Nat.sub_add_cancel pos] at a
  have left := step g.nt (j-1)
  rw [Nat.sub_add_cancel pos] at left
  rw [step g.nt] at b
  have l := gaps w v (k := j-1) (by omega) (by omega)
  have r := gaps w v (k := j) (by omega) (by omega)
  rw [rescale w v, rounded]
  simp only [Above, distance] at *
  constructor
  · intro eq
    rw [eq] at a b
    omega
  · intro normal
    have := l.2 normal
    have := r.2 normal
    omega

def direct (z : Nat) := round .bfloat16 (2^133) z

theorem at_center {i j z : Nat} (v : center h i j) (eq : rounded h z = j) :
    twice h z = direct (mid i) := by
  have a : 0 < 2^h.gap := Nat.pow_pos (by decide)
  have b : 0 < 2^133 := by decide
  have e := scaled v
  rw [Nat.mul_comm (mid i)] at e
  rw [twice, eq, direct]
  exact Nat.le_antisymm (round_mono _ a b (Nat.le_of_eq e))
    (round_mono _ b a (Nat.le_of_eq e.symm))

private theorem side {i j : Nat} (v : center h i j) (bound : j ≤ g.last) (z : Nat) :
    (mid i ≤ z → j ≤ rounded h z) ∧ (z ≤ mid i → rounded h z ≤ j) := by
  have point : rounded h (mid i) = j := by
    rw [rounded, ← scaled v]
    exact round_exact g (by decide) (by have := g.endpoint; omega)
  have mono {a b : Nat} (le : a ≤ b) : rounded h a ≤ rounded h b :=
    round_mono g (by decide) (by decide)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))
  exact ⟨fun le => point ▸ mono le, fun le => point ▸ mono le⟩

theorem cut {i j : Nat} (hi : i < 0x7f80) (v : center h i j)
    (bound : j ≤ g.last) (z : Nat) :
    (¬ (i < twice h z ↔ i < direct z)) ↔ rounded h z = j ∧
      ((mid i < z ∧ i%2 = 0) ∨ (z < mid i ∧ i%2 = 1)) := by
  have d := (round_correct .bfloat16 (by decide : 0 < 2^133) z).2 i hi
  have n := (round_correct .bfloat16 (Nat.pow_pos (by decide : 0 < 2))
    (d := 2^h.gap) (value g.n (rounded h z))).2 i hi
  change i < direct z ↔ Above (2^133 * value 128 i) (2^133 * value 128 (i+1)) i z at d
  change i < twice h z ↔ Above (2^h.gap * value 128 i) (2^h.gap * value 128 (i+1)) i _ at n
  rw [d, n, Above, Above, mid_sum, ← Nat.mul_add, ← v]
  have ⟨up, down⟩ := side v bound z
  rcases Nat.lt_trichotomy (rounded h z) j with lt|eq|gt
  · have := increasing g.nt lt; omega
  · rw [eq]; omega
  · have := increasing g.nt gt; omega

/-- A discrepancy crosses just one encoding boundary, and the two-step
answer is the even neighbor. Infinity is adjacent to the last finite
code here; this is not a finite real-valued error bound. -/
theorem adjacent (h : Odd.Extension .bfloat16 g) (z : Nat)
    (ne : twice h z ≠ direct z) :
    distance (twice h z) (direct z) = 1 ∧ twice h z % 2 = 0 ∧ direct z % 2 = 1 := by
  have b : direct z ≤ 0x7f80 := (round_correct .bfloat16 (by decide : 0 < 2^133) z).1
  have c : twice h z ≤ 0x7f80 := (round_correct .bfloat16 (d := 2^h.gap)
    (Nat.pow_pos (by decide)) (value g.n (rounded h z))).1
  have atCut (i : Nat) (hi : i < 0x7f80) (diff : ¬(i < twice h z ↔ i < direct z)) :
      (mid i < z ∧ i%2 = 0) ∨ (z < mid i ∧ i%2 = 1) := by
    obtain ⟨j,b,_,v⟩ := Odd.midpoint h (i := i) hi
    exact ((cut hi v b z).mp diff).2
  have owner (i : Nat) (hi : i < 0x7f80) :
      i < direct z ↔ mid i < z ∨ (mid i = z ∧ i%2 = 1) := by
    have d := (round_correct .bfloat16 (by decide : 0 < 2^133) z).2 i hi
    change i < direct z ↔ Above (2^133 * value 128 i) (2^133 * value 128 (i+1)) i z at d
    rw [d, Above, mid_sum]
    omega
  unfold distance
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have lower := atCut (twice h z) (by omega) (by omega)
    have := owner (twice h z) (by omega)
    by_cases next : twice h z+1 < direct z
    · have upper := atCut (twice h z+1) (by omega) (by omega)
      have := owner (twice h z+1) (by omega)
      omega
    omega
  · have lower := atCut (direct z) (by omega) (by omega)
    have := owner (direct z) (by omega)
    by_cases next : direct z+1 < twice h z
    · have upper := atCut (direct z+1) (by omega) (by omega)
      have := owner (direct z+1) (by omega)
      omega
    omega

private theorem close_iff {d i z : Nat} :
    hidden (16+d) i z ↔ 2 * distance z (mid i) * 2^d ≤ ulp i := by
  rw [hidden, Nat.pow_add, Nat.mul_comm (2^16), ← Nat.mul_assoc, Nat.mul_comm 65536]
  exact cancel (by decide)

/-- There can be no new source of double-rounding errors above binary32
precision. Each extra bit halves the allowed perturbation. -/
theorem wrong_iff {d i₀ z : Nat} {p a : Int}
    (w : Width h (16+d)) (hp : Small 65025 p) (ha : a.natAbs = value 128 i₀ * 2^133)
    (sum : p+a = (z : Int)) :
    twice h z ≠ direct z ↔
    ∃ i, i < 0x7f80 ∧ p = ↑(mid i) ∧ 2*a.natAbs * 2^d ≤ ulp i ∧
      ((0 < a ∧ i%2 = 0) ∨ (a < 0 ∧ i%2 = 1)) := by
  have big : 0 < 2^d := Nat.pow_pos (by decide)
  have atCut (i : Nat) (hi : i < 0x7f80) :
      (¬ (i < twice h z ↔ i < direct z)) ↔
      p = ↑(mid i) ∧ 2*a.natAbs * 2^d ≤ ulp i ∧
        ((0 < a ∧ i%2 = 0) ∨ (a < 0 ∧ i%2 = 1)) := by
    obtain ⟨j,b,e,v⟩ := Odd.midpoint h (i := i) hi
    change center h i j at v
    rw [cut hi v b]
    have ⟨f,r⟩ := window w v b e z
    rw [close_iff] at f r
    have dist : distance z (mid i) = (p+a-↑(mid i)).natAbs := by unfold distance; omega
    rw [dist] at f r
    constructor
    · rintro ⟨eq, way⟩
      have small := f eq
      have near := Nat.le_trans (Nat.le_mul_of_pos_right _ big) small
      rcases isolate hp ha near with ⟨_,same,_⟩ | ⟨_,same⟩
      · rw [show p+a-↑(mid i) = a by omega] at small
        exact ⟨same,small,by omega⟩
      · omega
    · rintro ⟨same,small,way⟩
      rw [show p+a-↑(mid i) = a by omega] at r
      have near : 2*(p+a-↑(mid i)).natAbs ≤ ulp i := by
        rw [show p+a-↑(mid i) = a by omega]
        exact Nat.le_trans (Nat.le_mul_of_pos_right _ big) small
      rcases isolate hp ha near with ⟨far,_,_⟩ | ⟨_,eq⟩
      · exact ⟨r (by have := far.2; omega) small, by omega⟩
      · omega
  have b : direct z ≤ 0x7f80 := (round_correct .bfloat16 (by decide : 0 < 2^133) z).1
  have c : twice h z ≤ 0x7f80 := (round_correct .bfloat16 (d := 2^h.gap)
    (Nat.pow_pos (by decide)) (value g.n (rounded h z))).1
  constructor
  · intro ne
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · have hi := Nat.lt_of_lt_of_le lt b
      exact ⟨_,hi,(atCut _ hi).mp (by omega)⟩
    · have hi := Nat.lt_of_lt_of_le gt c
      exact ⟨_,hi,(atCut _ hi).mp (by omega)⟩
  · rintro ⟨i,hi,bad⟩
    have := (atCut _ hi).mpr bad
    omega

private theorem pack (h : Odd.Extension .bfloat16 g) (s : Bool) (z : Nat) :
    Odd.shrink h 0x7f81 (g.pack s (rounded h z)) = Format.bfloat16.pack s (twice h z) := by
  have b : rounded h z ≤ g.inf := (round_correct g (by decide : 0 < 2^133) _).1
  rcases Nat.eq_or_lt_of_le b with eq|lt
  · have top : round .bfloat16 (2^h.gap) (value g.n g.inf) = Format.bfloat16.inf := by
      have pos : 0 < 2^h.gap := Nat.pow_pos (by decide)
      have le := round_mono .bfloat16 pos pos (Nat.mul_le_mul_left (2^h.gap) h.room)
      rw [round_exact _ pos (Nat.le_refl _)] at le
      exact Nat.le_antisymm (round_correct _ pos _).1 le
    have ⟨m,t⟩ := Format.packed s g.room
    simp only [twice, eq, Odd.shrink, m, t, Nat.lt_irrefl, ↓reduceIte, top]
  · exact Odd.shrink_pack h _ s (by have := g.endpoint; omega)

/-- Equality of signed results reduces to a comparison of rounded
magnitudes. `v` is the exact unrounded sum on the BF16 product grid. -/
theorem through (h : Odd.Extension .bfloat16 g) {x y c : Nat} {v : Int} {s : Bool}
    (fin : ((read .bfloat16 x).mul (read .bfloat16 y)).add .nearest
      ((read .bfloat16 c).scale 133) = .finite v s) :
    Odd.viaNearest h x y c = Format.bfloat16.pack (negative v s) (twice h v.natAbs) := by
  have hn : g.inf < (g.inf+1)%g.sign := by rw [Nat.mod_eq_of_lt g.nanSpace]; omega
  have fill : round g (2^g.q) (v.natAbs * 2^(h.gap+h.gap)) = rounded h v.natAbs := by
    have a : 0 < 2^g.q := Nat.pow_pos (by decide)
    have b : 0 < 2^133 := by decide
    have eq : 2^133 * (v.natAbs * 2^(h.gap+h.gap)) = 2^g.q * (v.natAbs * 2^h.gap) := by
      rw [show g.q = 133 + h.gap from h.units, Nat.pow_add, Nat.pow_add]
      ac_rfl
    exact Nat.le_antisymm (round_mono g a b (Nat.le_of_eq eq))
      (round_mono g b a (Nat.le_of_eq eq.symm))
  simp only [Odd.viaNearest, Odd.read_widen h hn, fma, Odd.mul_scale, h.units, Odd.twice,
    Odd.add_scale]
  change Odd.shrink h 0x7f81 (write g .nearest _
    ((Exact.add .nearest _ (Exact.scale 133 _)).scale (h.gap+h.gap))) = _
  rw [fin]
  simp only [Exact.scale, write, Odd.neg_scale, Fused.magnitude, Int.natAbs_mul,
    Int.natAbs_natCast, fill, pack]

end AsIf.BFOne.Precision
