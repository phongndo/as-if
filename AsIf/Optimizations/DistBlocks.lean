import AsIf.Optimizations.RowTile
import AsIf.Optimizations.SharedCorrWords

/-!
The blocks of pairs in R's `dist()`, `benchmarks/r_dist/dist.patch`, against the loops over one
pair in R 4.6.2, `src/library/stats/src/distance.c`. Values are binary64 words with the operations
of `AsIf.Float64`, which round to nearest and do not fuse.

Proved for any words, missing values and infinities included: a column that does not count adds +0
and changes no word of a sum, the number of columns is the same, blocks without NaN and infinity
count all columns, the maximum needs no count, and a pair is stored at the place that R's two loops
give it. Not covered: the compiled code, fused products, `binary`, the test that finds NaN and
infinity, and that `n` is a double in the C, which is exact below 2^53 columns.
-/

namespace AsIf.Optimizations.DistBlocks

open AsIf.Float64 Fused EFT SharedCorrWords RowTile
open Grid hiding step

variable {a b d s x y : Word}

/-! The C, line by line -/

def isnan (a : Word) : Bool := decide (F.inf < a.toNat % F.sign)
def fabs (a : Word) : Word := a &&& 0x7fffffffffffffff#64
def gt (a b : Word) : Bool := Ordered.ordLt F b.toNat a.toNat
def ge (a b : Word) : Bool := Ordered.ordLe F b.toNat a.toNat

/-- `R_euclidean`: one column of one pair. The state is `dist` and `count`. -/
def euclidean (s : Word × Nat) (x y : Word) : Word × Nat :=
  if !isnan x && !isnan y then
    let dev := sub x y
    if !isnan dev then (add s.1 (mul dev dev), s.2 + 1) else s
  else s

/-- `R_manhattan` -/
def manhattan (s : Word × Nat) (x y : Word) : Word × Nat :=
  if !isnan x && !isnan y then
    let dev := fabs (sub x y)
    if !isnan dev then (add s.1 dev, s.2 + 1) else s
  else s

/-- `R_maximum` -/
def maximum (s : Word × Nat) (x y : Word) : Word × Nat :=
  if !isnan x && !isnan y then
    let dev := fabs (sub x y)
    if !isnan dev then (if gt dev s.1 then dev else s.1, s.2 + 1) else s
  else s

/-- `SQUARE_NA` of the patch, with `s[j][i]` and `n[j][i]` -/
def squareNA (s : Word × Nat) (x y : Word) : Word × Nat :=
  let dev := fabs (sub x y)
  let n := s.2 + if ge dev 0#64 then 1 else 0
  let dev := if gt dev 0#64 then dev else 0#64
  (add s.1 (mul dev dev), n)

/-- `ABSOLUTE_NA` -/
def absoluteNA (s : Word × Nat) (x y : Word) : Word × Nat :=
  let dev := fabs (sub x y)
  let n := s.2 + if ge dev 0#64 then 1 else 0
  let dev := if gt dev 0#64 then dev else 0#64
  (add s.1 dev, n)

/-- `SQUARE`, `ABSOLUTE` and `LARGEST` -/
def square (s x y : Word) : Word := add s (mul (sub x y) (sub x y))
def absolute (s x y : Word) : Word := add s (fabs (sub x y))
def largest (s x y : Word) : Word :=
  let dev := fabs (sub x y)
  if gt dev s then dev else s

/-- `-DBL_MAX` -/
def lowest : Word := 0xffefffffffffffff#64

/-! Words from +0 to infinity -/

def Good (w : Word) : Prop := w.toNat ≤ F.inf

theorem good_up (h : Good s) : Up s := by
  rintro rfl
  exact absurd h (by unfold Good; decide)

theorem good_cases (h : Good s) : finite s ∧ sign s = false ∨ s = posInf := by
  unfold Good at h
  rcases Nat.lt_or_eq_of_le h with h | h
  · have := F.room
    exact .inl ⟨by unfold finite; rwa [Nat.mod_eq_of_lt (by omega)],
      decide_eq_false (by omega)⟩
  · exact .inr (BitVec.eq_of_toNat_eq h)

theorem isnan_iff : isnan a = true ↔ isNaN a := decide_eq_true_iff

theorem not_nan (h : isnan a = false) : ¬ isNaN a := fun n => by
  rw [isnan_iff.mpr n] at h; exact absurd h (by decide)

theorem fabs_code (a : Word) : (fabs a).toNat = a.toNat % F.sign := by
  unfold fabs
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 63

theorem isnan_fabs (a : Word) : isnan (fabs a) = isnan a := by
  unfold isnan
  rw [fabs_code, Nat.mod_mod]

theorem good_fabs (h : isnan a = false) : Good (fabs a) := by
  unfold Good
  rw [fabs_code]
  exact Nat.le_of_not_lt (of_decide_eq_false h)

theorem isnan_neg (a : Word) : isnan (neg a) = isnan a := by
  have e : (neg a).toNat % F.sign = a.toNat % F.sign := by
    have x : (neg a).toNat = a.toNat ^^^ 2^63 := by
      unfold neg
      rw [BitVec.toNat_xor]
      rfl
    change (neg a).toNat % 2^63 = a.toNat % 2^63
    rw [x]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hi : i < 63
    · simp [hi, show 63 ≠ i by omega]
    · simp [hi]
  unfold isnan
  rw [e]

/-- A difference with a NaN is NaN, so the test of the difference is enough. -/
theorem nan_sub (h : (!isnan x && !isnan y) = false) : isnan (sub x y) = true := by
  have n : isNaN x ∨ isNaN (neg y) := by
    cases hx : isnan x
    · right
      have hy : isnan y = true := by simpa [hx] using h
      rw [← isnan_neg] at hy
      exact isnan_iff.mp hy
    · exact .inl (isnan_iff.mp hx)
  unfold sub
  rw [(nan_result n 0).1]
  decide

theorem compare (h : Good d) : ge d 0#64 = true ∧ (gt d 0#64 = true ↔ 0 < d.toNat) := by
  have z : Ordered.word F (0#64 : Word).toNat = F.inf + 1 := by
    change Ordered.word F (F.pack false 0) = _
    rw [Ordered.word_pack F false (Nat.zero_le _)]
    rfl
  have w : Ordered.word F d.toNat = F.inf + 1 + d.toNat := by
    change Ordered.word F (F.pack false d.toNat) = _
    rw [Ordered.word_pack F false h]
    rfl
  unfold ge gt Ordered.ordLe Ordered.ordLt
  rw [z, w]
  simp

theorem compare_nan' (h : isnan d = true) (s : Word) : ge d s = false ∧ gt d s = false := by
  have w : Ordered.word F d.toNat = 0 := Ordered.word_nan (of_decide_eq_true h)
  unfold ge gt Ordered.ordLe Ordered.ordLt
  rw [w]
  simp; omega

theorem add_zero (h : Good s) : add s 0#64 = s := by
  rcases good_cases h with ⟨f, -⟩ | rfl
  · exact add_small f (good_up h) rfl
  · decide +kernel

theorem fabs_val (a : Word) : val (fabs a) = ((val a).natAbs : Int) := by
  have m : a.toNat % F.sign < F.sign := Nat.mod_lt _ (by decide)
  rw [abs_val]
  unfold val signedVal
  rw [fabs_code, ite_eq_right (by omega), Nat.mod_eq_of_lt m]

theorem mul_fabs (h : isnan d = false) : mul (fabs d) (fabs d) = mul d d := by
  rcases word_cases d with f | rfl | rfl | n
  · have g : finite (fabs d) := by unfold finite; rw [fabs_code, Nat.mod_mod]; exact f
    apply BitVec.eq_of_toNat_eq
    rw [mul_code g g, mul_code f f, fabs_val, ← Int.natCast_mul, Int.natAbs_mul_self,
      Bool.xor_self, Bool.xor_self]
  · decide +kernel
  · decide +kernel
  · exact absurd n (not_nan h)

theorem negative_nonneg {v : Int} (h : 0 ≤ v) : negative v false = false := by
  simp [negative]; omega

theorem good_mul (h : isnan d = false) : Good (mul d d) := by
  rcases word_cases d with f | rfl | rfl | n
  · unfold Good
    rw [mul_code f f, Bool.xor_self, negative_nonneg (by
      rw [← Int.natAbs_mul_self]; exact Int.natCast_nonneg _)]
    exact (Grid.round_correct F (Product.positive F) _).1
  · unfold Good; decide +kernel
  · unfold Good; decide +kernel
  · exact absurd n (not_nan h)

theorem good_add (ha : Good a) (hb : Good b) : Good (add a b) := by
  have rp : read F posInf.toNat = .infinity false := by decide +kernel
  have inf : Good (BitVec.ofNat 64 (write F .nearest 0x7ff8000000000000 (.infinity false))) := by
    unfold Good; decide +kernel
  rcases good_cases ha with ⟨fa, sa⟩ | rfl <;> rcases good_cases hb with ⟨fb, sb⟩ | rfl
  · unfold Good
    have pa := (sign_val a).2 sa
    have pb := (sign_val b).2 sb
    rw [add_store fa fb, stored, sa, Bool.false_and, negative_nonneg (by omega)]
    exact (Grid.round_correct F (by decide) _).1
  · unfold add; rw [read_val fa, rp]; exact inf
  · unfold add; rw [read_val fb, rp]; exact inf
  · unfold Good; decide +kernel

/-! One column of one pair -/

/-- What the patch adds, for a column that counts and for one that does not -/
theorem dev_eq (d : Word) :
    (if ge (fabs d) 0#64 then 1 else 0) = (if isnan d then 0 else 1) ∧
    (if gt (fabs d) 0#64 then fabs d else 0#64) = if isnan d then 0#64 else fabs d := by
  cases h : isnan d
  · obtain ⟨g, p⟩ := compare (good_fabs h)
    refine ⟨by simp [g], ?_⟩
    by_cases z : 0 < (fabs d).toNat
    · simp [p.mpr z]
    · have e : fabs d = 0#64 := BitVec.eq_of_toNat_eq (by change _ = 0; omega)
      rw [e]
      simp
  · rw [← isnan_fabs] at h
    obtain ⟨g, p⟩ := compare_nan' h 0#64
    simp [g, p]

theorem squareNA_eq (s : Word × Nat) (g : Good s.1) (x y : Word) :
    squareNA s x y = euclidean s x y ∧ Good (euclidean s x y).1 := by
  unfold squareNA euclidean
  dsimp only
  rw [(dev_eq _).1, (dev_eq _).2]
  cases h : isnan (sub x y)
  · have b : (!isnan x && !isnan y) = true := by
      cases b : (!isnan x && !isnan y)
      · rw [nan_sub b] at h; exact absurd h (by decide)
      · rfl
    simp only [b, Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_fabs h]
    exact ⟨trivial, good_add g (good_mul h)⟩
  · have z : mul 0#64 0#64 = 0#64 := by decide +kernel
    simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, z, add_zero g, Nat.add_zero, ite_self]
    exact ⟨trivial, g⟩

theorem absoluteNA_eq (s : Word × Nat) (g : Good s.1) (x y : Word) :
    absoluteNA s x y = manhattan s x y ∧ Good (manhattan s x y).1 := by
  unfold absoluteNA manhattan
  dsimp only
  rw [(dev_eq _).1, (dev_eq _).2, isnan_fabs]
  cases h : isnan (sub x y)
  · have b : (!isnan x && !isnan y) = true := by
      cases b : (!isnan x && !isnan y)
      · rw [nan_sub b] at h; exact absurd h (by decide)
      · rfl
    simp only [b, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    exact ⟨trivial, good_add g (good_fabs h)⟩
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero g, Nat.add_zero, ite_self]
    exact ⟨trivial, g⟩

/-! All columns -/

/-- **With missing values, sums and counts are those of R's loop over the pair.** -/
theorem euclidean_na (x y : Nat → Word) (n : Nat) :
    serial squareNA x y 0 (0#64, 0) n = serial euclidean x y 0 (0#64, 0) n ∧
      Good (serial euclidean x y 0 (0#64, 0) n).1 := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih => rw [serial, serial, ih.1]; exact squareNA_eq _ ih.2 _ _

theorem manhattan_na (x y : Nat → Word) (n : Nat) :
    serial absoluteNA x y 0 (0#64, 0) n = serial manhattan x y 0 (0#64, 0) n ∧
      Good (serial manhattan x y 0 (0#64, 0) n).1 := by
  induction n with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih => rw [serial, serial, ih.1]; exact absoluteNA_eq _ ih.2 _ _

theorem finite_isnan (h : finite a) : isnan a = false := decide_eq_false (by
  unfold finite at h; omega)

/-- A difference of finite words is finite or infinite, never NaN. -/
theorem finite_sub (hx : finite x) (hy : finite y) : isnan (sub x y) = false := by
  apply decide_eq_false
  have fy := finite_neg hy
  unfold sub
  rw [add_store hx fy, stored]
  have le := (Grid.round_correct F (by decide : 0 < 1) (val x + val (neg y)).natAbs).1
  rw [(Format.packed _ (Nat.lt_of_le_of_lt le F.room)).1]
  omega

/-- **Where both rows are finite every column counts**, and the block without counts has the sum. -/
theorem finite_rows (x y : Nat → Word) (n : Nat) (hx : ∀ k < n, finite (x k))
    (hy : ∀ k < n, finite (y k)) :
    serial euclidean x y 0 (0#64, 0) n = (serial square x y 0 0#64 n, n) ∧
      serial manhattan x y 0 (0#64, 0) n = (serial absolute x y 0 0#64 n, n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨e, m⟩ := ih (fun k h => hx k (by omega)) (fun k h => hy k (by omega))
    have fx := hx n (by omega)
    have fy := hy n (by omega)
    rw [serial, serial, serial, serial, e, m, Nat.zero_add]
    simp [euclidean, manhattan, square, absolute, isnan_fabs, finite_isnan fx, finite_isnan fy,
      finite_sub fx fy]

/-- **The maximum is `-DBL_MAX` exactly if no column counted**, and else R's maximum. -/
theorem maximum_eq (x y : Nat → Word) (n : Nat) :
    serial largest x y 0 lowest n = (serial maximum x y 0 (lowest, 0) n).1 ∧
      ((serial maximum x y 0 (lowest, 0) n).2 = 0 ↔ serial largest x y 0 lowest n = lowest) := by
  suffices h : serial largest x y 0 lowest n = (serial maximum x y 0 (lowest, 0) n).1 ∧
      ((serial maximum x y 0 (lowest, 0) n).2 = 0 ∧ serial largest x y 0 lowest n = lowest ∨
        0 < (serial maximum x y 0 (lowest, 0) n).2 ∧ Good (serial largest x y 0 lowest n)) by
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨a, b⟩ | ⟨a, b⟩
    · simp [a, b]
    · constructor
      · omega
      · intro e
        rw [e] at b
        exact absurd b (by unfold Good; decide)
  induction n with
  | zero => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | succ n ih =>
    rw [serial, serial, Nat.zero_add]
    generalize serial largest x y 0 lowest n = s at ih ⊢
    generalize serial maximum x y 0 (lowest, 0) n = t at ih ⊢
    obtain ⟨t, c⟩ := t
    obtain ⟨e, ih⟩ := ih
    dsimp only at e ih
    subst e
    unfold largest maximum
    dsimp only
    rw [isnan_fabs]
    cases h : isnan (sub (x n) (y n))
    · have b : (!isnan (x n) && !isnan (y n)) = true := by
        cases b : (!isnan (x n) && !isnan (y n))
        · rw [nan_sub b] at h; exact absurd h (by decide)
        · rfl
      simp only [b, Bool.not_false, ↓reduceIte, true_and]
      refine .inr ⟨by omega, ?_⟩
      have g := good_fabs h
      rcases ih with ⟨-, rfl⟩ | ⟨-, gs⟩
      · have w : gt (fabs (sub (x n) (y n))) lowest = true := by
          have l : Ordered.word F lowest.toNat = 2 := by decide +kernel
          have w : Ordered.word F (fabs (sub (x n) (y n))).toNat =
              F.inf + 1 + (fabs (sub (x n) (y n))).toNat := by
            change Ordered.word F (F.pack false (fabs (sub (x n) (y n))).toNat) = _
            rw [Ordered.word_pack F false g]
            rfl
          unfold gt Ordered.ordLt
          rw [l, w]
          have : 1 < F.inf := by decide
          simp; omega
        rw [w]
        exact g
      · split
        · exact g
        · exact gs
    · have w := (compare_nan' (d := fabs (sub (x n) (y n))) (by rw [isnan_fabs]; exact h) s).2
      simp only [w, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self, true_and]
      exact ih

/-- **A block of pairs side by side**: lane `r` meets row `i r` with row `j r`, column after column. -/
theorem block (m : Nat → Nat → Word) (i j : Nat → Nat) (nc r : Nat) :
    columns squareNA (fun k r => m (i r) k) (fun k r => m (j r) k) (fun _ => (0#64, 0)) nc r =
      serial euclidean (m (i r)) (m (j r)) 0 (0#64, 0) nc := by
  rw [columns_serial squareNA (w := nc) (start := 0) (x := fun r => m (i r)) (y := fun r => m (j r))
    _ nc (Nat.le_refl _) (fun c _ => by rw [Nat.zero_add]) (fun c _ => by rw [Nat.zero_add])]
  exact (euclidean_na _ _ nc).1

/-! The place of a pair in the result -/

/-- `ij` when R's outer loop comes to `j`: each `j` before stored the rows `j + 1`, …, `nr - 1`. -/
def stored' (nr : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => stored' nr j + (nr - (j + 1))

/-- `first = J * (nr - 1) - J * (J - 1) / 2` in the patch -/
theorem first_eq (nr J : Nat) (h : J ≤ nr) : J * (nr - 1) - J * (J - 1) / 2 = stored' nr J ∧
    J * (J - 1) / 2 ≤ J * (nr - 1) := by
  induction J with
  | zero => simp [stored']
  | succ J ih =>
    obtain ⟨e, le⟩ := ih (by omega)
    have p : (J + 1) * (J + 1 - 1) = J * (J - 1) + 2 * J := by
      cases J with
      | zero => rfl
      | succ k => simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]; omega
    have q : (J + 1) * (nr - 1) = J * (nr - 1) + (nr - 1) := Nat.succ_mul _ _
    rw [stored', p, q, ← e]
    omega

/-- On the diagonal the loop over `i` starts at `FIRST(j)`, which leaves out no row after `j`. -/
theorem first_row (j : Nat) : (j + 1) / 8 * 8 ≤ j + 1 := Nat.div_mul_le_self _ _

/-- `ABSOLUTE_NA` with `dev > 0` for the count loses the columns where both rows are equal. -/
example : (serial (fun s x y => (s.1, s.2 + if gt (fabs (sub x y)) 0#64 then 1 else 0))
    (fun _ => one) (fun _ => one) 0 (0#64, 0) 1).2 ≠
    (serial manhattan (fun _ => one) (fun _ => one) 0 (0#64, 0) 1).2 := by decide +kernel

end AsIf.Optimizations.DistBlocks
