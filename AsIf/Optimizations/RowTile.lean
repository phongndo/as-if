/-!
Several serial folds side by side, as in `benchmarks/duckdb/array_tile.hpp`.
A vector operation acts on each lane alone, so lane `r` performs the steps of
row `r`. A step is any function of a state and two elements. So the result
holds for floating-point sums, with fused products or without, in every
rounding mode. The model covers the shuffles as written, the order of the
steps, the rest after the last square, and the norm that is summed once. It
does not cover the C++ around them: loads, prefetches, row pointers, targets.
-/

namespace AsIf.Optimizations.RowTile

variable {α β σ : Type}

/-- `__builtin_shufflevector(a, b, places)` for vectors of `n` lanes. -/
def shuffle (n : Nat) (a b : Nat → α) (places : List Nat) (lane : Nat) : α :=
  let k := places.getD lane 0
  if k < n then a k else b (k - n)

/-- Row `r` of the result is column `r` of the argument, for a square of `n`. -/
def IsTranspose (n : Nat) (t : (Nat → Nat → α) → Nat → Nat → α) : Prop :=
  ∀ v, ∀ c < n, ∀ r < n, t v c r = v r c

/-- Two rows of `DOUBLE`, SSE2 -/
def double2 (v : Nat → Nat → α) : Nat → Nat → α
  | 0 => shuffle 2 (v 0) (v 1) [0, 2]
  | _ => shuffle 2 (v 0) (v 1) [1, 3]

/-- Four rows of `DOUBLE`, AVX -/
def double4 (v : Nat → Nat → α) : Nat → Nat → α :=
  let a := shuffle 4 (v 0) (v 1) [0, 4, 2, 6]
  let b := shuffle 4 (v 0) (v 1) [1, 5, 3, 7]
  let c := shuffle 4 (v 2) (v 3) [0, 4, 2, 6]
  let d := shuffle 4 (v 2) (v 3) [1, 5, 3, 7]
  fun
    | 0 => shuffle 4 a c [0, 1, 4, 5]
    | 1 => shuffle 4 b d [0, 1, 4, 5]
    | 2 => shuffle 4 a c [2, 3, 6, 7]
    | _ => shuffle 4 b d [2, 3, 6, 7]

/-- Four rows of `FLOAT`, SSE2 -/
def float4 (v : Nat → Nat → α) : Nat → Nat → α :=
  let a := shuffle 4 (v 0) (v 1) [0, 4, 1, 5]
  let b := shuffle 4 (v 0) (v 1) [2, 6, 3, 7]
  let c := shuffle 4 (v 2) (v 3) [0, 4, 1, 5]
  let d := shuffle 4 (v 2) (v 3) [2, 6, 3, 7]
  fun
    | 0 => shuffle 4 a c [0, 1, 4, 5]
    | 1 => shuffle 4 a c [2, 3, 6, 7]
    | 2 => shuffle 4 b d [0, 1, 4, 5]
    | _ => shuffle 4 b d [2, 3, 6, 7]

/-- One half of `float8`, for the four rows from `h` on -/
def half8 (v : Nat → Nat → α) (h : Nat) : Nat → Nat → α :=
  let a := shuffle 8 (v h) (v (h + 1)) [0, 8, 1, 9, 4, 12, 5, 13]
  let b := shuffle 8 (v h) (v (h + 1)) [2, 10, 3, 11, 6, 14, 7, 15]
  let c := shuffle 8 (v (h + 2)) (v (h + 3)) [0, 8, 1, 9, 4, 12, 5, 13]
  let d := shuffle 8 (v (h + 2)) (v (h + 3)) [2, 10, 3, 11, 6, 14, 7, 15]
  fun
    | 0 => shuffle 8 a c [0, 1, 8, 9, 4, 5, 12, 13]
    | 1 => shuffle 8 a c [2, 3, 10, 11, 6, 7, 14, 15]
    | 2 => shuffle 8 b d [0, 1, 8, 9, 4, 5, 12, 13]
    | _ => shuffle 8 b d [2, 3, 10, 11, 6, 7, 14, 15]

/-- Eight rows of `FLOAT`, AVX -/
def float8 (v : Nat → Nat → α) (c : Nat) : Nat → α :=
  if c < 4 then shuffle 8 (half8 v 0 c) (half8 v 4 c) [0, 1, 2, 3, 8, 9, 10, 11]
  else shuffle 8 (half8 v 0 (c - 4)) (half8 v 4 (c - 4)) [4, 5, 6, 7, 12, 13, 14, 15]

theorem transpose2 : IsTranspose (α := α) 2 double2 := by
  intro v c hc r hr
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  all_goals obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
  all_goals rfl

theorem transpose4 : IsTranspose (α := α) 4 double4 ∧ IsTranspose (α := α) 4 float4 := by
  constructor <;> intro v c hc r hr
  all_goals obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals rfl

theorem transpose8 : IsTranspose (α := α) 8 float8 := by
  intro v c hc r hr
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  all_goals obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  all_goals rfl

/-- The planted defect `a swapped lane` of `tests/kernels/array_tile.py` is no transpose. -/
theorem swapped : ¬ IsTranspose (α := Nat) 2 fun v c =>
    if c = 0 then shuffle 2 (v 0) (v 1) [2, 0] else shuffle 2 (v 0) (v 1) [1, 3] := by
  intro h
  exact absurd (h (fun r c => 2 * r + c) 0 (by decide) 0 (by decide)) (by decide)

/-- The scalar loop over the elements `from`, …, `from + n - 1` of one row -/
def serial (step : σ → α → β → σ) (x : Nat → α) (y : Nat → β) (start : Nat) (s : σ) : Nat → σ
  | 0 => s
  | n + 1 => step (serial step x y start s n) (x (start + n)) (y (start + n))

theorem serial_add (step : σ → α → β → σ) (x : Nat → α) (y : Nat → β) (start : Nat) (s : σ)
    (m n : Nat) :
    serial step x y start s (m + n) = serial step x y (start + m) (serial step x y start s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, serial, ih, serial, Nat.add_assoc]

/-- One vector step: each lane alone -/
def lanes (step : σ → α → β → σ) (s : Nat → σ) (x : Nat → α) (y : Nat → β) (r : Nat) : σ :=
  step (s r) (x r) (y r)

/-- The columns `0`, …, `n - 1` of one square, in this order -/
def columns (step : σ → α → β → σ) (xs : Nat → Nat → α) (ys : Nat → Nat → β) (s : Nat → σ) :
    Nat → Nat → σ
  | 0 => s
  | n + 1 => lanes step (columns step xs ys s n) (xs n) (ys n)

/-- `Fold` for one square of rows: whole blocks of `w` elements, whose columns come from
`xs` and `ys`, then the rest one by one. `x r i` is element `i` of row `r`. -/
def blocks (step : σ → α → β → σ) (w : Nat) (xs : Nat → Nat → Nat → α) (ys : Nat → Nat → Nat → β)
    (s : Nat → σ) : Nat → Nat → σ
  | 0 => s
  | k + 1 => columns step (xs (k * w)) (ys (k * w)) (blocks step w xs ys s k) w

def fold (step : σ → α → β → σ) (w : Nat) (xs : Nat → Nat → Nat → α) (ys : Nat → Nat → Nat → β)
    (x : Nat → Nat → α) (y : Nat → Nat → β) (s : Nat → σ) (size : Nat) : Nat → σ :=
  columns step (fun c r => x r (size / w * w + c)) (fun c r => y r (size / w * w + c))
    (blocks step w xs ys s (size / w)) (size % w)

/-- `xs i` holds the columns `i`, …, `i + w - 1` of the rows `x`. -/
def Columns (w : Nat) (xs : Nat → Nat → Nat → α) (x : Nat → Nat → α) : Prop :=
  ∀ i, ∀ c < w, ∀ r < w, xs i c r = x r (i + c)

/-- Loads of each row, then a transpose -/
theorem columns_transpose {w : Nat} {t : (Nat → Nat → α) → Nat → Nat → α} (ht : IsTranspose w t)
    (x : Nat → Nat → α) : Columns w (fun i => t fun r c => x r (i + c)) x :=
  fun _ c hc r hr => ht _ c hc r hr

/-- A row that is the same for all lanes needs no transpose. -/
theorem columns_fill (w : Nat) (y : Nat → α) :
    Columns w (fun i c _ => y (i + c)) (fun _ => y) :=
  fun _ _ _ _ _ => rfl

theorem columns_serial (step : σ → α → β → σ) {w start : Nat} {xs : Nat → Nat → α}
    {ys : Nat → Nat → β} {x : Nat → Nat → α} {y : Nat → Nat → β} (s : Nat → σ) {r : Nat} (n : Nat)
    (hn : n ≤ w) (hx : ∀ c < w, xs c r = x r (start + c)) (hy : ∀ c < w, ys c r = y r (start + c)) :
    columns step xs ys s n r = serial step (x r) (y r) start (s r) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [columns, lanes, ih (by omega), hx n (by omega), hy n (by omega), serial]

/-- **Every lane ends with the state of the scalar loop over its own row**, for any step,
width, start and number of elements. -/
theorem fold_eq (step : σ → α → β → σ) {w : Nat} {xs : Nat → Nat → Nat → α}
    {ys : Nat → Nat → Nat → β} {x : Nat → Nat → α} {y : Nat → Nat → β} (hx : Columns w xs x)
    (hy : Columns w ys y) (s : Nat → σ) (size : Nat) {r : Nat} (hr : r < w) :
    fold step w xs ys x y s size r = serial step (x r) (y r) 0 (s r) size := by
  have whole : ∀ k, blocks step w xs ys s k r = serial step (x r) (y r) 0 (s r) (k * w) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      rw [blocks, columns_serial step _ w (Nat.le_refl w) (fun c hc => hx _ c hc r hr)
        (fun c hc => hy _ c hc r hr), ih, Nat.succ_mul, serial_add, Nat.zero_add]
  rw [fold, columns_serial step (w := size % w) _ _ (Nat.le_refl _) (fun _ _ => rfl)
    (fun _ _ => rfl), whole]
  have h := serial_add step (x r) (y r) 0 (s r) (size / w * w) (size % w)
  rw [Nat.zero_add, Nat.div_add_mod'] at h
  exact h.symm

/-- The four squares of the header, with a second column of rows or one fixed row -/
theorem tiles (step : σ → α → α → σ) (x y : Nat → Nat → α) (q : Nat → α) (s : Nat → σ) (size : Nat) :
    (∀ w t, (w, t) ∈ [(2, double2), (4, double4), (4, float4), (8, float8 (α := α))] → ∀ r < w,
      fold step w (fun i => t fun r c => x r (i + c)) (fun i => t fun r c => y r (i + c)) x y s size r
        = serial step (x r) (y r) 0 (s r) size ∧
      fold step w (fun i => t fun r c => x r (i + c)) (fun i c _ => q (i + c)) x (fun _ => q) s size r
        = serial step (x r) q 0 (s r) size) := by
  intro w t h r hr
  have ht : IsTranspose w t := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact transpose2
    · exact transpose4.1
    · exact transpose4.2
    · exact transpose8
  exact ⟨fold_eq step (columns_transpose ht x) (columns_transpose ht y) s size hr,
    fold_eq step (columns_transpose ht x) (columns_fill w q) s size hr⟩

/-- The three sums of the cosine. `add s x y` is `s + x * y`, fused or not. -/
def cosine (add : σ → α → α → σ) (s : σ × σ × σ) (x y : α) : σ × σ × σ :=
  (add s.1 x y, add s.2.1 x x, add s.2.2 y y)

/-- Three separate loops give the same sums. So the norm of a fixed row can be summed once. -/
theorem cosine_eq (add : σ → α → α → σ) (x y : Nat → α) (start : Nat) (s : σ × σ × σ) (n : Nat) :
    serial (cosine add) x y start s n = (serial add x y start s.1 n,
      serial add x x start s.2.1 n, serial add y y start s.2.2 n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [serial, ih]; rfl

/-- A fixed left row is passed as the right one. That needs a step that takes its two
elements in any order. IEEE sums of products and of squared differences do, up to the
sign and payload of a NaN. The header computes rows with a NaN result again. -/
theorem swap (step : σ → α → α → σ) (h : ∀ s x y, step s x y = step s y x) (x y : Nat → α)
    (start : Nat) (s : σ) (n : Nat) : serial step x y start s n = serial step y x start s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [serial, ih, h, serial]

end AsIf.Optimizations.RowTile
