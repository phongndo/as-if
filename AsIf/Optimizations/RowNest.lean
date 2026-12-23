import AsIf.Optimizations.RowTile

/-!
Rows of a loop nest side by side, as `llvm/RowNest.cpp` emits them. `RowTile` has
the lanes of one square and its shuffles as DuckDB's vectors need them. This module
adds what a compiler pass needs on top:

- `transposed`: log2 rounds of one shuffle transpose every square of a wider vector.
- `kernel`: each lane ends with the state of the scalar loop over its own row, for any
  step, any number of lanes and any number of columns.
- `tiled_eq`: tiles of any sizes, with the last one moved back to end at the last row,
  and the rest of the outer body row by row, give what the source gives.
- `covers`, `apart`, `own`: the tests on entry, with addresses modulo 2^64.
- `narrow`: an index computed in fewer bits is the wide one if its extremes fit.
- `row_nest`: all of it together.

A step is any function, so the results hold for floating point in every rounding mode,
with fused products or without. Not covered: the C++ of the pass, poison, the sign and
payload of a NaN, which LLVM leaves open, and the instructions that LLVM selects.
-/

namespace AsIf.Optimizations.RowNest
open RowTile

variable {α β σ κ V : Type}

/-! ### The transpose -/

/-- The mask of one shuffle of `Kernel::transpose`, for the half `h` (0 or 1) -/
def mask (side width h l : Nat) : Nat :=
  l / side * side + h * (side / 2) + l % side / 2 + l % 2 * width

/-- One round: vector `k` of the result -/
def round (side width : Nat) (v : Nat → Nat → α) (k : Nat) : Nat → α :=
  shuffle width (v (k / 2)) (v (k / 2 + side / 2)) ((List.range width).map (mask side width (k % 2)))

def rounds (side width : Nat) (v : Nat → Nat → α) : Nat → Nat → Nat → α
  | 0 => v
  | n + 1 => round side width (rounds side width v n)

/-- Where one round finds lane `p.2` of vector `p.1`, inside a square -/
def origin (side : Nat) (p : Nat × Nat) : Nat × Nat :=
  (p.1 / 2 + p.2 % 2 * (side / 2), p.1 % 2 * (side / 2) + p.2 / 2)

def origins (side : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => origins side n (origin side p)

/-- One round moves lanes inside a square as `origin` says, in each of the `Q` squares. -/
theorem round_at {half q Q : Nat} (h0 : 0 < half) (hq : q < Q) (v : Nat → Nat → α) {k l : Nat}
    (hl : l < 2 * half) :
    round (2 * half) (Q * (2 * half)) v k (q * (2 * half) + l) =
      v (origin (2 * half) (k, l)).1 (q * (2 * half) + (origin (2 * half) (k, l)).2) := by
  have h2 : 2 * half / 2 = half := by omega
  have room : q * (2 * half) + 2 * half ≤ Q * (2 * half) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  have hd : (q * (2 * half) + l) / (2 * half) = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]
  have hm : (q * (2 * half) + l) % (2 * half) = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have he : (q * (2 * half) + l) % 2 = l % 2 := by
    rw [show q * (2 * half) = 2 * (q * half) by rw [Nat.mul_left_comm]]; omega
  have hb : k % 2 * half + l / 2 < 2 * half := by
    rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;> omega
  simp only [round, shuffle, origin, h2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, mask, hd, hm, he, h2]
  rcases (by omega : l % 2 = 0 ∨ l % 2 = 1) with h | h
  · rw [h, ite_eq_left (by omega)]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
  · rw [h, ite_eq_right (by omega)]
    simp only [Nat.one_mul]
    congr 1
    omega

theorem rounds_at {half q Q : Nat} (h0 : 0 < half) (hq : q < Q) (v : Nat → Nat → α) (n : Nat)
    {k l : Nat} (hk : k < 2 * half) (hl : l < 2 * half) :
    rounds (2 * half) (Q * (2 * half)) v n k (q * (2 * half) + l) =
      v (origins (2 * half) n (k, l)).1 (q * (2 * half) + (origins (2 * half) n (k, l)).2) := by
  induction n generalizing k l with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * half / 2 = half := by omega
    rw [rounds, round_at h0 hq _ hl]
    refine ih ?_ ?_ <;> simp only [origin, h2]
    · rcases (by omega : l % 2 = 0 ∨ l % 2 = 1) with h | h <;> rw [h] <;> omega
    · rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;> omega

/-- Half the side of a square and the number of rounds: bytes, 16, 32 and 64 bits in 128 -/
def squares : List (Nat × Nat) := [(8, 4), (4, 3), (2, 2), (1, 1)]

theorem origins_swap : ∀ s ∈ squares, ∀ k < 2 * s.1, ∀ l < 2 * s.1,
    origins (2 * s.1) s.2 (k, l) = (l, k) := by decide

/-- **All rounds transpose each square**, for vectors of any number `Q` of squares. -/
theorem transposed {half n q Q : Nat} (hs : (half, n) ∈ squares) (hq : q < Q)
    (v : Nat → Nat → α) {c r : Nat} (hc : c < 2 * half) (hr : r < 2 * half) :
    rounds (2 * half) (Q * (2 * half)) v n c (q * (2 * half) + r) = v r (q * (2 * half) + c) := by
  have h0 : 0 < half := by simp [squares] at hs; omega
  rw [rounds_at h0 hq v n hc hr, origins_swap _ hs c hc r hr]

/-- One square alone, in the words of `RowTile` -/
theorem rounds_transpose {half n : Nat} (hs : (half, n) ∈ squares) :
    IsTranspose (α := α) (2 * half) fun v => rounds (2 * half) (1 * (2 * half)) v n := by
  intro v c hc r hr
  have h := transposed hs (Nat.zero_lt_one) v hc hr
  rwa [Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h

/-- `Kernel::read` for a load that follows its row: vector `k` holds a part of row `k` and of
every row a multiple of the side behind it. `x r j` is what row `r` loads in column `j`. -/
def rowwise (side n Q : Nat) (x : Nat → Nat → α) (j c : Nat) : Nat → α :=
  rounds side (Q * side) (fun k l => x (l / side * side + k) (j + l % side)) n c

/-- The same for a loop that falls through memory. The vectors are loaded from their lowest
address, which is the last column, and used in the opposite order. -/
def falling (side n Q : Nat) (x : Nat → Nat → α) (j c : Nat) : Nat → α :=
  rounds side (Q * side) (fun k l => x (l / side * side + k) (j + (side - 1 - l % side))) n
    (side - 1 - c)

theorem rowwise_eq {half n Q : Nat} (hs : (half, n) ∈ squares) (x : Nat → Nat → α)
    (j : Nat) {c r : Nat} (hc : c < 2 * half) (hr : r < Q * (2 * half)) :
    rowwise (2 * half) n Q x j c r = x r (j + c) ∧
      falling (2 * half) n Q x j c r = x r (j + c) := by
  have h0 : 0 < 2 * half := by omega
  have hq : r / (2 * half) < Q := (Nat.div_lt_iff_lt_mul h0).2 hr
  have hl := Nat.mod_lt r h0
  have split : r = r / (2 * half) * (2 * half) + r % (2 * half) := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod r _).symm
  have div {l : Nat} (hl : l < 2 * half) :
      (r / (2 * half) * (2 * half) + l) / (2 * half) = r / (2 * half) := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt hl, Nat.zero_add]
  have mod {l : Nat} (hl : l < 2 * half) :
      (r / (2 * half) * (2 * half) + l) % (2 * half) = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  constructor
  · conv => lhs; rw [split]
    rw [rowwise, transposed hs hq _ hc hl, div hc, mod hc, ← split]
  · have hc' : 2 * half - 1 - c < 2 * half := by omega
    conv => lhs; rw [split]
    rw [falling, transposed hs hq _ hc' hl, div hc', mod hc', ← split,
      show 2 * half - 1 - (2 * half - 1 - c) = c by omega]

/-! ### One tile -/

/-- **Each lane ends with the state of the scalar loop over its own row**: `w` columns at a
time, then the rest one by one, for any number of lanes. `x r j` is all that row `r` loads in
column `j`, `y` all that the rows share. -/
theorem kernel (step : σ → α → β → σ) {w : Nat} {xs : Nat → Nat → Nat → α}
    {ys : Nat → Nat → Nat → β} {x : Nat → Nat → α} {y : Nat → Nat → β} (s : Nat → σ) (size : Nat)
    {r : Nat} (hx : ∀ i, ∀ c < w, xs i c r = x r (i + c))
    (hy : ∀ i, ∀ c < w, ys i c r = y r (i + c)) :
    fold step w xs ys x y s size r = serial step (x r) (y r) 0 (s r) size := by
  have whole : ∀ k, blocks step w xs ys s k r = serial step (x r) (y r) 0 (s r) (k * w) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ k ih =>
      rw [blocks, columns_serial step _ w (Nat.le_refl w) (hx _) (hy _), ih, Nat.succ_mul,
        serial_add, Nat.zero_add]
  rw [fold, columns_serial step (w := size % w) _ _ (Nat.le_refl _) (fun _ _ => rfl)
    (fun _ _ => rfl), whole]
  have h := serial_add step (x r) (y r) 0 (s r) (size / w * w) (size % w)
  rw [Nat.zero_add, Nat.div_add_mod'] at h
  exact h.symm

/-! ### The order of the rows

`μ` is everything that the outer loop changes: memory and carried values. `inner m i` is the
final state of the inner loop of row `i` started in `m`. `rest i s m` is the rest of the
outer body of row `i`. -/

variable {μ : Type}

/-- The source: `n` rows from `row` on, one after the other -/
def source (inner : μ → Nat → σ) (rest : Nat → σ → μ → μ) (row : Nat) (m : μ) : Nat → μ
  | 0 => m
  | n + 1 => rest (row + n) (inner (source inner rest row m n) (row + n))
      (source inner rest row m n)

/-- The rest of the outer body for `n` rows, with the states taken from the lanes `s` of a
tile whose first lane is row `base` -/
def epilogue (rest : Nat → σ → μ → μ) (s : Nat → σ) (base row : Nat) (m : μ) : Nat → μ
  | 0 => m
  | n + 1 => rest (row + n) (s (row + n - base)) (epilogue rest s base row m n)

/-- The loop over tiles. `size row` is the number of rows of the kernel that is picked at
`row`. `lanes size m base` are the states that it computes for the rows from `base` on. -/
def tiled (lanes : Nat → μ → Nat → Nat → σ) (rest : Nat → σ → μ → μ) (size : Nat → Nat) (rows : Nat) :
    Nat → Nat → μ → μ
  | 0, _, m => m
  | fuel + 1, row, m =>
    if row = rows then m
    else
      let base := min row (rows - size row)
      let stop := base + size row
      tiled lanes rest size rows fuel stop
        (epilogue rest (lanes (size row) m base) base row m (stop - row))

theorem source_add (inner : μ → Nat → σ) (rest : Nat → σ → μ → μ) (row : Nat) (m : μ) (a b : Nat) :
    source inner rest row m (a + b) =
      source inner rest (row + a) (source inner rest row m a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, source, ih, source, Nat.add_assoc]

/-- No row before `j` in its tile changes what the inner loop of row `j` reads. -/
theorem source_keeps {inner : μ → Nat → σ} {rest : Nat → σ → μ → μ} {rows most : Nat}
    (keeps : ∀ i j s m, i < j → j < i + most → j < rows → inner (rest i s m) j = inner m j)
    {row j : Nat} (hj : j < row + most) (hr : j < rows) (m : μ) (n : Nat) (hn : row + n ≤ j) :
    inner (source inner rest row m n) j = inner m j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [source, keeps _ _ _ _ (by omega) (by omega) hr, ih (by omega)]

/-- **Tiles give what the source gives**, for any choice of kernels up to `most` rows. The
last tile ends at the last row, so it may compute rows again that are done. `lanes` need not
be right for those: their lanes are not used. -/
theorem tiled_eq {lanes : Nat → μ → Nat → Nat → σ} {inner : μ → Nat → σ} {rest : Nat → σ → μ → μ}
    {size : Nat → Nat} {rows most : Nat}
    (keeps : ∀ i j s m, i < j → j < i + most → j < rows → inner (rest i s m) j = inner m j)
    (sizes : ∀ row < rows, 0 < size row ∧ size row ≤ most ∧ size row ≤ rows)
    (right : ∀ m row, row < rows → ∀ l < size row,
      lanes (size row) m (min row (rows - size row)) l = inner m (min row (rows - size row) + l))
    (fuel row : Nat) (m : μ) (hrow : row ≤ rows) (enough : rows - row ≤ fuel) :
    tiled lanes rest size rows fuel row m = source inner rest row m (rows - row) := by
  induction fuel generalizing row m with
  | zero => rw [show rows - row = 0 by omega]; rfl
  | succ fuel ih =>
    rw [tiled]
    split
    · next h => rw [h, Nat.sub_self]; rfl
    · next h =>
      have hlt : row < rows := by omega
      obtain ⟨pos, small, fits⟩ := sizes row hlt
      have right := right m row hlt
      simp only
      generalize hb : min row (rows - size row) = base at right ⊢
      have tile : ∀ n, n ≤ base + size row - row →
          epilogue rest (lanes (size row) m base) base row m n = source inner rest row m n := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ihn =>
          intro hn
          rw [epilogue, source, ihn (by omega), right _ (by omega),
            show base + (row + n - base) = row + n by omega,
            source_keeps keeps (by omega) (by omega) m n (Nat.le_refl _)]
      rw [tile _ (Nat.le_refl _), ih _ _ (by omega) (by omega),
        show rows - row = (base + size row - row) + (rows - (base + size row)) by omega,
        source_add, show row + (base + size row - row) = base + size row by omega]

/-! ### The tests on entry

Addresses are integers modulo 2^64. `span` is what the pass computes for one direction,
`count` iterations after the first with the signed step `step`. -/

abbrev word : Int := 2 ^ 64

/-- One load or store: `start + i * outer + j * inner` in iteration `(i, j)`, `size` bytes -/
structure Access where
  start : Int
  outer : Int
  inner : Int
  size : Int

/-- The address of byte `k` -/
def Access.byte (a : Access) (i j k : Int) : Int := (a.start + i * a.outer + j * a.inner + k) % word

/-- The product does not leave 64 signed bits, and `(p + 2^61) mod 2^64 < 2^62`. -/
def small (count step : Int) : Prop :=
  (-2 ^ 63 ≤ count * step ∧ count * step < 2 ^ 63) ∧ (count * step + 2 ^ 61) % word < 2 ^ 62

def Access.low (a : Access) (rows cols : Int) : Int :=
  (a.start + (min (rows * a.outer) 0 + min (cols * a.inner) 0)) % word

def Access.high (a : Access) (rows cols : Int) : Int :=
  (a.start + (a.size + max (rows * a.outer) 0 + max (cols * a.inner) 0)) % word

/-- `Tiling::bytes`: no product is large, and neither end wraps around -/
def Access.good (a : Access) (rows cols : Int) : Prop :=
  small rows a.outer ∧ small cols a.inner ∧ a.low rows cols ≤ a.start ∧ a.start < a.high rows cols

theorem between {i n s : Int} (h0 : 0 ≤ i) (hn : i ≤ n) :
    min (n * s) 0 ≤ i * s ∧ i * s ≤ max (n * s) 0 := by
  by_cases hs : 0 ≤ s
  · have a := Int.mul_le_mul_of_nonneg_right hn hs
    have b := Int.mul_nonneg h0 hs
    omega
  · have a := Int.mul_le_mul_of_nonpos_right hn (by omega : s ≤ 0)
    have b := Int.mul_nonneg h0 (by omega : 0 ≤ -s)
    rw [Int.mul_neg] at b
    omega

/-- Every byte that the access touches in the nest lies in the range, which does not wrap. -/
theorem covers {a : Access} {rows cols : Int} (h : a.good rows cols)
    (hs : 0 ≤ a.start ∧ a.start < word) (hz : 0 < a.size ∧ a.size ≤ 2 ^ 32) {i j k : Int}
    (hi : 0 ≤ i ∧ i ≤ rows) (hj : 0 ≤ j ∧ j ≤ cols) (hk : 0 ≤ k ∧ k < a.size) :
    a.low rows cols ≤ a.byte i j k ∧ a.byte i j k < a.high rows cols := by
  obtain ⟨⟨r1, r2⟩, ⟨c1, c2⟩, h1, h2⟩ := h
  have bi := between (s := a.outer) hi.1 hi.2
  have bj := between (s := a.inner) hj.1 hj.2
  unfold Access.byte Access.low Access.high word at *
  generalize rows * a.outer = R at *
  generalize cols * a.inner = C at *
  generalize i * a.outer = p at *
  generalize j * a.inner = q at *
  omega

/-- `Tiling::allowed`: one range ends before the other begins. Then no byte of one access is
a byte of the other, in any two iterations. -/
def clear (w r : Access) (rows cols : Int) : Prop :=
  w.good rows cols ∧ r.good rows cols ∧
    (w.high rows cols ≤ r.low rows cols ∨ r.high rows cols ≤ w.low rows cols)

theorem apart {w r : Access} {rows cols : Int} (h : clear w r rows cols)
    (hw : 0 ≤ w.start ∧ w.start < word) (hr : 0 ≤ r.start ∧ r.start < word)
    (zw : 0 < w.size ∧ w.size ≤ 2 ^ 32) (zr : 0 < r.size ∧ r.size ≤ 2 ^ 32) {i j k i' j' k' : Int}
    (hi : 0 ≤ i ∧ i ≤ rows) (hj : 0 ≤ j ∧ j ≤ cols) (hk : 0 ≤ k ∧ k < w.size)
    (hi' : 0 ≤ i' ∧ i' ≤ rows) (hj' : 0 ≤ j' ∧ j' ≤ cols) (hk' : 0 ≤ k' ∧ k' < r.size) :
    w.byte i j k ≠ r.byte i' j' k' := by
  have a := covers h.1 hw zw hi hj hk
  have b := covers h.2.1 hr zr hi' hj' hk'
  have c := h.2.2
  omega

/-- `y[i] = y[i] + ...`: the same place for the load and the store of a row, no other test -/
def own (w r : Access) : Prop :=
  w.start = r.start ∧ w.outer = r.outer ∧ w.inner = 0 ∧ r.inner = 0 ∧
    max w.size r.size ≤ max w.outer (-w.outer) ∧ max w.outer (-w.outer) < 2 ^ 48

/-- Rows of one tile do not meet there, not even modulo 2^64. -/
theorem own_apart {w r : Access} (h : own w r) {i i' j j' k k' : Int} (hi : i < i')
    (near : i' < i + 16) (hk : 0 ≤ k ∧ k < w.size) (hk' : 0 ≤ k' ∧ k' < r.size) :
    w.byte i j k ≠ r.byte i' j' k' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨d, hd, rfl⟩ : ∃ d : Int, (1 ≤ d ∧ d ≤ 15) ∧ i' = i + d := ⟨i' - i, by omega, by omega⟩
  unfold Access.byte word
  rw [h3, h4, ← h1, ← h2, Int.add_mul, Int.mul_zero, Int.mul_zero]
  have near := between (s := w.outer) (by omega : 0 ≤ d - 1) (by omega : d - 1 ≤ 14)
  rw [Int.sub_mul, Int.one_mul] at near
  generalize i * w.outer = p
  generalize d * w.outer = q at *
  intro same
  have e : (q + k' - k) % 2 ^ 64 = 0 := by omega
  omega

/-! ### An index in fewer bits -/

/-- `Tiling::stays` for an index of `bits` bits, sign- or zero-extended -/
def least (bits : Nat) (signed : Bool) : Int := if signed then -2 ^ (bits - 1) else 0
def greatest (bits : Nat) (signed : Bool) : Int :=
  if signed then 2 ^ (bits - 1) - 1 else 2 ^ bits - 1

/-- What the source reads: the index modulo `2^bits`, extended -/
def extended (bits : Nat) (signed : Bool) (x : Int) : Int :=
  if signed then x.bmod (2 ^ bits) else x % 2 ^ bits

/-- If the extremes stay in the narrow type, the narrow index is the wide one everywhere. -/
theorem narrow {bits : Nat} {signed : Bool} (hb : 0 < bits) {start outer inner rows cols : Int}
    (low : least bits signed ≤ start + min (rows * outer) 0 + min (cols * inner) 0)
    (high : start + max (rows * outer) 0 + max (cols * inner) 0 ≤ greatest bits signed) {i j : Int}
    (hi : 0 ≤ i ∧ i ≤ rows) (hj : 0 ≤ j ∧ j ≤ cols) :
    extended bits signed (start + i * outer + j * inner) = start + i * outer + j * inner := by
  have bi := between (s := outer) hi.1 hi.2
  have bj := between (s := inner) hj.1 hj.2
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  have pow : (2 : Int) ^ (b + 1) = 2 * 2 ^ b := by rw [Int.pow_succ, Int.mul_comm]
  have pos : (0 : Int) < 2 ^ b := Int.pow_pos (by decide)
  cases signed with
  | true =>
    simp only [least, greatest, extended, ite_true, Nat.add_sub_cancel] at *
    apply Int.bmod_eq_of_le
    all_goals (push_cast; rw [pow]; omega)
  | false =>
    simp only [least, greatest, extended, Bool.false_eq_true, ite_false] at *
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- The 64-bit sums of that test are exact: `rows` and `cols` are below `2^(62 - bits)`, and a
step is a signed number of `bits` bits. -/
theorem narrow_exact {bits : Nat} (hb : 0 < bits) (h40 : bits ≤ 40) {start outer inner rows cols : Int}
    (hs : -2 ^ 40 ≤ start ∧ start < 2 ^ 40) (hr : 0 ≤ rows ∧ rows < 2 ^ (62 - bits))
    (hc : 0 ≤ cols ∧ cols < 2 ^ (62 - bits)) (ho : -2 ^ (bits - 1) ≤ outer ∧ outer ≤ 2 ^ (bits - 1))
    (hi : -2 ^ (bits - 1) ≤ inner ∧ inner ≤ 2 ^ (bits - 1)) :
    -2 ^ 63 ≤ start + min (rows * outer) 0 + min (cols * inner) 0 ∧
      start + max (rows * outer) 0 + max (cols * inner) 0 < 2 ^ 63 := by
  have bound {n s : Int} (hn : 0 ≤ n ∧ n < 2 ^ (62 - bits))
      (hs : -2 ^ (bits - 1) ≤ s ∧ s ≤ 2 ^ (bits - 1)) : -2 ^ 61 ≤ n * s ∧ n * s ≤ 2 ^ 61 := by
    have e : (2 : Int) ^ (62 - bits) * 2 ^ (bits - 1) = 2 ^ 61 := by
      rw [← Int.pow_add]; congr 1; omega
    have p : (0 : Int) ≤ 2 ^ (bits - 1) := Int.le_of_lt (Int.pow_pos (by decide))
    have a := Int.mul_le_mul_of_nonneg_left hs.2 hn.1
    have b := Int.mul_le_mul_of_nonneg_left hs.1 hn.1
    have c := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hn.2) p
    rw [Int.mul_neg] at b
    omega
  have a := bound hr ho
  have b := bound hc hi
  omega

/-! ### All together -/

/-- Bytes by address, and the values that the outer loop carries -/
abbrev Machine (V κ : Type) := (Int → V) × κ

/-- A nest with `rows` rows and `cols` columns. Row `i` starts its inner loop from `init m i` and
loads `x m i j` in column `j`. Here `x` is everything that the column loads, by any number of
loads, and a state is everything that the inner loop carries. -/
structure Nest (V κ α σ : Type) where
  rows : Nat
  cols : Nat
  reads : List Access
  writes : List Access
  init : (Int → V) → Nat → σ
  x : (Int → V) → Nat → Nat → α
  step : σ → α → Unit → σ
  rest : Nat → σ → Machine V κ → Machine V κ

variable (N : Nest V κ α σ)

/-- What the pass has read off the source: a row depends only on the bytes of `reads`, and the
rest of its outer body writes only bytes of `writes`. -/
structure Nest.Faithful : Prop where
  reads_only : ∀ m m' : Int → V, ∀ i < N.rows,
    (∀ a ∈ N.reads, ∀ j < N.cols, ∀ k : Nat, (k : Int) < a.size →
      m (a.byte i j k) = m' (a.byte i j k)) →
    N.init m i = N.init m' i ∧ ∀ j < N.cols, N.x m i j = N.x m' i j
  writes_only : ∀ i < N.rows, ∀ s m b,
    (∀ a ∈ N.writes, ∀ k : Nat, (k : Int) < a.size → b ≠ a.byte i 0 k) → (N.rest i s m).1 b = m.1 b
  starts : ∀ a ∈ N.reads ++ N.writes, (0 ≤ a.start ∧ a.start < word) ∧ 0 < a.size ∧ a.size ≤ 2 ^ 32

/-- The tests on entry have passed. -/
def Nest.allowed : Prop :=
  ∀ w ∈ N.writes, ∀ r ∈ N.reads, clear w r (N.rows - 1) (N.cols - 1) ∨ own w r

/-- The inner loop of row `i` in the source -/
def Nest.inner (m : Machine V κ) (i : Nat) : σ :=
  serial N.step (N.x m.1 i) (fun _ => ()) 0 (N.init m.1 i) N.cols

/-- The kernel for `size` rows from `base` on, with `w size` columns in one step of its main
loop. `xs size m base i c l` is lane `l` of the vector for column `i + c`. -/
def Nest.lanes (w : Nat → Nat) (xs : Nat → (Int → V) → Nat → Nat → Nat → Nat → α) (size : Nat)
    (m : Machine V κ) (base : Nat) : Nat → σ :=
  fold N.step (w size) (xs size m.1 base) (fun _ _ _ => ()) (fun l j => N.x m.1 (base + l) j)
    (fun _ _ => ()) (fun l => N.init m.1 (base + l)) N.cols

theorem serial_congr (step : σ → α → β → σ) {x x' : Nat → α} {y : Nat → β} (s : σ) (n : Nat)
    (h : ∀ j < n, x j = x' j) : serial step x y 0 s n = serial step x' y 0 s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [serial, serial, ih fun j hj => h j (by omega), Nat.zero_add, h n (by omega)]

/-- After the tests, no row changes what a later row of its tile reads. -/
theorem keeps {N : Nest V κ α σ} (F : N.Faithful) (ok : N.allowed) (i j : Nat) (s : σ)
    (m : Machine V κ) (hij : i < j) (near : j < i + 16) (hj : j < N.rows) :
    N.inner (N.rest i s m) j = N.inner m j := by
  have same := F.reads_only (N.rest i s m).1 m.1 j hj fun r hr c hc k hk =>
    F.writes_only i (by omega) s m _ fun w hw k' hk' => by
      have sr := F.starts r (List.mem_append_left _ hr)
      have sw := F.starts w (List.mem_append_right _ hw)
      rcases ok w hw r hr with h | h
      · exact (apart h sw.1 sr.1 sw.2 sr.2 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          ⟨by omega, hk'⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, hk⟩).symm
      · exact (own_apart h (by omega) (by omega) ⟨by omega, hk'⟩ ⟨by omega, hk⟩).symm
  rw [Nest.inner, Nest.inner, same.1, serial_congr _ _ _ same.2]

/-- **If the tests on entry pass, the tiles leave the memory and the carried values of the
source**, for any step, any choice of kernels up to 16 rows, and any rest of the outer body. -/
theorem row_nest {N : Nest V κ α σ} (F : N.Faithful) (ok : N.allowed) {size w : Nat → Nat}
    {xs : Nat → (Int → V) → Nat → Nat → Nat → Nat → α}
    (sizes : ∀ row < N.rows, 0 < size row ∧ size row ≤ 16 ∧ size row ≤ N.rows)
    (loads : ∀ n m base i, ∀ c < w n, ∀ l < n, xs n m base i c l = N.x m (base + l) (i + c))
    (m : Machine V κ) :
    tiled (N.lanes w xs) N.rest size N.rows N.rows 0 m = source N.inner N.rest 0 m N.rows :=
  tiled_eq (keeps F ok) sizes
    (fun m _ _ l hl => kernel N.step _ N.cols (fun i c hc => loads _ m.1 _ i c hc l hl)
      fun _ _ _ => rfl)
    N.rows 0 m (Nat.zero_le _) (Nat.le_refl _)

/-- `loads` holds for a load that runs along its row, if a kernel of `n` rows transposes
squares of `2 * half n` rows. The other kinds of loads fill their lanes one by one, by a
broadcast, or from neighbours in memory. -/
theorem rowwise_loads {half log : Nat → Nat} (x : (Int → V) → Nat → Nat → α)
    (n : Nat) (hs : (half n, log n) ∈ squares) (whole : n / (2 * half n) * (2 * half n) = n)
    (m : Int → V) (base i : Nat) :
    ∀ c < 2 * half n, ∀ l < n,
      rowwise (2 * half n) (log n) (n / (2 * half n)) (fun l j => x m (base + l) j) i c l
        = x m (base + l) (i + c) :=
  fun _ hc _ hl => (rowwise_eq hs _ i hc (by omega)).1

/-- No load runs that the source would not run. A kernel of `size` rows takes the rows from
`base` on, whole steps of `w` columns, and then the rest. -/
theorem in_bounds {rows size row cols w l k c : Nat} (hs : size ≤ rows) (hl : l < size) :
    min row (rows - size) + l < rows ∧ (k < cols / w → c < w → k * w + c < cols) ∧
      (c < cols % w → cols / w * w + c < cols) := by
  refine ⟨by omega, fun hk hc => ?_, fun hc => ?_⟩
  · have a : (k + 1) * w ≤ cols / w * w := Nat.mul_le_mul_right _ hk
    have b := Nat.div_mul_le_self cols w
    rw [Nat.succ_mul] at a
    omega
  · have b := Nat.div_add_mod' cols w
    omega

namespace Witness

/-- Rows 2^63 bytes apart: the third has the place of the first. So `own` needs its limit. -/
theorem far_rows : let y : Access := ⟨64, 2 ^ 63, 0, 4⟩
    y.byte 0 0 0 = y.byte 2 0 0 ∧ max y.size y.size ≤ max y.outer (-y.outer) := by decide

/-- A range that wraps seems to end before the other begins, but both hold the same byte.
So the comparison alone is not enough. -/
theorem wraps : let w : Access := ⟨2 ^ 64 - 8, 4, 0, 4⟩
    let r : Access := ⟨2 ^ 64 - 8, 0, 4, 4⟩
    w.high 4 0 ≤ r.low 4 0 ∧ w.byte 0 0 0 = r.byte 0 0 0 := by decide

/-- An unsigned index of 8 bits that passes 255 -/
theorem narrow_wraps : extended 8 false (250 + 1 * 10 + 0 * 1) ≠ 250 + 1 * 10 + 0 * 1 := by decide

/-- Ten rows in tiles of eight. The second tile starts at row 2, so row 8 has lane 6. A lane
counted from the first row of the tile that is not done yet is that of row 2. -/
theorem lane_of_row : let base := min 8 (10 - 8)
    base + (8 - base) = 8 ∧ base + (8 - 8) = 2 := by decide

end Witness
end AsIf.Optimizations.RowNest
