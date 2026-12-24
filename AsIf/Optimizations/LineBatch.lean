/-!
# Many lines side by side in `scipy.ndimage`

`correlate1d`, `uniform_filter1d` and the spline prefilter of SciPy copy one line after the other
into a buffer, filter it and copy it back. The patch `benchmarks/scipy_ndimage/lines.patch` puts
`W` lines interleaved into one buffer and filters them with the same loops, one step of every line
at a time. `batch_eq` says that the array holds the same words afterwards, for any `W`, any number of
lines, any length from 1 on, any sizes of the buffers of both programs, and any leftover lines.

The definitions follow the C code loop by loop: `ni_support.c` (`NI_ArrayToLineBuffer`,
`NI_ExtendLine`, `NI_LineBufferToArray` and the group versions of the patch), `ni_filters.c` and
`ni_splines.c`. Every assignment of the C code is one arbitrary function (`Steps`), so no law of
arithmetic is used. The result holds for any rounding, and for any choice between two NaNs or
between fused and separate operations, **if the compiled code of a group and of a line make the same
choice** for that assignment. `fused_differs` shows a case where they do not.

The array is given by what it means to read and to write one element (`Arrays`). Two facts are needed
(`Apart`): no output line changes a later input line, and the elements of the output are distinct
places. They hold for separate arrays and in place (`separate_apart`, `inPlace_apart`).
`larger_buffer_differs` shows an output that overlaps the input in part, where the old buffer gives
the right answer and a larger one does not.

For such an output the patch takes as many lines at a time as SciPy, or all lines at once if SciPy does too.
`same_lines_eq` says that the array then holds the same for any overlap, also if the output contains the
weights. It needs only the second fact. `ranges_apart` is about the test for it, `_ranges_overlap`: if it says no,
the arrays share no byte, for any number of axes and steps of either sign or zero.

`correlate`, `uniform` and `spline` show that the three filters are such pairs of programs.

Not covered: the order in which `NI_ITERATOR_NEXT` visits the lines, two groups that share a buffer (`place` says
only that a group stays in the place of its lines), the test for symmetric weights, which both
programs share, how the compiler translates a loop, and time.
-/

namespace AsIf.Optimizations.LineBatch

variable {α β γ σ τ S : Type}

/-! ## Loops and memory -/

/-- `for (t = 0; t < n; t++)`: the body gets `t` and the state. -/
def loop (body : Nat → σ → σ) : Nat → σ → σ
  | 0, s => s
  | n + 1, s => body n (loop body n s)

/-- A buffer, or a pointer into one: element `i` is at `i`, also before the pointer. -/
abbrev Mem (α : Type) := Int → α

def set (m : Mem α) (a : Int) (v : α) : Mem α := fun b => if b = a then v else m b

/-- Line `k` of `W` interleaved lines: its element `i` is at `i * W + k`. -/
def lane (W : Nat) (c : Mem α) (k : Nat) : Mem α := fun i => c (i * W + k)

theorem loop_congr {f g : Nat → σ → σ} {n : Nat} (h : ∀ t < n, ∀ s, f t s = g t s) (s : σ) :
    loop f n s = loop g n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, loop, ih fun t ht => h t (by omega), h n (by omega)]

theorem loop_rel (R : Nat → σ → τ → Prop) {f : Nat → σ → σ} {g : Nat → τ → τ} {n : Nat}
    (h : ∀ t < n, ∀ s s', R t s s' → R (t + 1) (f t s) (g t s')) {s : σ} {s' : τ} (h0 : R 0 s s') :
    R n (loop f n s) (loop g n s') := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h n (by omega) _ _ (ih fun t ht => h t (by omega))

theorem loop_proj (π : σ → τ) {f : Nat → σ → σ} {g : Nat → τ → τ} {n : Nat}
    (h : ∀ t < n, ∀ s, π (f t s) = g t (π s)) (s : σ) : π (loop f n s) = loop g n (π s) :=
  loop_rel (fun _ s s' => π s = s') (fun t ht s s' e => by rw [h t ht, e]) rfl

theorem loop_miss (π : σ → τ) {f : Nat → σ → σ} {n : Nat} (h : ∀ j < n, ∀ s, π (f j s) = π s) (s : σ) :
    π (loop f n s) = π s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, h n (by omega), ih fun j hj => h j (by omega)]

/-- If only step `k` changes a part of the state, the loop does to that part what step `k` does. -/
theorem loop_hit (π : σ → τ) {f : Nat → σ → σ} {g : τ → τ} {k n : Nat} (hk : k < n)
    (hit : ∀ s, π (f k s) = g (π s)) (miss : ∀ j < n, j ≠ k → ∀ s, π (f j s) = π s) (s : σ) :
    π (loop f n s) = g (π s) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [loop]
    by_cases e : n = k
    · subst e
      rw [hit, loop_miss π fun j hj => miss j (by omega) (by omega)]
    · rw [miss n (by omega) e, ih (by omega) fun j hj => miss j (by omega)]

theorem loop_add (f : Nat → σ → σ) (m n : Nat) (s : σ) :
    loop f (m + n) s = loop (fun t => f (m + t)) n (loop f m s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, loop, loop, ih]

/-- One flat loop is a loop over rows of `W`. -/
theorem loop_mul (f : Nat → σ → σ) (W N : Nat) (s : σ) :
    loop f (N * W) s = loop (fun q s => loop (fun j => f (q * W + j)) W s) N s := by
  induction N with
  | zero => simp [loop]
  | succ N ih => rw [Nat.succ_mul, loop_add, ih, loop]

theorem set_same (m : Mem α) (a : Int) (v : α) : set m a v a = v := by simp [set]

theorem set_other {a b : Int} (h : b ≠ a) (m : Mem α) (v : α) : set m a v b = m b := by simp [set, h]

theorem set_set (m : Mem α) (a : Int) (v w : α) : set (set m a v) a w = set m a w := by
  funext b; simp only [set]; split <;> rfl

theorem cell_inj {W k j : Nat} {i e : Int} (hk : k < W) (hj : j < W) (h : i * W + k = e * W + j) :
    i = e ∧ k = j := by
  have hW : (0 : Int) ≤ W := by omega
  rcases Int.lt_trichotomy i e with lt | eq | gt
  · have := Int.mul_le_mul_of_nonneg_right (show i + 1 ≤ e from lt) hW
    rw [Int.add_mul, Int.one_mul] at this
    omega
  · subst eq; omega
  · have := Int.mul_le_mul_of_nonneg_right (show e + 1 ≤ i from gt) hW
    rw [Int.add_mul, Int.one_mul] at this
    omega

theorem lane_hit {W k : Nat} {a e : Int} (hk : k < W) (ha : a = e * W + k) (c : Mem α) (v : α) :
    lane W (set c a v) k = set (lane W c k) e v := by
  subst ha
  funext i
  simp only [lane, set]
  by_cases h : i = e
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun q => h (cell_inj hk hk q).1]

theorem lane_miss {W k j : Nat} {a e : Int} (hk : k < W) (hj : j < W) (ne : j ≠ k) (ha : a = e * W + j)
    (c : Mem α) (v : α) : lane W (set c a v) k = lane W c k := by
  subst ha
  funext i
  simp only [lane, set]
  rw [ite_eq_right fun q => ne (cell_inj hk hj q).2.symm]

/-- A loop over the lines that updates one number of each: `for (k...) s[k] = g(s[k])`. -/
theorem row_sum {g : Nat → α → α} {k n : Nat} (hk : k < n) (s : Mem α) :
    loop (fun j s => set s j (g j (s j))) n s k = g k (s k) :=
  loop_hit (fun s : Mem α => s k) (g := g k) hk (fun _ => set_same ..)
    (fun _ _ ne _ => set_other (by omega) ..) s

/-- A loop over the lines that writes element `e` of each. -/
theorem row_mem {W k : Nat} {a : Nat → Int} {g : Nat → Mem α → α} {e : Int} {g' : Mem α → α} (hk : k < W)
    (ha : ∀ j < W, a j = e * W + j) (hg : ∀ c, g k c = g' (lane W c k)) (c : Mem α) :
    lane W (loop (fun j c => set c (a j) (g j c)) W c) k = set (lane W c k) e (g' (lane W c k)) :=
  loop_hit (fun c : Mem α => lane W c k) (g := fun c => set c e (g' c)) hk
    (fun c => by rw [lane_hit hk (ha k hk), hg]) (fun j hj ne c => lane_miss hk hj ne (ha j hj) ..) c

theorem row_const {W k : Nat} {a : Nat → Int} {v : Nat → α} {e : Int} (hk : k < W)
    (ha : ∀ j < W, a j = e * W + j) (c : Mem α) :
    lane W (loop (fun j c => set c (a j) (v j)) W c) k = set (lane W c k) e (v k) :=
  row_mem (g := fun j _ => v j) (g' := fun _ => v k) hk ha (fun _ => rfl) c

theorem loop_set (v : Int → α) (n : Nat) (m : Mem α) (i : Int) :
    loop (fun t m => set m t (v t)) n m i = if 0 ≤ i ∧ i < n then v i else m i := by
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    rw [loop]
    by_cases e : i = n
    · subst e; rw [set_same, ite_eq_left (by omega)]
    · rw [set_other e, ih]
      by_cases h : 0 ≤ i ∧ i < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- A sum that lives in memory while it grows. -/
theorem loop_cell (f : Nat → α → α) (m : Mem α) (a : Int) (v : α) (n : Nat) :
    loop (fun t o => set o a (f t (o a))) n (set m a v) = set m a (loop f n v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop, ih, set_same, set_set, loop]

/-! ## The arithmetic -/

/-- One function for each assignment of the C code that calculates. -/
structure Steps (α : Type) where
  /-- `iline[0] * fw[0]` -/
  first : α → α → α
  /-- `sum += (a + b) * w` -/
  even : α → α → α → α → α
  /-- `sum += (a - b) * w` -/
  odd : α → α → α → α → α
  /-- `sum += a * w` -/
  plain : α → α → α → α
  /-- `0.0` -/
  zero : α
  /-- `tmp += a` -/
  add : α → α → α
  /-- `tmp += b - a` -/
  slide : α → α → α → α
  /-- `tmp / filter_size` -/
  mean : α → Nat → α
  /-- `c *= gain` -/
  scale : α → α → α
  /-- `pow(z, n)` -/
  pow : α → Nat → α
  /-- `z_i *= z` -/
  next : α → α → α
  /-- `a + p * b` -/
  start : α → α → α → α
  /-- `sum += z_i * (a + p * b)` -/
  pair : α → α → α → α → α → α
  /-- `sum += z * a`: the running sum, and the start values of `grid-wrap` -/
  step : α → α → α → α
  /-- `sum / (1 - p * p)` -/
  mirrorEnd : α → α → α
  /-- `(z * a + b) * z / (z * z - 1)` -/
  mirrorLast : α → α → α → α
  /-- `sum / (1 - z_i)` -/
  wrapEnd : α → α → α
  /-- `sum * (z / (z_i - 1))` -/
  wrapLast : α → α → α → α
  /-- `c + sum * z / (1 - p * p)` -/
  reflectEnd : α → α → α → α → α
  /-- `c * (z / (z - 1))` -/
  reflectLast : α → α → α
  /-- `z * (a - b)` -/
  back : α → α → α → α

variable (A : Steps α)

/-! ## `correlate1d` -/

inductive Kind
  | symmetric | antisymmetric | general

/-- The weights around their middle: `fw[-size1]`, …, `fw[size2]`. -/
structure Filter (α : Type) where
  kind : Kind
  fw : Mem α
  size1 : Nat
  size2 : Nat
  /-- Only filters of odd size are tested for symmetry. -/
  odd : (match kind with | .general => True | _ => size1 = size2)

/-- The term that is multiplied first: `fw[0]` or `fw[size2]`. -/
def Filter.first (F : Filter α) : Int := match F.kind with | .general => F.size2 | _ => 0

/-- `for (jj = -size1; jj < 0; jj++)` or `for (jj = -size1; jj < size2; jj++)` -/
def Filter.count (F : Filter α) : Nat := match F.kind with | .general => F.size1 + F.size2 | _ => F.size1

def Filter.term (F : Filter α) (sum a b w : α) : α :=
  match F.kind with
  | .symmetric => A.even sum a b w
  | .antisymmetric => A.odd sum a b w
  | .general => A.plain sum a w

/-- `NI_Correlate1D`, one line. The sum grows in `oline[ll]`. -/
def correlateLine (F : Filter α) (length : Nat) (iline oline : Mem α) : Mem α :=
  loop (fun ll o =>
    loop (fun t o => set o ll (F.term A (o ll) (iline (ll + (t - F.size1))) (iline (ll + -(t - F.size1)))
      (F.fw (t - F.size1)))) F.count
      (set o ll (A.first (iline (ll + F.first)) (F.fw F.first)))) length oline

/-- `_correlate_group` for `m * H` lines, `H` results at once. The step `ll` of the C code is `q * H`, and
`iline` and `oline` have moved on by as much. `sum` holds anything at first. -/
def correlateGroup (F : Filter α) (m H length : Nat) (junk iline oline : Mem α) : Mem α :=
  loop (fun q o =>
    let sum := loop (fun kk s => set s kk
      (A.first (iline (q * H + (F.first * (m * H : Nat) + kk))) (F.fw F.first))) H junk
    let sum := loop (fun t s => loop (fun kk s => set s kk (F.term A (s kk)
      (iline (q * H + ((t - F.size1) * (m * H : Nat) + kk)))
      (iline (q * H + (kk - (t - F.size1) * (m * H : Nat)))) (F.fw (t - F.size1)))) H s) F.count sum
    loop (fun kk o => set o (q * H + kk) (sum kk)) H o) (length * m) oline

/-- One result: `x` is the line around it. -/
def Filter.at (F : Filter α) (x : Mem α) : α :=
  loop (fun t a => F.term A a (x (t - F.size1)) (x (-(t - F.size1))) (F.fw (t - F.size1))) F.count
    (A.first (x F.first) (F.fw F.first))

theorem correlateLine_eq (F : Filter α) (length : Nat) (iline oline : Mem α) :
    correlateLine A F length iline oline =
      loop (fun ll o => set o ll (F.at A fun j => iline (ll + j))) length oline :=
  loop_congr (fun ll _ o => loop_cell (fun t a => F.term A a (iline (ll + (t - F.size1)))
    (iline (ll + -(t - F.size1))) (F.fw (t - F.size1))) o ll _ F.count) oline

theorem correlate_lane (F : Filter α) {m H k : Nat} (hk : k < m * H) (length : Nat)
    (junk iline oline : Mem α) :
    lane (m * H) (correlateGroup A F m H length junk iline oline) k =
      correlateLine A F length (lane (m * H) iline k) (lane (m * H) oline k) := by
  have hH : 0 < H := Nat.pos_of_ne_zero fun e => by simp [e] at hk
  have hq : k / H < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : k % H < H := Nat.mod_lt _ hH
  have split := Nat.div_add_mod' k H
  rw [correlateLine_eq, correlateGroup, loop_mul]
  refine loop_proj (fun o : Mem α => lane (m * H) o k) (fun ll _ o => ?_) oline
  have place (h kk : Nat) : (((ll * m + h : Nat) : Int) * H + kk) =
      (ll : Int) * (m * H : Nat) + (h * H + kk : Nat) := by
    push_cast; rw [Int.add_mul, Int.mul_assoc]; omega
  refine loop_hit (fun o : Mem α => lane (m * H) o k)
    (g := fun o => set o ll (F.at A fun j => lane (m * H) iline k (ll + j))) hq (fun o => ?_) (fun h hh ne o => ?_) o
  · refine loop_hit (fun o : Mem α => lane (m * H) o k)
      (g := fun o => set o ll (F.at A fun j => lane (m * H) iline k (ll + j))) hr (fun o => ?_) (fun kk hkk ne o => ?_) o
    · rw [lane_hit (e := ll) hk (by rw [place, split])]
      congr 1
      let p : Int := ((ll * m + k / H : Nat) : Int) * H
      rw [loop_proj (fun s : Mem α => s (k % H : Nat))
          (g := fun t a => F.term A a (iline (p + ((t - F.size1) * (m * H : Nat) + (k % H : Nat))))
            (iline (p + ((k % H : Nat) - (t - F.size1) * (m * H : Nat)))) (F.fw (t - F.size1)))
          (fun t _ s => row_sum (g := fun kk a => F.term A a
            (iline (p + ((t - F.size1) * (m * H : Nat) + kk)))
            (iline (p + (kk - (t - F.size1) * (m * H : Nat)))) (F.fw (t - F.size1))) hr s),
        loop_hit (fun s : Mem α => s (k % H : Nat)) (g := fun _ => _) hr (fun _ => set_same ..)
          (fun _ _ ne _ => set_other (by omega) ..)]
      have at_ (j : Int) : ((ll * m + k / H : Nat) : Int) * H + (j * (m * H : Nat) + (k % H : Nat)) =
          (ll + j) * (m * H : Nat) + k := by
        have := place (k / H) (k % H)
        rw [split] at this
        rw [Int.add_mul]; omega
      have at_' (j : Int) : ((ll * m + k / H : Nat) : Int) * H + ((k % H : Nat) - j * (m * H : Nat)) =
          (ll + -j) * (m * H : Nat) + k := by
        rw [← at_, Int.neg_mul]; omega
      simp only [p, at_, at_']
      rfl
    · refine lane_miss (e := ll) hk (j := k / H * H + kk) ?_ (by omega) (place _ _) ..
      have := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at this
      omega
  · refine loop_miss (fun o : Mem α => lane (m * H) o k) (fun kk hkk o => ?_) o
    refine lane_miss (e := ll) hk (j := h * H + kk) ?_ (fun e => ne ?_) (place _ _) ..
    · have := Nat.mul_le_mul_right H (Nat.succ_le_of_lt hh)
      rw [Nat.succ_mul] at this
      omega
    · rw [← e, Nat.add_comm, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hkk, Nat.zero_add]

/-- A result reads the line from `size1` before to `size2` after its place. -/
theorem Filter.at_congr (F : Filter α) {x y : Mem α} (h : ∀ j : Int, -F.size1 ≤ j → j ≤ F.size2 → x j = y j) :
    F.at A x = F.at A y := by
  obtain ⟨kind, fw, size1, size2, odd⟩ := F
  simp only [Filter.at, Filter.first, Filter.count, Filter.term] at h ⊢
  cases kind <;> dsimp only at odd ⊢ <;> rw [h _ (by omega) (by omega)] <;>
    refine loop_congr (fun t ht a => ?_) _ <;> rw [h _ (by omega) (by omega)] <;>
    rw [h (-_) (by omega) (by omega)]

/-! ## `uniform_filter1d` -/

/-- `NI_UniformFilter1D`, one line: `r` is `tmp` and `oline`. -/
def uniformLine (size length : Nat) (iline oline : Mem α) : Mem α :=
  let tmp := loop (fun ll t => A.add t (iline ll)) size A.zero
  (loop (fun t (r : α × Mem α) =>
    let tmp := A.slide r.1 (iline (size + t)) (iline t)
    (tmp, set r.2 (t + 1) (A.mean tmp size))) (length - 1) (tmp, set oline 0 (A.mean tmp size))).2

/-- `_uniform_filter_group` -/
def uniformGroup (W size length : Nat) (iline oline : Mem α) : Mem α :=
  let tmp := loop (fun ll t => loop (fun kk t => set t kk (A.add (t kk) (iline (ll * W + kk)))) W t) size
    fun _ => A.zero
  let o := loop (fun kk o => set o kk (A.mean (tmp kk) size)) W oline
  (loop (fun t (r : Mem α × Mem α) => loop (fun kk (r : Mem α × Mem α) =>
    let v := A.slide (r.1 kk) (iline (size * W + t * W + kk)) (iline (t * W + kk))
    (set r.1 kk v, set r.2 ((t + 1) * W + kk) (A.mean v size))) W r) (length - 1) (tmp, o)).2

theorem uniform_lane {W k : Nat} (hk : k < W) (size length : Nat) (iline oline : Mem α) :
    lane W (uniformGroup A W size length iline oline) k =
      uniformLine A size length (lane W iline k) (lane W oline k) := by
  have start : loop (fun ll t => loop (fun kk t => set t kk (A.add (t kk) (iline (ll * W + kk)))) W t) size
      (fun _ => A.zero) k = loop (fun ll t => A.add t (lane W iline k ll)) size A.zero :=
    loop_proj (fun t : Mem α => t k) (g := fun ll t => A.add t (lane W iline k ll))
      (fun ll _ t => row_sum (g := fun kk a => A.add a (iline (ll * W + kk))) hk t) _
  rw [uniformGroup, uniformLine]
  dsimp only
  rw [← start]
  refine congrArg Prod.snd (loop_proj (fun r : Mem α × Mem α => (r.1 k, lane W r.2 k))
    (g := fun t (r : α × Mem α) => (A.slide r.1 (lane W iline k (size + t)) (lane W iline k t),
      set r.2 (t + 1) (A.mean (A.slide r.1 (lane W iline k (size + t)) (lane W iline k t)) size)))
    (fun t _ r => ?_) _ |>.trans ?_)
  · refine loop_hit (fun r : Mem α × Mem α => (r.1 k, lane W r.2 k)) (g := fun r : α × Mem α =>
      (A.slide r.1 (lane W iline k (size + t)) (lane W iline k t),
      set r.2 (t + 1) (A.mean (A.slide r.1 (lane W iline k (size + t)) (lane W iline k t)) size)))
      hk (fun r => ?_) (fun j hj ne r => ?_) r
    · dsimp only
      rw [set_same, lane_hit hk rfl]
      simp only [lane, Int.add_mul]
    · dsimp only
      rw [set_other (by omega), lane_miss hk hj ne rfl]
  · dsimp only
    rw [row_const (e := 0) hk fun j _ => by omega]

theorem uniformLine_congr {size length : Nat} (hl : 0 < length) {iline iline' : Mem α} (oline oline' : Mem α)
    (h : ∀ i : Int, 0 ≤ i → i < size + length - 1 → iline i = iline' i) {i : Int} (h0 : 0 ≤ i) (h1 : i < length) :
    uniformLine A size length iline oline i = uniformLine A size length iline' oline' i := by
  have start : loop (fun ll t => A.add t (iline ll)) size A.zero = loop (fun ll t => A.add t (iline' ll)) size A.zero :=
    loop_congr (fun ll hll t => by rw [h _ (by omega) (by omega)]) _
  rw [uniformLine, uniformLine]
  dsimp only
  rw [start]
  refine (loop_rel (n := length - 1) (fun t (r r' : α × Mem α) => r.1 = r'.1 ∧ ∀ i : Int, 0 ≤ i → i < t + 1 → r.2 i = r'.2 i)
    (fun t ht r r' hr => ?_) ?_).2 i h0 (by omega)
  · dsimp only
    rw [hr.1, h (size + t) (by omega) (by omega), h t (by omega) (by omega)]
    refine ⟨rfl, fun i a b => ?_⟩
    by_cases e : i = t + 1
    · subst e; rw [set_same, set_same]
    · rw [set_other e, set_other e]; exact hr.2 i a (by omega)
  · refine ⟨rfl, fun i a b => ?_⟩
    have : i = 0 := by omega
    subst this; dsimp only; rw [set_same, set_same]

/-! ## The spline prefilter -/

inductive Init
  | mirror | wrap | reflect

/-- `_init_causal_*` of SciPy, which add up in `c[0]`. `r` is the line and `z_i`; `i` is `t + 1`. -/
def causalLine (init : Init) (n : Nat) (z : α) (c : Mem α) : Mem α :=
  match init with
  | .mirror =>
    let p := A.pow z (n - 1)
    let r := loop (fun t (r : Mem α × α) =>
      (set r.1 0 (A.pair (r.1 0) r.2 (r.1 (t + 1)) p (r.1 (n - 1 - (t + 1)))), A.next r.2 z)) (n - 2)
      (set c 0 (A.start (c 0) p (c (n - 1))), z)
    set r.1 0 (A.mirrorEnd (r.1 0) p)
  | .wrap =>
    let r := loop (fun t (r : Mem α × α) =>
      (set r.1 0 (A.step (r.1 0) r.2 (r.1 (n - (t + 1)))), A.next r.2 z)) (n - 1) (c, z)
    set r.1 0 (A.wrapEnd (r.1 0) r.2)
  | .reflect =>
    let p := A.pow z n
    let r := loop (fun t (r : α × α) =>
      (A.pair r.1 r.2 (c (t + 1)) p (c (n - 1 - (t + 1))), A.next r.2 z)) (n - 1)
      (A.start (c 0) p (c (n - 1)), z)
    set c 0 (A.reflectEnd (c 0) r.1 z p)

/-- The same for `W` lines, with one sum for each. -/
def causalGroup (W : Nat) (init : Init) (n : Nat) (z : α) (junk c : Mem α) : Mem α :=
  let last : Int := (n - 1) * W
  match init with
  | .mirror =>
    let p := A.pow z (n - 1)
    let r := loop (fun t (r : Mem α × α) =>
      (loop (fun k s => set s k (A.pair (s k) r.2 (c ((t + 1) * W + k)) p (c (last - (t + 1) * W + k)))) W r.1,
        A.next r.2 z)) (n - 2)
      (loop (fun k s => set s k (A.start (c k) p (c (last + k)))) W junk, z)
    loop (fun k c => set c k (A.mirrorEnd (r.1 k) p)) W c
  | .wrap =>
    let r := loop (fun t (r : Mem α × α) =>
      (loop (fun k s => set s k (A.step (s k) r.2 (c ((n - (t + 1)) * W + k)))) W r.1, A.next r.2 z)) (n - 1)
      (loop (fun k s => set s k (c k)) W junk, z)
    loop (fun k c => set c k (A.wrapEnd (r.1 k) r.2)) W c
  | .reflect =>
    let p := A.pow z n
    let r := loop (fun t (r : Mem α × α) =>
      (loop (fun k s => set s k (A.pair (s k) r.2 (c ((t + 1) * W + k)) p (c (last - (t + 1) * W + k)))) W r.1,
        A.next r.2 z)) (n - 1)
      (loop (fun k s => set s k (A.start (c k) p (c (last + k)))) W junk, z)
    loop (fun k c => set c k (A.reflectEnd (c k) (r.1 k) z p)) W c

/-- `_init_anticausal_*` of SciPy -/
def anticausalLine (init : Init) (n : Nat) (z : α) (c : Mem α) : Mem α :=
  match init with
  | .mirror => set c (n - 1) (A.mirrorLast z (c (n - 2)) (c (n - 1)))
  | .wrap =>
    let r := loop (fun t (r : Mem α × α) =>
      (set r.1 (n - 1) (A.step (r.1 (n - 1)) r.2 (r.1 t)), A.next r.2 z)) (n - 1) (c, z)
    set r.1 (n - 1) (A.wrapLast (r.1 (n - 1)) z r.2)
  | .reflect => set c (n - 1) (A.reflectLast (c (n - 1)) z)

def anticausalGroup (W : Nat) (init : Init) (n : Nat) (z : α) (junk c : Mem α) : Mem α :=
  let last : Int := (n - 1) * W
  match init with
  | .mirror => loop (fun k c => set c (last + k) (A.mirrorLast z (c (last + (k - W))) (c (last + k)))) W c
  | .wrap =>
    let r := loop (fun t (r : Mem α × α) =>
      (loop (fun k s => set s k (A.step (s k) r.2 (c (t * W + k)))) W r.1, A.next r.2 z)) (n - 1)
      (loop (fun k s => set s k (c (last + k))) W junk, z)
    loop (fun k c => set c (last + k) (A.wrapLast (r.1 k) z r.2)) W c
  | .reflect => loop (fun k c => set c (last + k) (A.reflectLast (c (last + k)) z)) W c

/-- `_apply_filter`: both passes of one pole. -/
def poleLine (init : Init) (n : Nat) (c : Mem α) (z : α) : Mem α :=
  let c := causalLine A init n z c
  let c := loop (fun t c => set c (t + 1) (A.step (c (t + 1)) z (c t))) (n - 1) c
  let c := anticausalLine A init n z c
  loop (fun t c => set c (n - 2 - t) (A.back z (c (n - 2 - t + 1)) (c (n - 2 - t)))) (n - 1) c

/-- Both passes are flat loops over all `n * W` numbers: `i = W + t`, then `i = n * W - W - 1 - t`. -/
def poleGroup (W : Nat) (init : Init) (n : Nat) (junk c : Mem α) (z : α) : Mem α :=
  let c := causalGroup A W init n z junk c
  let c := loop (fun t c => set c (W + t) (A.step (c (W + t)) z (c (W + t - W)))) (n * W - W) c
  let c := anticausalGroup A W init n z junk c
  loop (fun t c => set c (n * W - W - 1 - t)
    (A.back z (c (n * W - W - 1 - t + W)) (c (n * W - W - 1 - t)))) (n * W - W) c

/-- `apply_filter`, for lines of more than one element -/
def splineLine (init : Init) (gain : α) (poles : List α) (n : Nat) (c : Mem α) : Mem α :=
  if 1 < n then
    poles.foldl (poleLine A init n) (loop (fun i c => set c i (A.scale (c i) gain)) n c)
  else c

def splineGroup (W : Nat) (init : Init) (gain : α) (poles : List α) (n : Nat) (junk c : Mem α) : Mem α :=
  if 1 < n then
    poles.foldl (poleGroup A W init n junk) (loop (fun i c => set c i (A.scale (c i) gain)) (n * W) c)
  else c

/-- A sum for each line, against one that grows in element `e` of the line. -/
theorem accumulate {W k n : Nat} (hk : k < W) (next : α → α) {G : Nat → Nat → α → α → α}
    {F : Nat → Mem α → α → α → α} {c : Mem α} {e : Int}
    (agree : ∀ t < n, ∀ v s zi, F t (set c e v) s zi = G t k s zi) (sum : Mem α) (zi : α) :
    loop (fun t (r : Mem α × α) => (set r.1 e (F t r.1 (r.1 e) r.2), next r.2)) n (set c e (sum k), zi) =
      (set c e ((loop (fun t (r : Mem α × α) =>
          (loop (fun j s => set s j (G t j (s j) r.2)) W r.1, next r.2)) n (sum, zi)).1 k),
        (loop (fun t (r : Mem α × α) =>
          (loop (fun j s => set s j (G t j (s j) r.2)) W r.1, next r.2)) n (sum, zi)).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih fun t ht => agree t (by omega)]
    simp only [loop]
    rw [set_same, set_set, agree n (by omega), row_sum (g := fun j s => G n j s _) hk]

theorem lane_def (W : Nat) (c : Mem α) (k : Nat) (i : Int) : lane W c k i = c (i * W + k) := rfl

theorem causal_lane {W k n : Nat} (hk : k < W) (hn : 1 < n) (init : Init) (z : α) (junk c : Mem α) :
    lane W (causalGroup A W init n z junk c) k = causalLine A init n z (lane W c k) := by
  have low (i : Int) : ((n : Int) - 1) * W - i * W + k = (n - 1 - i) * W + k := by
    rw [← Int.sub_mul]
  cases init <;> simp only [causalGroup, causalLine]
  · have acc := accumulate (n := n - 2) hk (fun zi => A.next zi z) (c := lane W c k) (e := 0)
      (F := fun t m s zi => A.pair s zi (m (t + 1)) (A.pow z (n - 1)) (m (n - 1 - (t + 1))))
      (G := fun t j s zi => A.pair s zi (c ((t + 1) * W + j)) (A.pow z (n - 1))
        (c ((n - 1) * W - (t + 1) * W + j)))
      (fun t ht v s zi => by
        rw [set_other (by omega), set_other (by omega), low]; rfl)
      (loop (fun k s => set s k (A.start (c k) (A.pow z (n - 1)) (c ((n - 1) * W + k)))) W junk) z
    rw [row_sum (g := fun k _ => A.start (c k) (A.pow z (n - 1)) (c ((n - 1) * W + k))) hk] at acc
    have zero : lane W c k 0 = c k := by simp [lane]
    rw [zero, lane_def, acc]; dsimp only; rw [set_same, set_set]
    refine row_const (e := 0) hk (fun j _ => ?_) c
    omega
  · have acc := accumulate (n := n - 1) hk (fun zi => A.next zi z) (c := lane W c k) (e := 0)
      (F := fun t m s zi => A.step s zi (m (n - (t + 1))))
      (G := fun t j s zi => A.step s zi (c ((n - (t + 1)) * W + j)))
      (fun t ht v s zi => by rw [set_other (by omega)]; rfl)
      (loop (fun k s => set s k (c k)) W junk) z
    rw [row_sum (g := fun k _ => c k) hk] at acc
    have zero : set (lane W c k) 0 (c k) = lane W c k := by
      funext i; simp only [set, lane]; split
      · rename_i h; simp [h]
      · rfl
    rw [zero] at acc
    rw [acc]; dsimp only; rw [set_same, set_set]
    refine row_const (e := 0) hk (fun j _ => ?_) c
    omega
  · have sums := loop_proj (n := n - 1) (fun r : Mem α × α => (r.1 k, r.2))
      (f := fun t (r : Mem α × α) => (loop (fun k s => set s k (A.pair (s k) r.2 (c ((t + 1) * W + k))
        (A.pow z n) (c ((n - 1) * W - (t + 1) * W + k)))) W r.1, A.next r.2 z))
      (g := fun t (r : α × α) => (A.pair r.1 r.2 (lane W c k (t + 1)) (A.pow z n)
        (lane W c k (n - 1 - (t + 1))), A.next r.2 z))
      (fun t _ r => by
        dsimp only
        rw [row_sum (g := fun j s => A.pair s r.2 (c ((t + 1) * W + j)) (A.pow z n)
          (c ((n - 1) * W - (t + 1) * W + j))) hk, low]
        rfl)
      (loop (fun k s => set s k (A.start (c k) (A.pow z n) (c ((n - 1) * W + k)))) W junk, z)
    dsimp only at sums
    rw [row_sum (g := fun k _ => A.start (c k) (A.pow z n) (c ((n - 1) * W + k))) hk] at sums
    have zero : lane W c k 0 = c k := by simp [lane]
    rw [zero, lane_def W c k (n - 1), ← sums]
    refine (row_mem (e := 0) (g' := fun m => A.reflectEnd (m 0) _ z (A.pow z n)) hk (fun j _ => by omega)
      (fun m => ?_) c).trans (by rw [zero])
    simp [lane]

theorem anticausal_lane {W k n : Nat} (hk : k < W) (init : Init) (z : α) (junk c : Mem α) :
    lane W (anticausalGroup A W init n z junk c) k = anticausalLine A init n z (lane W c k) := by
  cases init <;> simp only [anticausalGroup, anticausalLine]
  · refine row_mem (e := n - 1) (g' := fun m => A.mirrorLast z (m (n - 2)) (m (n - 1))) hk
      (fun j _ => rfl) (fun m => ?_) c
    have : ((n : Int) - 1) * W + (k - W) = (n - 2) * W + k := by
      rw [Int.sub_mul, Int.sub_mul]; omega
    rw [this]; rfl
  · have acc := accumulate (n := n - 1) hk (fun zi => A.next zi z) (c := lane W c k) (e := n - 1)
      (F := fun t m s zi => A.step s zi (m t)) (G := fun t j s zi => A.step s zi (c (t * W + j)))
      (fun t ht v s zi => by rw [set_other (by omega)]; rfl)
      (loop (fun k s => set s k (c ((n - 1) * W + k))) W junk) z
    rw [row_sum (g := fun k _ => c ((n - 1) * W + k)) hk] at acc
    have last : set (lane W c k) (n - 1) (c ((n - 1) * W + k)) = lane W c k := by
      funext i; simp only [set, lane]; split
      · rename_i h; simp [h]
      · rfl
    rw [last] at acc
    rw [acc]; dsimp only; rw [set_same, set_set]
    refine row_const (e := n - 1) hk (fun j _ => ?_) c
    rfl
  · exact row_mem (e := n - 1) (g' := fun m => A.reflectLast (m (n - 1)) z) hk
      (fun j _ => rfl) (fun m => rfl) c

theorem pole_lane {W k n : Nat} (hk : k < W) (hn : 1 < n) (init : Init) (junk c : Mem α) (z : α) :
    lane W (poleGroup A W init n junk c z) k = poleLine A init n (lane W c k) z := by
  have rows : n * W - W = (n - 1) * W := by rw [Nat.sub_mul, Nat.one_mul]
  rw [poleGroup, poleLine]
  dsimp only
  rw [rows, loop_mul, loop_mul, ← causal_lane A hk hn init z junk]
  generalize causalGroup A W init n z junk c = c
  rw [← loop_proj (fun c : Mem α => lane W c k) (fun q _ c => ?_) c, ← anticausal_lane A hk init z junk]
  · generalize anticausalGroup A W init n z junk _ = c
    refine loop_proj (fun c : Mem α => lane W c k) (fun q hq c => ?_) c
    have hW : W - 1 - k < W := by omega
    have place (j : Nat) (hj : j < W) : (n : Int) * W - W - 1 - (q * W + j : Nat) =
        (n - 2 - q) * W + (W - 1 - j : Nat) := by
      push_cast [show j ≤ W - 1 by omega, show 1 ≤ W by omega]
      rw [Int.sub_mul, Int.sub_mul]; omega
    refine loop_hit (fun c : Mem α => lane W c k)
      (g := fun c => set c (n - 2 - q) (A.back z (c (n - 2 - q + 1)) (c (n - 2 - q)))) hW (fun c => ?_)
      (fun j hj ne c => ?_) c
    · have e : (W - 1 - (W - 1 - k) : Nat) = k := by omega
      have p := place _ hW
      rw [e] at p
      rw [p, lane_hit hk rfl]
      congr 2
      rw [lane_def, Int.add_mul (n - 2 - q)]
      congr 1; omega
    · rw [place j hj]
      exact lane_miss hk (by omega) (by omega) rfl ..
  · have place (j : Nat) : (W : Int) + (q * W + j : Nat) = (q + 1) * W + j := by
      push_cast; rw [Int.add_mul]; omega
    refine row_mem (e := q + 1) (g' := fun c => A.step (c (q + 1)) z (c q)) hk (fun j _ => place j)
      (fun c => ?_) c
    rw [place, lane_def, lane_def]
    congr 2
    rw [Int.add_mul]; omega

theorem spline_lane {W k : Nat} (hk : k < W) (init : Init) (gain : α) (poles : List α) (n : Nat) (junk c : Mem α) :
    lane W (splineGroup A W init gain poles n junk c) k = splineLine A init gain poles n (lane W c k) := by
  rw [splineGroup, splineLine]
  split
  · rename_i hn
    have scaled : lane W (loop (fun i c => set c i (A.scale (c i) gain)) (n * W) c) k =
        loop (fun i c => set c i (A.scale (c i) gain)) n (lane W c k) := by
      rw [loop_mul]
      refine loop_proj (fun c : Mem α => lane W c k) (fun q _ c => ?_) c
      exact row_mem (e := q) (g' := fun c => A.scale (c q) gain) hk (fun j _ => by push_cast; rfl)
        (fun c => by push_cast; rfl) c
    rw [← scaled]
    generalize loop _ (n * W) c = c
    induction poles generalizing c with
    | nil => rfl
    | cons z zs ih => rw [List.foldl_cons, List.foldl_cons, ← pole_lane A hk hn init junk, ih]
  · rfl

/-! ## The ends of the lines -/

inductive Mode
  | nearest | wrap | reflect | mirror | constant

/-- `while (n--) { *dst = *src; dst += dstep; src += sstep; }` -/
def copy (n : Nat) (dst dstep src sstep : Int) (m : Mem α) : Mem α :=
  loop (fun t m => set m (dst + dstep * t) (m (src + sstep * t))) n m

/-- `while (n--) *dst++ = val;` -/
def fill (n : Nat) (dst : Int) (v : α) (m : Mem α) : Mem α := loop (fun t m => set m (dst + t) v) n m

/-- `NI_ExtendLine`, with the line at `0`, …, `length - 1`. A loop that also stops at the end of the line
runs `min` times, and the next one goes on where it stopped. -/
def extendLine (mode : Mode) (length before after : Nat) (value : α) (m : Mem α) : Mem α :=
  let near (m : Mem α) :=
    let m := fill before (-before) (m 0) m
    fill after length (m (length - 1)) m
  match mode with
  | .nearest => near m
  | .wrap => copy after length 1 0 1 (copy before (-1) (-1) (length - 1) (-1) m)
  | .reflect =>
    let a := min before length
    let m := copy (before - a) (-1 - a) (-1) (length - 1) (-1) (copy a (-1) (-1) 0 1 m)
    let b := min after length
    copy (after - b) (length + b) 1 0 1 (copy b length 1 (length - 1) (-1) m)
  | .mirror =>
    if length = 1 then near m else
    let a := min before (length - 1)
    let m := copy (before - a) (-1 - a) (-1) (length - 2) (-1) (copy a (-1) (-1) 1 1 m)
    let b := min after (length - 1)
    copy (after - b) (length + b) 1 1 1 (copy b length 1 (length - 2) (-1) m)
  | .constant => fill after length value (fill before (-before) value m)

/-- The last lines of `_extended_element`; `%` of C is `tmod`. -/
def repeated (period length r ii : Int) : Int :=
  let ii := ii.tmod period
  let ii := if ii < 0 then ii + period else ii
  if length ≤ ii then period - ii - r else ii

/-- `_extended_element` -/
def element (mode : Mode) (length ii : Int) : Int :=
  match mode with
  | .nearest => if ii < 0 then 0 else length - 1
  | .wrap => repeated length length 0 ii
  | .reflect => repeated (2 * length) length 1 ii
  | .mirror => repeated (if 1 < length then 2 * length - 2 else 1) length 0 ii
  | .constant => -1

/-- The place of step `jj` of `_extend_group` -/
def outside (length before jj : Nat) : Int := if jj < before then (jj : Int) - before else jj - before + length

/-- `_extend_group` -/
def extendGroup (W : Nat) (mode : Mode) (length before after : Nat) (value : α) (g : Mem α) : Mem α :=
  loop (fun jj g => loop (fun kk g => set g (outside length before jj * W + kk)
    (if element mode length (outside length before jj) < 0 then value
      else g (element mode length (outside length before jj) * W + kk))) W g) (before + after) g

/-- What both give: every place takes one element of the line. -/
def extended (E : Int → Int) (length : Nat) (value : α) (lo hi : Int) (m : Mem α) : Mem α := fun i =>
  if (lo ≤ i ∧ i < 0) ∨ (length ≤ i ∧ i < hi) then (if E i < 0 then value else m (E i)) else m i

theorem extendGroup_lane {W k : Nat} (hk : k < W) (mode : Mode) (length before after : Nat) (value : α)
    (inside : ∀ i, element mode length i < length) (g : Mem α) :
    lane W (extendGroup W mode length before after value g) k =
      extended (element mode length) length value (-before) (length + after) (lane W g k) := by
  let E := element mode length
  let p := outside length before
  have step : lane W (extendGroup W mode length before after value g) k =
      loop (fun jj m => set m (p jj) (if E (p jj) < 0 then value else m (E (p jj)))) (before + after) (lane W g k) :=
    loop_proj (fun g : Mem α => lane W g k) (fun jj _ g => row_mem (e := p jj)
      (g' := fun m => if E (p jj) < 0 then value else m (E (p jj))) hk (fun _ _ => rfl) (fun _ => rfl) g) g
  rw [step]
  generalize lane W g k = m
  have all : ∀ n, loop (fun jj m => set m (p jj) (if E (p jj) < 0 then value else m (E (p jj)))) n m =
      fun i => if ∃ t < n, p t = i then (if E i < 0 then value else m (E i)) else m i := by
    intro n
    induction n with
    | zero => funext i; rw [ite_eq_right (by simp)]; rfl
    | succ n ih =>
      rw [loop, ih]
      funext i
      by_cases e : i = p n
      · subst e
        rw [set_same, ite_eq_left (show ∃ t < n + 1, p t = p n from ⟨n, by omega, rfl⟩)]
        by_cases neg : E (p n) < 0
        · rw [ite_eq_left neg, ite_eq_left neg]
        · rw [ite_eq_right neg, ite_eq_right neg]
          dsimp only
          rw [ite_eq_right]
          rintro ⟨t, _, ht⟩
          have := inside (p n)
          have out : p t < 0 ∨ length ≤ p t := by simp only [p, outside]; split <;> omega
          simp only [E] at ht neg
          omega
      · rw [set_other e]
        refine ite_congr (propext ⟨fun ⟨t, a, b⟩ => ⟨t, by omega, b⟩, fun ⟨t, a, b⟩ => ⟨t, ?_, b⟩⟩)
          (fun _ => rfl) fun _ => rfl
        have : t ≠ n := fun q => e (by rw [← b, q])
        omega
  rw [all]
  funext i
  refine ite_congr (propext ⟨fun ⟨t, a, b⟩ => ?_, fun h => ?_⟩) (fun _ => rfl) fun _ => rfl
  · simp only [p, outside] at b; split at b <;> omega
  · by_cases neg : i < 0
    · exact ⟨(i + before).toNat, by omega, by simp only [p, outside]; split <;> omega⟩
    · exact ⟨(i - length + before).toNat, by omega, by simp only [p, outside]; split <;> omega⟩

theorem repeated_eq {P x : Int} (length r q : Int) (h0 : 0 ≤ x) (h1 : x < P) :
    repeated P length r (x + P * q) = if length ≤ x then P - x - r else x := by
  have hP : 0 < P := by omega
  have lo := Int.lt_tmod_of_pos (x + P * q) hP
  have hi := Int.tmod_lt_of_pos (x + P * q) hP
  have d := Int.mul_tdiv_add_tmod (x + P * q) P
  have key : (if (x + P * q).tmod P < 0 then (x + P * q).tmod P + P else (x + P * q).tmod P) = x := by
    generalize (x + P * q).tmod P = y at *
    generalize (x + P * q).tdiv P = u at *
    have low : (if y < 0 then y + P else y) % P = (if y < 0 then y + P else y) :=
      Int.emod_eq_of_lt (by split <;> omega) (by split <;> omega)
    rw [← low, ← Int.emod_eq_of_lt h0 h1, ← Int.add_mul_emod_self_left x P q, ← d]
    split
    · rw [Int.add_emod_right, Int.add_comm, Int.add_mul_emod_self_left]
    · rw [Int.add_comm, Int.add_mul_emod_self_left]
  simp only [repeated, key]

theorem repeated_emod {P : Int} (hP : 0 < P) (length r i : Int) :
    repeated P length r i = if length ≤ i % P then P - i % P - r else i % P := by
  have := repeated_eq length r (i / P) (Int.emod_nonneg i (by omega : P ≠ 0)) (Int.emod_lt_of_pos i hP)
  rwa [Int.emod_add_mul_ediv] at this

theorem repeated_period {P : Int} (hP : 0 < P) (length r i q : Int) :
    repeated P length r (i + P * q) = repeated P length r i := by
  rw [repeated_emod hP, repeated_emod hP, Int.add_mul_emod_self_left]

theorem repeated_nonneg {P : Int} (hP : 0 < P) (length i : Int) {r : Int} (hr : r ≤ 1) :
    0 ≤ repeated P length r i := by
  have := Int.emod_nonneg i (by omega : P ≠ 0)
  have := Int.emod_lt_of_pos i hP
  rw [repeated_emod hP]; split <;> omega

theorem repeated_mid {P length : Int} (r : Int) (h : length ≤ P) (i : Int) (h0 : 0 ≤ i) (h1 : i < length) :
    repeated P length r i = i := by
  have := repeated_eq length r 0 h0 (by omega : i < P)
  rwa [Int.mul_zero, Int.add_zero, ite_eq_right (by omega)] at this

/-- Every place reads the line, or is constant. -/
theorem element_lt (mode : Mode) {length : Int} (hl : 0 < length) (i : Int) : element mode length i < length := by
  have rep {P : Int} (r : Int) (hP : 0 < P) (h : P - length - r < length) : repeated P length r i < length := by
    have := Int.emod_lt_of_pos i hP
    rw [repeated_emod hP]; split <;> omega
  cases mode <;> simp only [element]
  · split <;> omega
  · exact rep _ hl (by omega)
  · exact rep _ (by omega) (by omega)
  · split
    · exact rep _ (by omega) (by omega)
    · exact rep _ (by omega) (by omega)
  · omega

section
variable {E : Int → Int} {length : Nat} {value : α} {m : Mem α} {lo hi : Int}

theorem extended_read (mid : ∀ i : Int, 0 ≤ i → i < length → E i = i) {s : Int} (h : lo ≤ s) (h' : s < hi)
    (pos : 0 ≤ E s) : extended E length value lo hi m s = m (E s) := by
  simp only [extended]
  split
  · rw [ite_eq_right (by omega)]
  · rw [mid s (by omega) (by omega)]

theorem copy_down (mid : ∀ i : Int, 0 ≤ i → i < length → E i = i) {n : Nat} {dst src sstep : Int} (hd : dst = lo - 1)
    (h0 : lo ≤ 0) (hh : length ≤ hi)
    (from_ : ∀ t : Nat, t < n → lo - t ≤ src + sstep * t ∧ src + sstep * t < hi ∧ 0 ≤ E (lo - 1 - t) ∧
      E (src + sstep * t) = E (lo - 1 - t)) :
    copy n dst (-1) src sstep (extended E length value lo hi m) = extended E length value (lo - n) hi m := by
  induction n with
  | zero => simp [copy, loop]
  | succ n ih =>
    have ⟨a, b, c, d⟩ := from_ n (by omega)
    have step := ih fun t ht => from_ t (by omega)
    simp only [copy] at step ⊢
    rw [loop, step, extended_read mid a b (by omega), d]
    funext i
    by_cases e : i = dst + -1 * n
    · have : lo - 1 - (n : Int) = i := by omega
      rw [this] at c ⊢
      rw [← e, set_same]
      simp only [extended]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [set_other e]
      simp only [extended]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem copy_up (mid : ∀ i : Int, 0 ≤ i → i < length → E i = i) {n : Nat} {dst src sstep : Int} (hd : dst = hi)
    (hh : length ≤ hi)
    (from_ : ∀ t : Nat, t < n → lo ≤ src + sstep * t ∧ src + sstep * t < hi + t ∧ 0 ≤ E (hi + t) ∧
      E (src + sstep * t) = E (hi + t)) :
    copy n dst 1 src sstep (extended E length value lo hi m) = extended E length value lo (hi + n) m := by
  induction n with
  | zero => simp [copy, loop]
  | succ n ih =>
    have ⟨a, b, c, d⟩ := from_ n (by omega)
    have step := ih fun t ht => from_ t (by omega)
    simp only [copy] at step ⊢
    rw [loop, step, extended_read mid a b (by omega), d]
    funext i
    by_cases e : i = dst + 1 * n
    · have : hi + (n : Int) = i := by omega
      rw [this] at c ⊢
      rw [← e, set_same]
      simp only [extended]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · rw [set_other e]
      simp only [extended]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem fill_eq (n : Nat) (dst : Int) (v : α) (m : Mem α) :
    fill n dst v m = fun i => if dst ≤ i ∧ i < dst + n then v else m i := by
  induction n with
  | zero => funext i; rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    simp only [fill] at ih ⊢
    rw [loop, ih]
    funext i
    by_cases e : i = dst + n
    · rw [← e, set_same, ite_eq_left (by omega)]
    · rw [set_other e]
      exact ite_congr (propext (by omega)) (fun _ => rfl) fun _ => rfl

theorem extended_none : extended E length value 0 length m = m := by
  funext i; exact ite_eq_right (by omega)

end

/-- The loops of SciPy copy to each place outside the line the element that the formula names. -/
theorem extendLine_eq (mode : Mode) {length : Nat} (hl : 0 < length) (before after : Nat) (value : α) (m : Mem α) :
    extendLine mode length before after value m =
      extended (element mode length) length value (-before) (length + after) m := by
  have near (E : Int → Int) (h : ∀ i : Int, i < 0 → E i = 0) (h' : ∀ i : Int, length ≤ i → E i = length - 1) :
      fill after length (fill before (-before) (m 0) m (length - 1)) (fill before (-before) (m 0) m) =
        extended E length value (-before) (length + after) m := by
    funext i
    simp only [fill_eq, extended]
    by_cases a : i < 0
    · rw [ite_eq_right (by omega), h i a]
      exact ite_congr (propext (by omega)) (fun _ => by simp) fun _ => rfl
    · by_cases b : length ≤ i
      · rw [h' i b]
        by_cases c : i < length + after
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  cases mode
  · exact near _ (fun i h => by simp only [element]; rw [ite_eq_left h])
      (fun i h => by simp only [element]; rw [ite_eq_right (by omega)])
  · let E := repeated length length 0
    have hP : (0 : Int) < length := by omega
    have mid := repeated_mid 0 (Int.le_refl (length : Int))
    have pos (i : Int) := repeated_nonneg hP length i (r := 0) (by omega)
    have same (i q : Int) := repeated_period hP length 0 i q
    have e : m = extended E length value 0 length m := extended_none.symm
    have h1 := copy_down (E := E) (value := value) (m := m) (lo := 0) (hi := length) (n := before) (dst := -1)
      (src := length - 1) (sstep := -1) mid (by omega) (by omega) (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ (-1)]; congr 1; omega⟩
    have h2 := copy_up (E := E) (value := value) (m := m) (lo := 0 - before) (hi := length) (n := after)
      (src := 0) (sstep := 1) mid rfl (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ 1]; congr 1; omega⟩
    rw [← e] at h1
    simp only [extendLine]
    rw [h1, h2, Int.zero_sub]
    rfl
  · let P : Int := 2 * length
    let E := repeated P length 1
    have hP : 0 < P := by omega
    have mid := repeated_mid (P := P) (length := length) 1 (by omega)
    have pos (i : Int) := repeated_nonneg hP length i (r := 1) (by omega)
    have same (i q : Int) := repeated_period hP length 1 i q
    have at_ (x q : Int) := repeated_eq (P := P) (x := x) length 1 q
    have e : m = extended E length value 0 length m := extended_none.symm
    let a := min before length
    let b := min after length
    have h1 := copy_down (E := E) (value := value) (m := m) (lo := 0) (hi := length) (n := a) (dst := -1)
      (src := 0) (sstep := 1) mid (by omega) (by omega) (by omega)
      fun t ht => ⟨by omega, by omega, pos _, by
        have := at_ (P - 1 - t) (-1) (by omega) (by omega)
        rw [ite_eq_left (by omega)] at this
        simp only [E]
        rw [mid _ (by omega) (by omega), show (0 : Int) - 1 - t = P - 1 - t + P * (-1) by omega, this]
        omega⟩
    have h2 := copy_down (E := E) (value := value) (m := m) (lo := 0 - a) (hi := length) (n := before - a)
      (dst := -1 - a) (src := length - 1) (sstep := -1) mid (by omega) (by omega) (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ (-1)]; congr 1; omega⟩
    have h3 := copy_up (E := E) (value := value) (m := m) (lo := 0 - a - (before - a : Nat)) (hi := length) (n := b)
      (src := length - 1) (sstep := -1) mid rfl (by omega)
      fun t ht => ⟨by omega, by omega, pos _, by
        have := at_ (length + t) 0 (by omega) (by omega)
        rw [ite_eq_left (by omega), Int.mul_zero, Int.add_zero] at this
        simp only [E]
        rw [mid _ (by omega) (by omega), this]
        omega⟩
    have h4 := copy_up (E := E) (value := value) (m := m) (lo := 0 - a - (before - a : Nat)) (hi := length + b)
      (n := after - b) (src := 0) (sstep := 1) mid rfl (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ 1]; congr 1; omega⟩
    rw [← e] at h1
    simp only [extendLine]
    rw [h1, h2, h3, h4]
    simp only [E, P]
    congr 1 <;> omega
  · by_cases one : length = 1
    · subst one
      rw [extendLine, ite_eq_left rfl]
      refine near _ (fun i _ => ?_) (fun i _ => ?_) <;> simp only [element] <;>
        rw [ite_eq_right (by omega), repeated_emod (by omega)] <;> simp <;> omega
    let P : Int := 2 * length - 2
    let E := repeated P length 0
    have hP : 0 < P := by omega
    have mid := repeated_mid (P := P) (length := length) 0 (by omega)
    have pos (i : Int) := repeated_nonneg hP length i (r := 0) (by omega)
    have same (i q : Int) := repeated_period hP length 0 i q
    have at_ (x q : Int) := repeated_eq (P := P) (x := x) length 0 q
    have e : m = extended E length value 0 length m := extended_none.symm
    let a := min before (length - 1)
    let b := min after (length - 1)
    have h1 := copy_down (E := E) (value := value) (m := m) (lo := 0) (hi := length) (n := a) (dst := -1)
      (src := 1) (sstep := 1) mid (by omega) (by omega) (by omega)
      fun t ht => ⟨by omega, by omega, pos _, by
        have := at_ (P - 1 - t) (-1) (by omega) (by omega)
        simp only [E]
        rw [mid _ (by omega) (by omega), show (0 : Int) - 1 - t = P - 1 - t + P * (-1) by omega, this]
        split <;> omega⟩
    have h2 := copy_down (E := E) (value := value) (m := m) (lo := 0 - a) (hi := length) (n := before - a)
      (dst := -1 - a) (src := length - 2) (sstep := -1) mid (by omega) (by omega) (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ (-1)]; congr 1; omega⟩
    have h3 := copy_up (E := E) (value := value) (m := m) (lo := 0 - a - (before - a : Nat)) (hi := length) (n := b)
      (src := length - 2) (sstep := -1) mid rfl (by omega)
      fun t ht => ⟨by omega, by omega, pos _, by
        simp only [E]
        rw [mid _ (by omega) (by omega)]
        by_cases last : t + 2 = length
        · have := at_ 0 1 (by omega) (by omega)
          rw [ite_eq_right (by omega)] at this
          rw [show (length : Int) + t = 0 + P * 1 by omega, this]; omega
        · have := at_ (length + t) 0 (by omega) (by omega)
          rw [ite_eq_left (by omega), Int.mul_zero, Int.add_zero] at this
          rw [this]; omega⟩
    have h4 := copy_up (E := E) (value := value) (m := m) (lo := 0 - a - (before - a : Nat)) (hi := length + b)
      (n := after - b) (src := 1) (sstep := 1) mid rfl (by omega)
      fun t _ => ⟨by omega, by omega, pos _, by simp only [E]; rw [← same _ 1]; congr 1; omega⟩
    rw [← e] at h1
    simp only [extendLine]
    rw [ite_eq_right one, h1, h2, h3, h4]
    have el : element .mirror length = E := by
      funext i; simp only [element]; rw [ite_eq_left (by omega)]
    rw [el]
    congr 1 <;> omega
  · funext i
    simp only [extendLine, fill_eq, extended, element]
    by_cases a : i < 0
    · rw [ite_eq_right (by omega)]
      exact ite_congr (propext (by omega)) (fun _ => by simp) fun _ => rfl
    · by_cases b : length ≤ i ∧ i < length + after
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ## The order of the copies -/

/-- A list of the elements `(ii, kk)` of a group in which each occurs once. -/
structure Once (length W : Nat) (order : List (Nat × Nat)) : Prop where
  nodup : order.Nodup
  mem : ∀ c, c ∈ order ↔ c.1 < length ∧ c.2 < W

/-- Element after element of all lines: the second loop of `LOOP_OVER_GROUP`, and the copies of adjacent lines -/
def byElement (length W : Nat) : List (Nat × Nat) :=
  (List.range length).flatMap fun ii => (List.range W).map fun kk => (ii, kk)

/-- The first loop of `LOOP_OVER_GROUP`: tiles of `W` elements, line after line, `_jj = q * W` -/
def byTile (length W : Nat) : List (Nat × Nat) :=
  (List.range ((length + W - 1) / W)).flatMap fun q => (List.range W).flatMap fun kk =>
    (List.range (min (q * W + W) length - q * W)).map fun t => (q * W + t, kk)

/-- Line after line, as SciPy does -/
def byLine (length W : Nat) : List (Nat × Nat) :=
  (List.range W).flatMap fun kk => (List.range length).map fun ii => (ii, kk)

theorem nodup_flatMap {l : List σ} {f : σ → List τ} (hl : l.Nodup) (h : ∀ a ∈ l, (f a).Nodup)
    (apart : ∀ a b, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.mpr ⟨h, hl.imp fun ne => apart _ _ ne⟩

theorem nodup_map {l : List σ} {f : σ → τ} (hl : l.Nodup) (inj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hl.imp fun ne e => ne (inj _ _ e))

theorem once_byElement (length W : Nat) : Once length W (byElement length W) where
  nodup := nodup_flatMap List.nodup_range (fun _ _ => nodup_map List.nodup_range (by simp)) (by
    intro a b ne x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact ne (congrArg Prod.fst e))
  mem c := by simp [byElement, Prod.ext_iff]

theorem once_byLine (length W : Nat) : Once length W (byLine length W) where
  nodup := nodup_flatMap List.nodup_range (fun _ _ => nodup_map List.nodup_range (by simp)) (by
    intro a b ne x hx y hy e
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact ne (congrArg Prod.snd e))
  mem c := by
    obtain ⟨i, k⟩ := c
    simp only [byLine, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨fun ⟨_, a, _, b, e, f⟩ => ⟨by omega, by omega⟩, fun h => ⟨k, h.2, i, h.1, rfl, rfl⟩⟩

theorem once_byTile {length W : Nat} (hW : 0 < W) : Once length W (byTile length W) where
  nodup := by
    refine nodup_flatMap List.nodup_range (fun q _ => nodup_flatMap List.nodup_range
      (fun _ _ => nodup_map List.nodup_range (by simp)) ?_) ?_
    · intro a b ne x hx y hy e
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, rfl⟩ := hy
      exact ne (congrArg Prod.snd e)
    · intro a b ne x hx y hy e
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx hy
      obtain ⟨_, _, t, ht, rfl⟩ := hx
      obtain ⟨_, _, u, hu, rfl⟩ := hy
      have := congrArg Prod.fst e
      dsimp only at this
      exact ne (Int.ofNat.inj (cell_inj (W := W) (k := t) (j := u) (i := a) (e := b) (by omega) (by omega)
        (by exact_mod_cast this)).1)
  mem c := by
    obtain ⟨i, k⟩ := c
    simp only [byTile, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨q, _, kk, hk, t, ht, rfl, rfl⟩; omega
    · rintro ⟨hi, hk⟩
      have split := Nat.div_add_mod' i W
      have low := Nat.mod_lt i hW
      refine ⟨i / W, ?_, k, hk, i % W, by omega, split, rfl⟩
      rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul]
      omega

/-- Copying the elements of a group into the buffer, in any order. `x ii kk` is element `ii` of line `kk`. -/
def gather (W : Nat) (order : List (Nat × Nat)) (x : Nat → Nat → α) (g : Mem α) : Mem α :=
  order.foldl (fun g c => set g (c.1 * W + c.2) (x c.1 c.2)) g

theorem gather_lane {W k : Nat} (hk : k < W) {order : List (Nat × Nat)} (small : ∀ c ∈ order, c.2 < W)
    (x : Nat → Nat → α) (g : Mem α) (i : Nat) :
    lane W (gather W order x g) k i = if (i, k) ∈ order then x i k else lane W g k i := by
  induction order generalizing g with
  | nil => rw [ite_eq_right (by simp)]; rfl
  | cons c cs ih =>
    have := ih (fun c h => small c (List.mem_cons_of_mem _ h)) (set g (c.1 * W + c.2) (x c.1 c.2))
    simp only [gather, List.foldl_cons] at this ⊢
    rw [this]
    by_cases h : (i, k) ∈ cs
    · rw [ite_eq_left h, ite_eq_left (List.mem_cons_of_mem _ h)]
    · rw [ite_eq_right h]
      by_cases e : (i, k) = c
      · subst e
        rw [ite_eq_left List.mem_cons_self, lane, set_same]
      · rw [ite_eq_right (by simp [e, h]), lane, set_other, lane]
        intro q
        have := cell_inj hk (small c List.mem_cons_self) q
        exact e (Prod.ext (by have := this.1; omega) this.2)

/-! ## The array and both programs -/

/-- Reading element `i` of line `j` of the input, and writing one of the output. The lines are in the order
in which `NI_ITERATOR_NEXT` visits them, the same in both programs. -/
structure Arrays (S β γ : Type) where
  get : S → Nat → Nat → β
  put : S → Nat → Nat → γ → S

/-- What the output must not do. -/
structure Apart (M : Arrays S β γ) : Prop where
  /-- Writing an output line does not change a later input line. -/
  behind : ∀ s j i v j' i', j < j' → M.get (M.put s j i v) j' i' = M.get s j' i'
  /-- Writing two elements of the output gives the same in both orders. -/
  cells : ∀ s j i v j' i' v', (j, i) ≠ (j', i') →
    M.put (M.put s j i v) j' i' v' = M.put (M.put s j' i' v') j i v

/-- The second fact alone: the elements of the output are distinct places. -/
def Distinct (M : Arrays S β γ) : Prop := ∀ s j i v j' i' v', (j, i) ≠ (j', i') →
  M.put (M.put s j i v) j' i' v' = M.put (M.put s j' i' v') j i v

/-- An output that shares no element with the input `x` -/
def separate (x : Nat → Nat → β) : Arrays (Nat → Nat → γ) β γ where
  get _ := x
  put s j i v := fun a b => if a = j ∧ b = i then v else s a b

/-- The output is the input. -/
def inPlace : Arrays (Nat → Nat → β) β β where
  get s := s
  put s j i v := fun a b => if a = j ∧ b = i then v else s a b

theorem separate_apart (x : Nat → Nat → β) : Apart (separate x : Arrays (Nat → Nat → γ) β γ) where
  behind _ _ _ _ _ _ _ := rfl
  cells s j i v j' i' v' ne := by
    funext a b
    simp only [separate]
    by_cases h : a = j ∧ b = i
    · by_cases h' : a = j' ∧ b = i'
      · exact absurd (by rw [← h.1, ← h.2, ← h'.1, ← h'.2]) ne
      · rw [ite_eq_right h', ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

theorem inPlace_apart : Apart (inPlace : Arrays (Nat → Nat → β) β β) where
  behind s j i v j' i' lt := ite_eq_right (by omega)
  cells := (separate_apart (β := Nat) fun _ _ => 0).cells

/-- A filter for one line and for a group. The line is at `0`, …, `length - 1` of the buffer, with its extension
around it. Outside the line the output holds anything. -/
structure Pair (α : Type) (W length before after : Nat) where
  line : Mem α → Mem α
  group : Mem α → Mem α
  lanes : ∀ c k, k < W → ∀ i : Int, 0 ≤ i → i < length → lane W (group c) k i = line (lane W c k) i
  reads : ∀ c c', (∀ i : Int, -before ≤ i → i < length + after → c i = c' i) →
    ∀ i : Int, 0 ≤ i → i < length → line c i = line c' i

section
variable {W length before after : Nat} (M : Arrays S β γ) (load : β → α) (store : α → γ) (mode : Mode) (value : α)
  (K : Pair α W length before after)

/-- Copy line `j` into the buffer, extend it and filter it. `junk` is what the buffer held before. -/
def lineOut (junk : Mem α) (s : S) (j : Nat) : Mem α :=
  K.line (extendLine mode length before after value
    (loop (fun ii m => set m ii (load (M.get s j ii))) length junk))

/-- Copy a line from the buffer to the array. -/
def putLine (s : S) (j : Nat) (o : Mem α) : S := loop (fun ii s => M.put s j ii (store (o ii))) length s

/-- One turn of the `do` loop of SciPy: `lines` lines from `next` on go through the buffer. All are read before the
first one is written. -/
def lineTurn (junk : Nat → Mem α) (s : S) (next lines : Nat) : S :=
  loop (fun ii s' => putLine (length := length) M store s' (next + ii)
    (lineOut M load mode value K (junk ii) s (next + ii))) lines s

/-- `NI_ArrayToLineGroups` and the filter, for the group of the lines `j`, …, `j + W - 1` -/
def groupOut (junk : Mem α) (order : List (Nat × Nat)) (s : S) (j : Nat) : Mem α :=
  K.group (extendGroup W mode length before after value
    (gather W order (fun ii kk => load (M.get s (j + kk) ii)) junk))

/-- `NI_LineGroupsToArray`, for one group -/
def putGroup (order : List (Nat × Nat)) (s : S) (j : Nat) (o : Mem α) : S :=
  order.foldl (fun s c => M.put s (j + c.2) c.1 (store (o (c.1 * W + c.2)))) s

/-- One turn of the patch: as many groups as there are, then the other lines one by one. -/
def groupTurn (junk junk' : Nat → Mem α) (into from_ : Nat → List (Nat × Nat)) (s : S) (next lines : Nat) : S :=
  loop (fun ii s' => putLine (length := length) M store s' (next + (lines / W * W + ii))
    (lineOut M load mode value K (junk' ii) s (next + (lines / W * W + ii)))) (lines % W)
    (loop (fun g s' => putGroup (W := W) M store (from_ (next + g * W)) s' (next + g * W)
      (groupOut M load mode value K (junk g) (into (next + g * W)) s (next + g * W))) (lines / W) s)

/-- The `do` loop with the given numbers of lines for each turn -/
def turns (turn : Nat → S → Nat → Nat → S) : Nat → List Nat → Nat → S → S
  | _, [], _, s => s
  | t, lines :: rest, next, s => turns turn (t + 1) rest (next + lines) (turn t s next lines)

/-- The numbers of lines for a buffer of `room` lines: `min(room, array_lines - next_line)` -/
def sizes (room : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, left => if left = 0 then [] else min room left :: sizes room fuel (left - min room left)

theorem sizes_sum {room : Nat} (h : 0 < room) : ∀ fuel left, left ≤ fuel → (sizes room fuel left).sum = left := by
  intro fuel
  induction fuel with
  | zero => intro left h; simp [sizes]; omega
  | succ fuel ih =>
    intro left hl
    rw [sizes]
    split
    · simp; omega
    · rw [List.sum_cons, ih _ (by omega)]; omega

/-- What was in the buffer does not matter. -/
theorem lineOut_junk (junk junk' : Mem α) {s s' : S} {j : Nat} (h : ∀ i, M.get s j i = M.get s' j i)
    (hl : 0 < length) (i : Int) (h0 : 0 ≤ i) (h1 : i < length) :
    lineOut M load mode value K junk s j i = lineOut M load mode value K junk' s' j i := by
  refine K.reads _ _ (fun i a b => ?_) i h0 h1
  rw [extendLine_eq mode hl, extendLine_eq mode hl]
  have copied (junk : Mem α) (s : S) := loop_set (fun i : Int => load (M.get s j i.toNat)) length junk
  simp only [Int.toNat_natCast] at copied
  have lt := element_lt mode (length := length) (by omega)
  simp only [extended, copied, h]
  split
  · split
    · rfl
    · have := lt i
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem groupOut_lane {k : Nat} (hk : k < W) (hl : 0 < length) (junk junk' : Mem α) {order : List (Nat × Nat)}
    (once : Once length W order) (s : S) (j : Nat) (i : Int) (h0 : 0 ≤ i) (h1 : i < length) :
    lane W (groupOut M load mode value K junk order s j) k i = lineOut M load mode value K junk' s (j + k) i := by
  rw [groupOut, K.lanes _ k hk i h0 h1, extendGroup_lane hk mode length before after value
    (element_lt mode (by omega)), ← extendLine_eq mode hl]
  have same : lane W (gather W order (fun ii kk => load (M.get s (j + kk) ii)) junk) k =
      loop (fun ii m => set m ii (load (M.get s (j + k) ii))) length (lane W junk k) := by
    funext i
    have copied := loop_set (fun i : Int => load (M.get s (j + k) i.toNat)) length (lane W junk k) i
    simp only [Int.toNat_natCast] at copied
    rw [copied]
    by_cases h : 0 ≤ i
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [gather_lane hk fun c hc => ((once.mem c).mp hc).2]
      exact ite_congr (propext ((once.mem _).trans (by omega))) (fun _ => by simp) fun _ => rfl
    · rw [ite_eq_right (by omega)]
      have miss : ∀ (l : List (Nat × Nat)) (g : Mem α), (∀ c ∈ l, c.2 < W) →
          lane W (gather W l (fun ii kk => load (M.get s (j + kk) ii)) g) k i = lane W g k i := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons c cs ih =>
          intro g small
          simp only [gather, List.foldl_cons] at ih ⊢
          rw [ih _ fun c hc => small c (List.mem_cons_of_mem _ hc), lane, set_other, lane]
          intro q
          have := (cell_inj hk (small c List.mem_cons_self) q).1
          omega
      exact miss _ _ fun c hc => ((once.mem c).mp hc).2
  rw [same]
  exact lineOut_junk M load mode value K (lane W junk k) junk' (fun _ => rfl) hl i h0 h1

theorem foldl_range (f : σ → Nat → σ) (n : Nat) (s : σ) :
    (List.range n).foldl f s = loop (fun t s => f s t) n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem foldl_flatMap (f : σ → τ → σ) (g : Nat → List τ) (l : List Nat) (s : σ) :
    (l.flatMap g).foldl f s = l.foldl (fun s a => (g a).foldl f s) s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.foldl_append, ih]; rfl

/-- Writing a group in any order is writing its lines one after the other. -/
theorem putGroup_eq (cells : Distinct M) {order : List (Nat × Nat)} (once : Once length W order) (s : S) (j : Nat) (o : Mem α) :
    putGroup (W := W) M store order s j o =
      loop (fun kk s => putLine (length := length) M store s (j + kk) (lane W o kk)) W s := by
  have perm : order.Perm (byLine length W) := (List.perm_ext_iff_of_nodup once.nodup (once_byLine _ _).nodup).mpr
    fun c => (once.mem c).trans ((once_byLine _ _).mem c).symm
  rw [putGroup, perm.foldl_eq' ?_ s, byLine, foldl_flatMap, foldl_range]
  · refine loop_congr (fun kk _ s => ?_) s
    rw [List.foldl_map, foldl_range]; rfl
  · intro x _ y _ s
    by_cases e : x = y
    · rw [e]
    · refine cells _ _ _ _ _ _ _ fun q => e ?_
      have := Prod.mk.inj q
      exact Prod.ext this.2 (by omega)

theorem putLine_congr {o o' : Mem α} (h : ∀ i : Int, 0 ≤ i → i < length → o i = o' i) (s : S) (j : Nat) :
    putLine (length := length) M store s j o = putLine (length := length) M store s j o' :=
  loop_congr (fun ii hi s => by rw [h ii (by omega) (by omega)]) s

/-- One turn of the patch writes what a turn of SciPy with as many lines writes. -/
theorem groupTurn_eq (cells : Distinct M) (hl : 0 < length) (junk junk' junk'' : Nat → Mem α)
    {into from_ : Nat → List (Nat × Nat)}
    (once : ∀ j, Once length W (into j)) (once' : ∀ j, Once length W (from_ j)) (s : S) (next lines : Nat) :
    groupTurn M load store mode value K junk junk' into from_ s next lines =
      lineTurn M load store mode value K junk'' s next lines := by
  have rows (g : Nat) (s' : S) : putGroup (W := W) M store (from_ (next + g * W)) s' (next + g * W)
      (groupOut M load mode value K (junk g) (into (next + g * W)) s (next + g * W)) =
      loop (fun kk s' => putLine (length := length) M store s' (next + (g * W + kk))
        (lineOut M load mode value K (junk'' (g * W + kk)) s (next + (g * W + kk)))) W s' := by
    rw [putGroup_eq M store cells (once' _)]
    refine loop_congr (fun kk hk s' => ?_) s'
    rw [Nat.add_assoc]
    refine putLine_congr M store (fun i h0 h1 => ?_) ..
    rw [groupOut_lane M load mode value K hk hl _ (junk'' (g * W + kk)) (once _) s _ i h0 h1, Nat.add_assoc]
  have split : lines = lines / W * W + lines % W := (Nat.div_add_mod' _ _).symm
  rw [groupTurn, loop_congr (fun g _ s' => rows g s') s, lineTurn]
  conv => rhs; rw [split, loop_add, loop_mul]
  exact loop_congr (fun ii _ s' => putLine_congr M store
    (fun i h0 h1 => lineOut_junk M load mode value K _ _ (fun _ => rfl) hl i h0 h1) ..) _

/-- Reading, filtering and writing line after line, with no buffer for several. -/
def oneByOne (s : S) (lines : Nat) (junk : Mem α) : S :=
  loop (fun j s => putLine (length := length) M store s j (lineOut M load mode value K junk s j)) lines s

/-- The number of lines that go through the buffer in one turn does not matter. -/
theorem turns_eq (ap : Apart M) (hl : 0 < length) (junk : Nat → Nat → Mem α) (junk' : Mem α) (rest : List Nat) :
    ∀ (t next : Nat) (s : S), turns (fun t => lineTurn M load store mode value K (junk t)) t rest next
        (oneByOne M load store mode value K s next junk') =
      oneByOne M load store mode value K s (next + rest.sum) junk' := by
  induction rest with
  | nil => intros; simp [turns]
  | cons lines rest ih =>
    intro t next s
    rw [turns, List.sum_cons, ← Nat.add_assoc, ← ih (t + 1)]
    congr 1
    rw [oneByOne, oneByOne, loop_add, lineTurn]
    generalize loop _ next s = s
    -- the state while the turn writes, against the one at its start
    refine (loop_rel (n := lines) (fun ii (s' s'' : S) => s' = s'' ∧ ∀ j, next + ii ≤ j → ∀ i, M.get s' j i = M.get s j i)
      (fun ii _ s' s'' h => ?_) ⟨rfl, fun _ _ _ => rfl⟩).1
    obtain ⟨rfl, same⟩ := h
    have out : putLine (length := length) M store s' (next + ii) (lineOut M load mode value K (junk t ii) s (next + ii)) =
        putLine (length := length) M store s' (next + ii) (lineOut M load mode value K junk' s' (next + ii)) :=
      putLine_congr M store (fun i h0 h1 => lineOut_junk M load mode value K _ _
        (fun i => (same _ (Nat.le_refl _) i).symm) hl i h0 h1) ..
    refine ⟨out, fun j hj i => ?_⟩
    rw [← same j (by omega)]
    exact loop_miss (fun s => M.get s j i) (fun _ _ _ => ap.behind _ _ _ _ _ _ (by omega)) s'

/-- **The array holds the same after both programs**, with buffers of any size in either, whatever these held
before, and with any order of the copies between the array and a group. -/
theorem batch_eq (ap : Apart M) (hl : 0 < length) (lines : Nat) {room room' : Nat} (h : 0 < room) (h' : 0 < room')
    (junk junk' junk'' : Nat → Nat → Mem α) {into from_ : Nat → List (Nat × Nat)}
    (once : ∀ j, Once length W (into j)) (once' : ∀ j, Once length W (from_ j)) (s : S) :
    turns (fun t => groupTurn M load store mode value K (junk t) (junk' t) into from_) 0 (sizes room lines lines) 0 s =
      turns (fun t => lineTurn M load store mode value K (junk'' t)) 0 (sizes room' lines lines) 0 s := by
  have same : (fun t => groupTurn M load store mode value K (junk t) (junk' t) into from_) =
      fun t => lineTurn M load store mode value K (junk'' t) := by
    funext t s next n
    exact groupTurn_eq M load store mode value K ap.cells hl _ _ _ once once' s next n
  have one := turns_eq M load store mode value K ap hl junk'' (junk 0 0)
  have left := one (sizes room lines lines) 0 0 s
  have right := one (sizes room' lines lines) 0 0 s
  rw [sizes_sum h lines lines (Nat.le_refl _)] at left
  rw [sizes_sum h' lines lines (Nat.le_refl _)] at right
  rw [same]
  exact left.trans right.symm

/-- **Any overlap.** If both programs take the same numbers of lines, the array holds the same, whatever input or weights
the output overlaps. `F s` is the filter with the weights that the memory `s` holds: a turn reads them before it writes.
Only the elements of the output must be distinct places. -/
theorem same_lines_eq (cells : Distinct M) (hl : 0 < length) (F : S → Pair α W length before after)
    (junk junk' junk'' : Nat → Nat → Mem α) {into from_ : Nat → List (Nat × Nat)}
    (once : ∀ j, Once length W (into j)) (once' : ∀ j, Once length W (from_ j)) (counts : List Nat) (t next : Nat) (s : S) :
    turns (fun t s => groupTurn M load store mode value (F s) (junk t) (junk' t) into from_ s) t counts next s =
      turns (fun t s => lineTurn M load store mode value (F s) (junk'' t) s) t counts next s := by
  have same : (fun t s => groupTurn M load store mode value (F s) (junk t) (junk' t) into from_ s) =
      fun t s => lineTurn M load store mode value (F s) (junk'' t) s := by
    funext t s next n
    exact groupTurn_eq M load store mode value (F s) cells hl _ _ _ once once' s next n
  rw [same]

end

/-- Two buffers that both hold all lines take the same numbers of lines. So the patch may round up then. -/
theorem sizes_all {lines room room' : Nat} (h : lines ≤ room) (h' : lines ≤ room') :
    sizes room lines lines = sizes room' lines lines := by
  cases lines with
  | zero => rfl
  | succ n =>
    have rest : ∀ room fuel, sizes room fuel 0 = [] := fun room fuel => by cases fuel <;> simp [sizes]
    rw [sizes, sizes, Nat.min_eq_right h, Nat.min_eq_right h', Nat.sub_self, rest, rest]

/-! ## The test for shared memory -/

/-- An array of NumPy: its first byte, the bytes of an element, and the length and the step of each axis -/
structure View where
  start : Int
  itemsize : Nat
  axes : List (Nat × Int)

/-- An index has a place on each axis. -/
def Inside : List (Nat × Int) → List Nat → Prop
  | [], [] => True
  | (n, _) :: axes, i :: index => i < n ∧ Inside axes index
  | _, _ => False

/-- The bytes from the start of the array to an element -/
def offset : List (Nat × Int) → List Nat → Int
  | (_, step) :: axes, i :: index => i * step + offset axes index
  | _, _ => 0

/-- The loop over the axes in `_ranges_overlap`: `size` is `stride * (dim - 1)`. -/
def grow (axes : List (Nat × Int)) (r : Int × Int) : Int × Int :=
  axes.foldl (fun r a => if a.2 * ((a.1 : Int) - 1) < 0 then (r.1 + a.2 * ((a.1 : Int) - 1), r.2)
    else (r.1, r.2 + a.2 * ((a.1 : Int) - 1))) r

/-- `low` and `high` of `_ranges_overlap` -/
def View.range (a : View) : Int × Int := grow a.axes (a.start, a.start + a.itemsize)

/-- `_ranges_overlap` -/
def rangesOverlap (a b : View) : Bool := decide (a.range.1 < b.range.2 ∧ b.range.1 < a.range.2)

theorem step_between {i n : Nat} (h : i < n) (step : Int) :
    (step * ((n : Int) - 1) < 0 → step * ((n : Int) - 1) ≤ i * step ∧ i * step ≤ 0) ∧
      (¬ step * ((n : Int) - 1) < 0 → 0 ≤ i * step ∧ i * step ≤ step * ((n : Int) - 1)) := by
  have hi : (i : Int) ≤ n - 1 := by omega
  have h0 : (0 : Int) ≤ i := by omega
  rw [Int.mul_comm step]
  constructor
  · intro neg
    have hs : step ≤ 0 := by
      refine Int.not_lt.mp fun pos => absurd neg (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))
    exact ⟨Int.mul_le_mul_of_nonpos_right hi hs, Int.mul_nonpos_of_nonneg_of_nonpos h0 hs⟩
  · intro pos
    by_cases hs : 0 ≤ step
    · exact ⟨Int.mul_nonneg h0 hs, Int.mul_le_mul_of_nonneg_right hi hs⟩
    · have one : (n : Int) - 1 = 0 := by
        refine Int.le_antisymm (Int.not_lt.mp fun far => pos (Int.mul_neg_of_pos_of_neg far (by omega))) (by omega)
      have : (i : Int) = 0 := by omega
      simp [this, one]

theorem grow_covers (axes : List (Nat × Int)) : ∀ (index : List Nat) (low high : Int), Inside axes index →
    (grow axes (low, high)).1 ≤ low + offset axes index ∧ high + offset axes index ≤ (grow axes (low, high)).2 := by
  induction axes with
  | nil => intro index low high h; cases index <;> simp_all [grow, offset, Inside]
  | cons a axes ih =>
    obtain ⟨n, step⟩ := a
    intro index low high h
    cases index with
    | nil => exact absurd h (by simp [Inside])
    | cons i index =>
      have between := step_between h.1 step
      rw [grow, List.foldl_cons, offset]
      dsimp only
      split
      · next neg =>
        have b := between.1 neg
        have := ih index (low + step * ((n : Int) - 1)) high h.2
        rw [grow] at this
        omega
      · next pos =>
        have b := between.2 pos
        have := ih index low (high + step * ((n : Int) - 1)) h.2
        rw [grow] at this
        omega

/-- **If `_ranges_overlap` says no, the two arrays share no byte.** -/
theorem ranges_apart {a b : View} (no : rangesOverlap a b = false) {index index' : List Nat} (h : Inside a.axes index)
    (h' : Inside b.axes index') {p q : Nat} (hp : p < a.itemsize) (hq : q < b.itemsize) :
    a.start + offset a.axes index + p ≠ b.start + offset b.axes index' + q := by
  have ca := grow_covers a.axes index a.start (a.start + a.itemsize) h
  have cb := grow_covers b.axes index' b.start (b.start + b.itemsize) h'
  rw [rangesOverlap, decide_eq_false_iff_not, View.range, View.range] at no
  exact fun e => no (by omega)

/-- Arrays that only touch are apart. The second one runs backwards. -/
example : rangesOverlap ⟨0, 8, [(4, 8)]⟩ ⟨56, 8, [(4, -8)]⟩ = false ∧
    rangesOverlap ⟨0, 8, [(4, 8)]⟩ ⟨48, 8, [(4, -8)]⟩ = true := by decide

/-! ## The three filters -/

/-- `NI_Correlate1D`. The pointer `iline` is `size1` after the start of the buffer, and the line starts at
`size1 + origin`. The patch has `H = 8` results at once and `m = 2`. -/
def correlate (F : Filter α) (m H : Nat) {length before after : Nat} (origin : Int)
    (hb : before = F.size1 + origin) (ha : after = F.size2 - origin) (junk out out' : Mem α) :
    Pair α (m * H) length before after where
  line c := correlateLine A F length (fun i => c (i - origin)) out
  group c := correlateGroup A F m H length junk (fun a => c (a - origin * (m * H : Nat))) out'
  lanes c k hk i h0 h1 := by
    rw [correlate_lane A F hk, correlateLine_eq, correlateLine_eq,
      loop_set (fun ll => F.at A fun j => lane (m * H) (fun a => c (a - origin * (m * H : Nat))) k (ll + j)),
      loop_set (fun ll => F.at A fun j => lane (m * H) c k (ll + j - origin)), ite_eq_left ⟨h0, h1⟩, ite_eq_left ⟨h0, h1⟩]
    congr 1
    funext j
    simp only [lane]
    rw [Int.sub_mul]
    congr 1
    omega
  reads c c' h i h0 h1 := by
    rw [correlateLine_eq, correlateLine_eq, loop_set (fun ll => F.at A fun j => c (ll + j - origin)),
      loop_set (fun ll => F.at A fun j => c' (ll + j - origin)), ite_eq_left ⟨h0, h1⟩, ite_eq_left ⟨h0, h1⟩]
    exact F.at_congr A fun j _ _ => h _ (by omega) (by omega)

/-- `NI_UniformFilter1D`: `before` is `size1 + origin` and `after` is `size2 - origin`. -/
def uniform (W : Nat) {length before after size : Nat} (hs : size = before + after + 1) (hl : 0 < length)
    (out out' : Mem α) : Pair α W length before after where
  line c := uniformLine A size length (fun i => c (i - before)) out
  group c := uniformGroup A W size length (fun a => c (a - before * W)) out'
  lanes c k hk i h0 h1 := by
    rw [uniform_lane A hk]
    refine uniformLine_congr A hl _ _ (fun j _ _ => ?_) h0 h1
    simp only [lane]
    rw [Int.sub_mul]
    congr 1
    omega
  reads c c' h i h0 h1 := uniformLine_congr A hl _ _ (fun j _ _ => h _ (by omega) (by omega)) h0 h1

def Agree (n : Nat) (c c' : Mem α) : Prop := ∀ i : Int, 0 ≤ i → i < n → c i = c' i

theorem Agree.set {n : Nat} {c c' : Mem α} (h : Agree n c c') (e : Int) {v v' : α} (hv : v = v') :
    Agree n (set c e v) (set c' e v') := by
  intro i h0 h1
  simp only [LineBatch.set, hv, h i h0 h1]

theorem causalLine_congr {n : Nat} (hn : 1 < n) (init : Init) (z : α) {c c' : Mem α} (h : Agree n c c') :
    Agree n (causalLine A init n z c) (causalLine A init n z c') := by
  cases init <;> simp only [causalLine]
  · have r := loop_rel (n := n - 2) (fun _ (r r' : Mem α × α) => Agree n r.1 r'.1 ∧ r.2 = r'.2)
      (f := fun t r => (set r.1 0 (A.pair (r.1 0) r.2 (r.1 (t + 1)) (A.pow z (n - 1)) (r.1 (n - 1 - (t + 1)))), A.next r.2 z))
      (g := fun t r => (set r.1 0 (A.pair (r.1 0) r.2 (r.1 (t + 1)) (A.pow z (n - 1)) (r.1 (n - 1 - (t + 1)))), A.next r.2 z))
      (fun t _ r r' e => ⟨e.1.set _ (by
        rw [e.2, e.1 0 (by omega) (by omega), e.1 (t + 1) (by omega) (by omega), e.1 (n - 1 - (t + 1)) (by omega) (by omega)]),
        by dsimp only; rw [e.2]⟩)
      (s := (set c 0 (A.start (c 0) (A.pow z (n - 1)) (c (n - 1))), z))
      (s' := (set c' 0 (A.start (c' 0) (A.pow z (n - 1)) (c' (n - 1))), z))
      ⟨h.set _ (by rw [h 0 (by omega) (by omega), h (n - 1) (by omega) (by omega)]), rfl⟩
    exact r.1.set _ (by rw [r.1 0 (by omega) (by omega)])
  · have r := loop_rel (n := n - 1) (fun _ (r r' : Mem α × α) => Agree n r.1 r'.1 ∧ r.2 = r'.2)
      (f := fun t r => (set r.1 0 (A.step (r.1 0) r.2 (r.1 (n - (t + 1)))), A.next r.2 z))
      (g := fun t r => (set r.1 0 (A.step (r.1 0) r.2 (r.1 (n - (t + 1)))), A.next r.2 z))
      (fun t _ r r' e => ⟨e.1.set _ (by
        rw [e.2, e.1 0 (by omega) (by omega), e.1 (n - (t + 1)) (by omega) (by omega)]), by dsimp only; rw [e.2]⟩)
      (s := (c, z)) (s' := (c', z)) ⟨h, rfl⟩
    exact r.1.set _ (by rw [r.1 0 (by omega) (by omega), r.2])
  · rw [h 0 (by omega) (by omega), h (n - 1) (by omega) (by omega)]
    refine h.set _ ?_
    congr 2
    exact loop_congr (fun t _ r => by rw [h (t + 1) (by omega) (by omega), h (n - 1 - (t + 1)) (by omega) (by omega)]) _

theorem anticausalLine_congr {n : Nat} (hn : 1 < n) (init : Init) (z : α) {c c' : Mem α} (h : Agree n c c') :
    Agree n (anticausalLine A init n z c) (anticausalLine A init n z c') := by
  cases init <;> simp only [anticausalLine]
  · exact h.set _ (by rw [h (n - 2) (by omega) (by omega), h (n - 1) (by omega) (by omega)])
  · have r := loop_rel (n := n - 1) (fun _ (r r' : Mem α × α) => Agree n r.1 r'.1 ∧ r.2 = r'.2)
      (f := fun t r => (set r.1 (n - 1) (A.step (r.1 (n - 1)) r.2 (r.1 t)), A.next r.2 z))
      (g := fun t r => (set r.1 (n - 1) (A.step (r.1 (n - 1)) r.2 (r.1 t)), A.next r.2 z))
      (fun t _ r r' e => ⟨e.1.set _ (by
        rw [e.2, e.1 (n - 1) (by omega) (by omega), e.1 t (by omega) (by omega)]), by dsimp only; rw [e.2]⟩)
      (s := (c, z)) (s' := (c', z)) ⟨h, rfl⟩
    exact r.1.set _ (by rw [r.1 (n - 1) (by omega) (by omega), r.2])
  · exact h.set _ (by rw [h (n - 1) (by omega) (by omega)])

theorem splineLine_congr (init : Init) (gain : α) (poles : List α) (n : Nat) {c c' : Mem α} (h : Agree n c c') :
    Agree n (splineLine A init gain poles n c) (splineLine A init gain poles n c') := by
  rw [splineLine, splineLine]
  split
  · rename_i hn
    have scaled : Agree n (loop (fun i c => set c i (A.scale (c i) gain)) n c)
        (loop (fun i c => set c i (A.scale (c i) gain)) n c') :=
      loop_rel (n := n) (fun _ => Agree n) (f := fun i c => set c i (A.scale (c i) gain))
        (g := fun i c => set c i (A.scale (c i) gain))
        (fun t _ s s' e => e.set _ (by rw [e t (by omega) (by omega)])) h
    generalize loop _ n c = c at scaled
    generalize loop _ n c' = c' at scaled
    induction poles generalizing c c' with
    | nil => exact scaled
    | cons z zs ih =>
      refine ih _ _ ?_
      have up := loop_rel (n := n - 1) (fun _ => Agree n)
        (f := fun t c => set c (t + 1) (A.step (c (t + 1)) z (c t))) (g := fun t c => set c (t + 1) (A.step (c (t + 1)) z (c t)))
        (fun t _ s s' e => e.set _ (by rw [e (t + 1) (by omega) (by omega), e t (by omega) (by omega)]))
        (causalLine_congr A hn init z scaled)
      exact loop_rel (n := n - 1) (fun _ => Agree n)
        (f := fun t c => set c (n - 2 - t) (A.back z (c (n - 2 - t + 1)) (c (n - 2 - t))))
        (g := fun t c => set c (n - 2 - t) (A.back z (c (n - 2 - t + 1)) (c (n - 2 - t))))
        (fun t _ s s' e => e.set _ (by
          rw [e (n - 2 - t + 1) (by omega) (by omega), e (n - 2 - t) (by omega) (by omega)]))
        (anticausalLine_congr A hn init z up)
  · exact h

/-- `NI_SplineFilter1D`, which has one buffer and no extension. -/
def spline (W : Nat) (init : Init) (gain : α) (poles : List α) (length : Nat) (junk : Mem α) :
    Pair α W length 0 0 where
  line := splineLine A init gain poles length
  group := splineGroup A W init gain poles length junk
  lanes c k hk i _ _ := by rw [spline_lane A hk]
  reads c c' h := splineLine_congr A init gain poles length fun i h0 h1 => h i (by omega) (by omega)

/-- A group stays in the place of its lines, `NI_GET_LINE(buffer, first)` to `NI_GET_LINE(buffer, first + W)`. -/
theorem place {W size first ii kk : Nat} (hi : ii < size) (hk : kk < W) :
    first * size + (ii * W + kk) < (first + W) * size := by
  have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  rw [Nat.add_mul, Nat.mul_comm W size]
  omega

/-- An example of `batch_eq`: `uniform_filter1d` in place, for groups of 16 lines with SciPy's order of the copies. -/
example {size before after length : Nat} (hs : size = before + after + 1) (hl : 0 < length) (mode : Mode) (cval : α)
    (load : β → α) (store : α → β) (junk : Mem α) (junks : Nat → Nat → Mem α) (lines room : Nat) (hr : 0 < room)
    (x : Nat → Nat → β) :
    let K := uniform A 16 hs hl junk junk
    turns (fun t => groupTurn inPlace load store mode cval K (junks t) (junks t) (fun _ => byElement length 16)
      (fun _ => byElement length 16)) 0 (sizes (16 * room) lines lines) 0 x =
    turns (fun t => lineTurn inPlace load store mode cval K (junks t)) 0 (sizes room lines lines) 0 x :=
  batch_eq _ load store mode cval _ inPlace_apart hl lines (by omega) hr _ _ _
    (fun _ => once_byElement length 16) (fun _ => once_byElement length 16) x

/-! ## Where the results differ -/

/-- Whole numbers with two digits: a number from 100 on loses its last digit. -/
def twoDigits (x : Nat) : Nat := if x < 100 then x else x / 10 * 10

/-- An arithmetic for the example, with or without a fused multiply-add in `sum += a * w` -/
def toy (fused : Bool) : Steps Nat where
  first a w := twoDigits (a * w)
  even s a b w := twoDigits (s + twoDigits (twoDigits (a + b) * w))
  odd s a b w := twoDigits (s + twoDigits (twoDigits (a - b) * w))
  plain s a w := if fused then twoDigits (s + a * w) else twoDigits (s + twoDigits (a * w))
  zero := 0
  add s a := twoDigits (s + a)
  slide s b a := twoDigits (s + (b - a))
  mean s n := s / n
  scale a b := twoDigits (a * b)
  pow a n := a ^ n
  next a b := twoDigits (a * b)
  start a _ _ := a
  pair s _ _ _ _ := s
  step s z a := twoDigits (s + twoDigits (z * a))
  mirrorEnd s _ := s
  mirrorLast _ _ b := b
  wrapEnd s _ := s
  wrapLast s _ _ := s
  reflectEnd c _ _ _ := c
  reflectLast c _ := c
  back _ a b := a - b

/-- A compiler that fuses `sum += a * w` for a group and not for a line, or the other way round, changes the
result: 5 * 1 + 15 * 7. -/
theorem fused_differs :
    let F : Filter Nat := ⟨.general, fun j => if j = 0 then 1 else 7, 1, 0, trivial⟩
    let x : Mem Nat := fun i => if i = 0 then 5 else 15
    correlateLine (toy true) F 1 x (fun _ => 0) 0 ≠ correlateLine (toy false) F 1 x (fun _ => 0) 0 := by
  decide +kernel

/-- The extension of `mirror` is not that of `reflect`. -/
theorem other_end_differs : element .mirror 4 (-1) ≠ element .reflect 4 (-1) := by decide

/-- A filter that changes nothing, on lines of one element -/
def same : Pair Nat 4 1 0 0 where
  line c := c
  group c := c
  lanes _ _ _ _ _ _ := rfl
  reads _ _ h i h0 h1 := h i (by omega) (by omega)

/-- `base[2 + j]` is input line `j`, and `base[2 * j]` is output line `j`. -/
def overlapping : Arrays (Nat → Nat) Nat Nat where
  get s j _ := s (2 + j)
  put s j _ v := fun a => if a = 2 * j then v else s a

/-- **An output that overlaps the input in part.** Three lines fit in SciPy's buffer, so lines 3 and 4 go through it
together, and output line 4 gets 6, the number of its input line. A buffer for a full group of 4 holds lines 0 to 3.
Output line 3 is input line 4, so the last line is read too late. -/
theorem larger_buffer_differs :
    let base : Nat → Nat := fun a => a
    let junk : Nat → Nat → Mem Nat := fun _ _ _ => 0
    turns (fun t => lineTurn overlapping id id .constant 0 same (junk t)) 0 (sizes 3 5 5) 0 base (2 * 4) = 6 ∧
    turns (fun t => groupTurn overlapping id id .constant 0 same (junk t) (junk t) (fun _ => byElement 1 4)
      (fun _ => byElement 1 4)) 0 (sizes 4 5 5) 0 base (2 * 4) = 5 := by
  decide +kernel

end AsIf.Optimizations.LineBatch
