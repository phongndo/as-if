import AsIf.Machine.Lines.Uniform
import AsIf.Optimizations.LineSnapshot

/-!
On words encoding +0 and +1, the binary64 rolling recurrence counts the
ones exactly for sizes 1 through 7. The stored result still depends on
rounding the division and on the output conversion. With reflection and
a window that fits in the line, sensitivity needs just one test at a
positive fraction, the binary64 result of dividing one by the size.

The final-memory criterion uses the deterministic word operations from
`Math64`. It makes no claim about a different choice of NaN payload.
-/

namespace AsIf.Machine.Lines.UniformPulse

open AsIf.Math64 AsIf.Optimizations.LineBatch UniformLine

variable {size length before after : Nat} {A : Steps W64}

/-! ## The actual arithmetic on a binary line -/

def one : W64 := 0x3ff0000000000000#64

/-- The two binary64 words admitted by the counting proof. -/
def Binary (x : W64) : Prop := x = 0#64 ∨ x = one

private def asDouble (n : Nat) := i64d (BitVec.ofNat 64 n)

/-- The division in `Doubles.mean` when the window holds `n` ones. -/
def mean (size n : Nat) : W64 := ddiv (asDouble n) (asDouble size)

/-- Both rounded words are finite and in [0,1]. Neither rounding loses
a positive count. Only 35 numerator and denominator pairs are needed. -/
theorem mean_range (pos : 0 < size) (short : size ≤ 7) {n : Nat} (hn : n ≤ size) :
    (mean size n).toNat ≤ one.toNat ∧ (mean size n = 0#64 ↔ n = 0) ∧
    (d2f (mean size n)).toNat ≤ 0x3f800000 ∧ (d2f (mean size n) = 0#32 ↔ n = 0) := by
  have table : ∀ s : Fin 8, 0 < s.val → ∀ k : Fin (s.val + 1),
      (mean s k).toNat ≤ one.toNat ∧ (mean s k = 0#64 ↔ k.val = 0) ∧
      (d2f (mean s k)).toNat ≤ 0x3f800000 ∧
      (d2f (mean s k) = 0#32 ↔ k.val = 0) := by decide +kernel
  exact table ⟨size, by omega⟩ pos ⟨n, Nat.lt_succ_of_le hn⟩

/-- The machine postcondition permits another NaN at a NaN result.
At a binary window it forces equality of the double words. -/
theorem like_mean (pos : 0 < size) (short : size ≤ 7) {n : Nat} (hn : n ≤ size)
    {x : W64} (h : Like x (mean size n)) : x = mean size n := by
  rcases h with e | ⟨_, nan⟩
  · exact e
  have lo : 0x7ff0000000000000 < (mean size n).toNat % 2^63 := of_decide_eq_true nan
  have hi : (mean size n).toNat ≤ 0x3ff0000000000000 := (mean_range pos short hn).1
  omega

/-- For arbitrary rows, the model's `d2f` maps all NaN payloads to the
same result. A store preserving payloads would require a separate check. -/
theorem d2f_like (x y : W64) (h : Like x y) : d2f x = d2f y := by
  rcases h with rfl | ⟨hx, hy⟩
  · rfl
  have read (w : W64) (hw : isNaN64 w = true) :
      Fused.read Format.binary64 w.toNat = .nan := by
    have high : 0x7ff0000000000000 < w.toNat % 2^63 := of_decide_eq_true hw
    exact ite_eq_left (show Format.binary64.inf < w.toNat % Format.binary64.sign from high)
  unfold d2f
  rw [read x hx, read y hy]

private theorem mean_zero (pos : 0 < size) (short : size ≤ 7) : mean size 0 = 0#64 :=
  (mean_range pos short (Nat.zero_le _)).2.1.mpr rfl

private theorem mean_one (pos : 0 < size) (short : size ≤ 7) : mean size size = one := by
  have table : ∀ s : Fin 8, 0 < s.val → mean s s = one := by decide +kernel
  exact table ⟨size, by omega⟩ pos

private def occupied (x : W64) : Nat := if x = 0#64 then 0 else 1

/-- Count words other than +0 in a padded window starting at `j`. -/
def count (v : Int → W64) (j : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => count v j n + occupied (v (j + n))

theorem count_le (v : Int → W64) (j n : Nat) : count v j n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [count]; unfold occupied; split <;> omega

theorem count_zero (v : Int → W64) (j n : Nat) :
    count v j n = 0 ↔ ∀ t < n, v (j + t) = 0#64 := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, Nat.add_eq_zero_iff, ih, Nat.forall_lt_succ_right]
    simp [occupied]

private theorem count_full (j n : Nat) : count (fun _ => one) j n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count, ih, show occupied one = 1 by decide]

/-- Equate the two decompositions of the window extended by one slot.
Keeping the outgoing term on the right avoids truncated subtraction. -/
private theorem count_slide (v : Int → W64) (j n : Nat) :
    count v j n + occupied (v (n + j)) = count v (j + 1) n + occupied (v j) := by
  have first : count v j (n + 1) = count v (j + 1) n + occupied (v j) := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      rw [count, ih, count,
        show (j : Int) + ((n + 1 : Nat) : Int) = ((j + 1 : Nat) : Int) + n by omega]
      omega
  rw [count, Int.add_comm] at first
  exact first

/-- A slide adds zero or a signed unit. Include the cancellation from
one to positive zero, where comparing only magnitudes would miss a wrong zero sign. -/
private theorem additions (t : Fin 8) :
    dadd (asDouble t) 0#64 = asDouble t ∧
    (t.val < 7 → dadd (asDouble t) one = asDouble (t.val + 1)) ∧
    (0 < t.val → dadd (asDouble t) 0xbff0000000000000#64 = asDouble (t.val - 1)) := by
  revert t
  decide +kernel

private theorem step {m n : Nat} (hm : m ≤ 7) (hn : n ≤ 7) {b a : W64}
    (hb : Binary b) (ha : Binary a) (next : m + occupied b = n + occupied a) :
    dadd (asDouble m) (dsub b a) = asDouble n := by
  obtain ⟨keep, up, down⟩ := additions ⟨m, by omega⟩
  dsimp only at keep up down
  rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;>
    simp only [show occupied one = 1 by decide, show occupied 0#64 = 0 by decide] at next
  · rw [show dsub 0#64 0#64 = 0#64 by decide +kernel, keep, show m = n by omega]
  · rw [show dsub 0#64 one = 0xbff0000000000000#64 by decide +kernel,
      down (by omega), show m - 1 = n by omega]
  · rw [show dsub one 0#64 = one by decide +kernel, up (by omega), show m + 1 = n by omega]
  · rw [show dsub one one = 0#64 by decide +kernel, keep, show m = n by omega]

private theorem sum_count (v : Int → W64) {n : Nat} (short : n ≤ 7)
    (binary : ∀ t : Nat, t < n → Binary (v t)) :
    sum v n = asDouble (count v 0 n) := by
  induction n with
  | zero => exact (by decide +kernel : 0#64 = asDouble 0)
  | succ n ih =>
    rw [sum_succ, ih (by omega) (fun t h => binary t (by omega))]
    have b := binary n (by omega)
    have sub : dsub (v n) 0#64 = v n := by
      rcases b with h | h <;> rw [h] <;> decide +kernel
    rw [← sub]
    refine step (by have := count_le v 0 n; omega) (Nat.le_trans (count_le v 0 (n + 1)) short)
      b (.inl rfl) ?_
    simp [count, occupied]

private theorem run_count (v o : Int → W64) (s : W64) (short : s.toNat ≤ 7) (j : Nat)
    (binary : ∀ t : Nat, t < s.toNat + j → Binary (v t)) :
    (run v o s j).1 = asDouble (count v j s.toNat) := by
  induction j with
  | zero => exact sum_count v short binary
  | succ j ih =>
    rw [run_succ]
    dsimp only
    rw [ih (fun t h => binary t (by omega))]
    refine step (Nat.le_trans (count_le ..) short) (Nat.le_trans (count_le ..) short) ?_
      (binary j (by omega)) (count_slide v j s.toNat)
    simpa only [Int.natCast_add] using binary (s.toNat + j) (by omega)

private theorem run_at (v o : Int → W64) (s : W64) {i j : Nat} (h : i ≤ j) :
    (run v o s j).2 i = ddiv (run v o s i).1 (i64d s) := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp only [run_zero, Int.natCast_zero, set_same]
  | succ j ih =>
    by_cases eq : i = j + 1
    · subst i
      rw [run_succ]
      exact set_same ..
    · rw [run_succ]
      dsimp only
      rw [set_other (by omega), ih (by omega)]

/-- The line computes the mean of each window's count. This follows the
order of subtraction, accumulation and writes, for arbitrary scratch. -/
theorem uniform_count (D : Doubles A) (v o : Int → W64)
    (short : size ≤ 7) {i : Nat} (hi : i < length)
    (binary : ∀ t : Nat, t < size + i → Binary (v t)) :
    uniformLine A size length v o i = mean size (count v i size) := by
  let s := BitVec.ofNat 64 size
  have hs : s.toNat = size := Nat.mod_eq_of_lt (by omega : size < 2^64)
  have line := uniform_run D v o s length
  have total := run_count v o s (by omega) i (by rw [hs]; exact binary)
  rw [hs] at line total
  rw [line, run_at v o s (by omega : i ≤ length - 1), total]
  rfl

/-! ## Follow the reflected indices into the rolling sum -/

variable {β : Type} {load : β → W64} {store : W64 → β} {base mark : β}

/-- The original index of one slot, including arbitrarily many reflections. -/
def sourceIndex (hl : 0 < length) (j : Int) : Fin length :=
  ⟨(element .reflect length j).toNat, by
    have := element_lt .reflect (length := length) (by omega) j
    omega⟩

private theorem sourceIndex_mid (hl : 0 < length) (k : Fin length) : sourceIndex hl k.val = k := by
  apply Fin.ext
  unfold sourceIndex
  dsimp only
  rw [show element .reflect length k.val = k.val from
    repeated_mid 1 (by omega) _ (by omega) (by omega), Int.toNat_natCast]

/-- A read at zero-based offset `t` in the extended buffer. -/
def row (hl : 0 < length) (before : Nat) (load : β → W64) (x : Fin length → β)
    (t : Int) : W64 := load (x (sourceIndex hl (t - before)))

private theorem pulse_digits (z : load base = 0#64) (u : load mark = one)
    (k i : Fin length) : Binary (load (if i = k then mark else base)) := by
  split
  · exact .inr u
  · exact .inl z

variable (D : Doubles A) (width : Nat) (hs : size = before + after + 1)
  (hl : 0 < length) (short : size ≤ 7) (out out' : Int → W64) (value : W64)

section
include D short

/-- For each output, count the ones after reflection, divide in binary64
and apply the store. A slot repeated by reflection counts each time. -/
theorem onWords_count (load : β → W64) (store : W64 → β) (x : Fin length → β)
    (binary : ∀ k, Binary (load (x k))) (i : Fin length) :
    (uniform A width hs hl out out').onWords load store .reflect value x i =
      store (mean size (count (row hl before load x) i size)) := by
  unfold Pair.onWords
  dsimp only [uniform]
  apply congrArg store
  refine Eq.trans (uniformLine_congr A hl out out
    (iline' := row hl before load x) ?_ (by omega) (by omega))
    (uniform_count D _ _ short i.isLt (fun _ _ => binary _))
  intro t lo hi
  have nonneg : 0 ≤ element .reflect length (t - before) :=
    repeated_nonneg (by omega) _ _ (by decide)
  have bound := element_lt .reflect (length := length) (by omega) (t - before)
  rw [extendLine_eq _ hl, extended_read _ (by omega) (by omega) nonneg]
  · rw [dite_eq_left (by omega)]
    rfl
  · exact repeated_mid 1 (by omega)

/-- Any stored background is determined solely by the conversion of positive zero. -/
theorem unmarked (store : W64 → β) (z : load base = 0#64) :
    (uniform A width hs hl out out').onWords load store .reflect value (fun _ => base) =
      fun _ => store 0#64 := by
  funext i
  rw [onWords_count D width hs hl short out out' value _ _ _ (fun _ => .inl z),
    (count_zero ..).mpr (fun _ _ => z),
    mean_zero (by omega) short]

/-- A line loaded entirely as +0 or entirely as +1 survives the arithmetic.
Both conversions are still visible to the caller. -/
theorem constant (load : β → W64) (store : W64 → β) (x : β) (binary : Binary (load x)) :
    (uniform A width hs hl out out').onWords load store .reflect value (fun _ => x) =
      fun _ => store (load x) := by
  rcases binary with z | u
  · rw [unmarked D width hs hl short out out' value store z, z]
  · funext i
    rw [onWords_count D width hs hl short out out' value _ _ _ (fun _ => .inr u)]
    have full : row hl before load (fun _ => x) = fun _ => one := funext fun _ => u
    rw [full, count_full, mean_one (by omega) short, u]

/-- Either constant line is fixed, including both conversions. -/
theorem constant32 (x : W) (hx : x = 0#32 ∨ x = 0x3f800000#32) :
    (uniform A width hs hl out out').onWords f2d d2f .reflect value (fun _ => x) =
      fun _ => x := by
  have binary : Binary (f2d x) := by
    rcases hx with rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr (by decide +kernel)
  have cast : d2f (f2d x) = x := by rcases hx with rfl | rfl <;> decide +kernel
  rw [constant D width hs hl short out out' value f2d d2f x binary, cast]

theorem constant64 (x : W64) (hx : Binary x) :
    (uniform A width hs hl out out').onWords id id .reflect value (fun _ => x) =
      fun _ => x :=
  constant D width hs hl short out out' value id id x hx

/-- It suffices for the store to preserve zero and distinguish the positive
means from it. Window `k` reads slot `k` at offset `before`. -/
theorem sensitive (z : load base = 0#64) (u : load mark = one)
    (keep : store 0#64 = base) (positive : ∀ n, 0 < n → n ≤ size → store (mean size n) ≠ base) :
    Sensitive ((uniform A width hs hl out out').onWords load store .reflect value) base mark := by
  refine ⟨by rw [unmarked D width hs hl short out out' value store z, keep], ?_⟩
  intro k all
  have at_k := congrFun all k
  rw [onWords_count D width hs hl short out out' value _ _ _ (pulse_digits z u k)] at at_k
  refine positive _ (Nat.pos_of_ne_zero ?_) (count_le ..) at_k
  intro no
  have center := (count_zero ..).mp no before (by omega)
  rw [row, Int.add_sub_cancel, sourceIndex_mid, ite_eq_left rfl, u] at center
  exact (by decide : one ≠ 0#64) center

/-- Widen binary32 zero and one to binary64 and round each mean back to
binary32. The grouping width, padding split and scratch are arbitrary. -/
theorem sensitive32 :
    Sensitive ((uniform A width hs hl out out').onWords f2d d2f .reflect value)
      0#32 0x3f800000#32 := by
  refine sensitive D width hs hl short out out' value (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro n pos le eq
  have ⟨_, _, _, zero⟩ := mean_range (by omega : 0 < size) short le
  exact Nat.ne_of_gt pos (zero.mp eq)

/-- Identity loads and stores preserve the same distinction in binary64. -/
theorem sensitive64 :
    Sensitive ((uniform A width hs hl out out').onWords id id .reflect value)
      0#64 one := by
  refine sensitive D width hs hl short out out' value rfl rfl rfl ?_
  intro n pos le eq
  have ⟨_, zero, _⟩ := mean_range (by omega : 0 < size) short le
  exact Nat.ne_of_gt pos (zero.mp eq)

/-! ## Compare two complete buffer schedules -/

/-- Equality on every binary32 memory, including inputs other than the
marker tests. For independent input slots, the scalar and grouped loops
agree exactly when each slot retains its source across the two schedules.
The arithmetic and conversions are the fixed word functions above. -/
theorem scalar_grouped_iff32 {ι : Type} [DecidableEq ι]
    (d : Layout ι length) (src : d.Independent) (pad : W)
    (single grouped tail : Nat → Nat → Int → W64)
    {into from_ : Nat → List (Nat × Nat)}
    (inside : ∀ j, Once length width (into j)) (outside : ∀ j, Once length width (from_ j))
    {ns ms : List Nat} (total : ns.sum = ms.sum) :
    let K := uniform A width hs hl out out'
    let arrays := d.arrays pad
    turns (fun t => lineTurn arrays f2d d2f .reflect value K (single t)) 0 ns 0 =
      turns (fun t => groupTurn arrays f2d d2f .reflect value K
        (grouped t) (tail t) into from_) 0 ms 0 ↔
      ∀ j < ns.sum, ∀ k, d.visible ns j k ↔ d.visible ms j k := by
  intro K arrays
  exact (d.scalar_snapshot pad f2d d2f .reflect value K hl single).same_iff
    (d.grouped_snapshot pad f2d d2f .reflect value K hl grouped tail inside outside)
    src (sensitive32 D width hs hl short out out' value) total

end

/-! ## Which stored fraction is necessary? -/

private theorem count_once (v : Int → W64) (i k n : Nat)
    (single : ∀ t < n, v (i + t) = if i + t = k then one else 0#64) :
    count v i n = if i ≤ k ∧ k < i + n then 1 else 0 := by
  induction n with
  | zero => rw [count, ite_eq_right (by omega)]
  | succ n ih =>
    rw [count, ih (fun t ht => single t (by omega)), single n (by omega)]
    by_cases hit : i + n = k
    · rw [ite_eq_right (by omega : ¬ (i ≤ k ∧ k < i + n)), ite_eq_left hit,
        ite_eq_left (by omega)]
      decide
    · rw [ite_eq_right hit, show occupied 0#64 = 0 by decide, Nat.add_zero]
      exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)

/-- With room on both sides a marker cannot also occur in either pad. -/
private theorem no_repeat (hl : 0 < length) (k : Fin length)
    (left : before ≤ k.val) (right : k.val + after < length)
    {j : Int} (lo : -(before : Int) ≤ j) (hi : j < length + after) :
    sourceIndex hl j = k ↔ j = k.val := by
  rw [Fin.ext_iff]
  change (repeated (2 * length) length 1 j).toNat = k.val ↔ _
  by_cases neg : j < 0
  · have e := repeated_eq (P := 2 * length) (x := j + 2 * length) length 1 (-1)
      (by omega) (by omega)
    rw [show j + 2 * length + 2 * (length : Int) * -1 = j by omega,
      ite_eq_left (by omega)] at e
    rw [e]
    omega
  · have e := repeated_eq (P := 2 * length) (x := j) length 1 0 (by omega) (by omega)
    rw [Int.mul_zero, Int.add_zero] at e
    rw [e]
    split <;> omega

section
include D short

private theorem isolated (z : load base = 0#64) (u : load mark = one)
    (store : W64 → β) (k i : Fin length)
    (only : ∀ t < size, sourceIndex hl (i.val + t - before) = k ↔ i.val + t = before + k.val) :
    (uniform A width hs hl out out').onWords load store .reflect value
      (fun j => if j = k then mark else base) i =
      store (mean size (if i.val ≤ before + k.val ∧ before + k.val < i.val + size
        then 1 else 0)) := by
  rw [onWords_count D width hs hl short out out' value _ _ _ (pulse_digits z u k),
    count_once _ _ (before + k.val)]
  intro t ht
  simp only [row, only t ht]
  split <;> assumption

/-- For a filter that fits, preserving zero and distinguishing the stored
`1 / size` from it are both necessary and sufficient. For necessity choose
an interior marker. For sufficiency choose for each marker a full window
within the unpadded line. -/
theorem sensitive_iff (fit : size ≤ length) (z : load base = 0#64) (u : load mark = one) :
    Sensitive ((uniform A width hs hl out out').onWords load store .reflect value) base mark ↔
      store 0#64 = base ∧ store (mean size 1) ≠ base := by
  constructor
  · intro sense
    have zero := sense.zero
    rw [unmarked D width hs hl short out out' value store z] at zero
    let k : Fin length := ⟨before, by omega⟩
    have ek : k.val = before := rfl
    have keep := congrFun zero k
    refine ⟨keep, fun lost => sense.spot k ?_⟩
    funext i
    rw [isolated D width hs hl short out out' value z u store k i]
    · split
      · exact lost
      · rw [mean_zero (by omega) short]
        exact keep
    · intro t ht
      rw [no_repeat hl k (before := before) (after := after) (by omega) (by omega)
        (by omega) (by omega)]
      omega
  · rintro ⟨keep, seen⟩
    refine ⟨by rw [unmarked D width hs hl short out out' value store z, keep], ?_⟩
    intro k all
    have window : ∃ i : Fin length, before ≤ i.val ∧ i.val + after < length ∧
        i.val ≤ before + k.val ∧ before + k.val < i.val + size := by
      refine ⟨⟨before + min k.val (length - size), by omega⟩, ?_⟩
      dsimp only
      omega
    obtain ⟨i, lo, hi, hit⟩ := window
    have out_i := congrFun all i
    rw [isolated D width hs hl short out out' value z u store k i, ite_eq_left hit] at out_i
    · exact seen out_i
    · intro t ht
      rw [Fin.ext_iff]
      change (repeated (2 * length) length 1 (i.val + t - before)).toNat = k.val ↔ _
      rw [repeated_mid 1 (by omega) _ (by omega) (by omega)]
      omega

end

/-! ## Counterexamples -/

/-- The word `1#32` encodes the least positive subnormal. With this
marker at the center, all three stores round its third to positive zero. -/
theorem least_subnormal_lost :
    let K : Pair W64 16 3 1 1 := uniform Lines.steps 16 (size := 3) rfl (by decide)
      (fun _ => 0#64) (fun _ => 0#64)
    ¬ Sensitive (K.onWords f2d d2f .reflect 0#64) 0#32 1#32 := by
  intro K sense
  apply sense.spot ⟨1, by decide⟩
  funext i
  revert i
  decide +kernel

/-- Why the fit hypothesis matters. Signed integer conversion truncates
one third to zero, so a three-slot line can lose a marker. A one-slot
line reflects the same marker into all three slots and keeps it. -/
theorem integer_border :
    let F (n : Nat) (h : 0 < n) :=
      (uniform Lines.steps 16 (before := 1) (after := 1) (size := 3) rfl h
        (fun _ => 0#64) (fun _ => 0#64)).onWords i32d d2i32 .reflect 0#64
    d2i32 (mean 3 1) = 0#32 ∧
      ¬ Sensitive (F 3 (by decide)) 0#32 1#32 ∧ Sensitive (F 1 (by decide)) 0#32 1#32 := by
  intro F
  have drop : d2i32 (mean 3 1) = 0#32 := by decide +kernel
  refine ⟨drop, fun h => ?_, ?_⟩
  · have iff : Sensitive (F 3 (by decide)) 0#32 1#32 ↔
        d2i32 0#64 = 0#32 ∧ d2i32 (mean 3 1) ≠ 0#32 :=
      sensitive_iff steps_doubles _ _ _ (by decide) _ _ _ (by decide)
        (by decide +kernel) (by decide +kernel)
    exact (iff.mp h).2 drop
  · constructor
    · funext i
      revert i
      decide +kernel
    · intro k missed
      exact (by decide +kernel :
        ∀ k : Fin 1, F 1 (by decide) (fun j => if j = k then 1#32 else 0#32) k ≠ 0#32)
        k (congrFun missed k)

end AsIf.Machine.Lines.UniformPulse
