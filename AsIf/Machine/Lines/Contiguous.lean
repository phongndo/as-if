import AsIf.Machine.Lines.ContiguousHelper

/-!
Flat-array comparison for the contiguous uniform filter. `call_at` gives the final
pixel directly from the original image. `calls_eq` compares two
mathematical programs using the same conversion functions and the same arithmetic
at each assignment. `Ready.scatter_eq` concerns one visit using the machine helper
contract. Its additional store condition matters for NaN payloads.

We assume valid arrays with the same shape, C-order strides along the filter axis,
no hidden aliases via a second mapping, and separate scratch storage. The word
state is indexed by byte address. Only the
starts of binary32 words are used. The scalar reference follows these same line
numbers. This does not establish how NumPy constructs the arrays, which addresses
the stock iterator visits, how the wrapper, tail or conversions compile, or that
the modeled heap and the arrays correspond to any particular process.
-/

namespace AsIf.Machine.Lines.Contiguous.Shape

open AsIf.Math64 (W64)
open AsIf.Optimizations
open LineBatch

variable {β : Type} {d : Shape} {size src dst n next : Nat}

private def putPixel (s : Nat → β) (p : Nat) (v : β) : Nat → β :=
  fun q => if q = p then v else s q

private theorem putPixel_comm (s : Nat → β) {a b : Nat} (ne : a ≠ b) (x y : β) :
    putPixel (putPixel s a x) b y = putPixel (putPixel s b y) a x := by
  funext c
  unfold putPixel
  by_cases h : c = b
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Store a block in the actual adjacent or tiled order, using the matching image address.
The output line buffer has no padding. -/
private def scatterBlock (d : Shape) (dst : Nat) (store : W64 → β)
    (next n t : Nat) (out : Buffer W64) (s : Nat → β) : Nat → β :=
  let first := next + row n t
  (d.order first (lanes n t)).foldl (fun s c =>
    putPixel s (dst + 4 * d.copyIndex first (lanes n t) c.1 c.2)
      (store (out (slot d.length n t c.1 c.2)))) s

def scatter (d : Shape) (dst : Nat) (store : W64 → β)
    (next n : Nat) (out : Buffer W64) (s : Nat → β) : Nat → β :=
  loop (fun t => d.scatterBlock dst store next n t out) (steps n) s

/-- Read the image and widen the value at the point of use. -/
def source (src : Nat) (load : β → W64) (s : Nat → β) : Nat → W64 :=
  fun p => load (s (src + 4 * p))

variable [Inhabited β]

/-- The scalar model asks for total functions. Outside the image a read is arbitrary and
a write does nothing. All comparisons with the actual copies below use in-range indices. -/
def arrays (d : Shape) (src dst : Nat) : Arrays (Nat → β) β β where
  get s j i := if j < d.lines ∧ i < d.length then s (src + 4 * d.index j i) else default
  put s j i v := if j < d.lines ∧ i < d.length then putPixel s (dst + 4 * d.index j i) v else s

theorem apart (ok : d.allowed src dst) :
    LineBatch.Apart (d.arrays src dst : Arrays (Nat → β) β β) where
  behind s j i x a b lt := by
    simp only [arrays]
    by_cases h : j < d.lines ∧ i < d.length
    · rw [ite_eq_left h]
      split
      · rename_i h'
        have ne := d.disjoint ok h.1 h.2 h'.1 h'.2
          (fun eq => Nat.ne_of_lt lt (Prod.mk.inj eq).1) (p := 0) (q := 0) (by decide) (by decide)
        exact ite_eq_right (by omega)
      · rfl
    · rw [ite_eq_right h]
  cells s j i x a b y ne := by
    simp only [arrays]
    by_cases first : j < d.lines ∧ i < d.length
    · by_cases second : a < d.lines ∧ b < d.length
      · rw [ite_eq_left first, ite_eq_left second, ite_eq_left first, ite_eq_left second]
        exact putPixel_comm s
          (fun eq => ne (d.index_inj first.2 second.2 (by omega))) x y
      · simp only [ite_eq_right second]
    · simp only [ite_eq_right first]

private theorem fold_same {σ α : Type} {f g : σ → α → σ} {l : List α}
    (h : ∀ c ∈ l, ∀ s, f s c = g s c) (s : σ) : l.foldl f s = l.foldl g s := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih =>
    rw [List.foldl_cons, List.foldl_cons, h c List.mem_cons_self]
    exact ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) _

private theorem scatterBlock_eq (fit : next + n ≤ d.lines) {t : Nat} (ht : t < steps n)
    (src : Nat) (store : W64 → β) (out : Buffer W64) (s : Nat → β) :
    d.scatterBlock dst store next n t out s =
      putGroup (W := lanes n t) (d.arrays src dst) store (d.order (next + row n t) (lanes n t))
        s (next + row n t) (block d.length n t out) := by
  refine fold_same (fun c hc s => ?_) s
  obtain ⟨i, k⟩ := c
  obtain ⟨hi, hk⟩ := ((d.order_once _ (lanes_width n t)).mem (i, k)).mp hc
  dsimp only at hi hk ⊢
  have := row_fit ht
  have addr := block_slot d.length n t i k out
  rw [lane] at addr
  rw [arrays, d.copyIndex_eq hk, addr]
  exact (ite_eq_left (by omega)).symm

/-- The reference uses the scalar `NI_ExtendLine` and rolling recurrence on one line. -/
def kernel (h : d.Eligible size) (A : Steps W64) :
    Pair W64 16 d.length (size / 2) (size / 2) :=
  uniform A 16 h.pads.1 d.length_pos (fun _ => A.zero) (fun _ => A.zero)

private theorem lineOut_at (h : d.Eligible size) (A : Steps W64) (src dst : Nat)
    (load : β → W64) (s : Nat → β) (m : Buffer W64) {j i : Nat}
    (hj : j < d.lines) (hi : i < d.length) :
    lineOut (d.arrays src dst) load .reflect A.zero (kernel h A) m s j i =
      d.result A size j (source src load s) i := by
  unfold lineOut kernel uniform result
  dsimp only
  refine uniformLine_congr A d.length_pos _ _ (fun e lo up => ?_) (by omega) (by omega)
  have := h.pads
  rw [reflect_read d.length_pos _ _ (by omega) (by omega)]
  let r := reflectIndex d.length (e - (size / 2 : Nat))
  have hr : r < d.length := reflectIndex_lt d.length_pos _
  have get := loop_set (fun a : Int => load ((d.arrays src dst).get s j a.toNat)) d.length m r
  simp only [Int.toNat_natCast, ite_eq_left (show 0 ≤ (r : Int) ∧ (r : Int) < d.length by omega)] at get
  rw [get, arrays]
  exact congrArg load (ite_eq_left (And.intro hj hr))

/-- Successive blocks scatter into one flat image. Order within each block is
immaterial because the addresses are distinct, including on a slice crossing. -/
theorem scatter_eq (h : d.Eligible size) (ok : d.allowed src dst) (fit : next + n ≤ d.lines)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (out : Buffer W64) (junk : Nat → Buffer W64)
    (agree : ∀ t < steps n, ∀ k < lanes n t, ∀ i < d.length,
      store (out (slot d.length n t i k)) =
        store (d.result A size (next + row n t + k) (source src load s) i)) :
    d.scatter dst store next n out s =
      lineTurn (d.arrays src dst) load store .reflect A.zero (kernel h A) junk s next n := by
  let a : Arrays (Nat → β) β β := d.arrays src dst
  let single (j : Nat) (s' : Nat → β) :=
    putLine (length := d.length) a store s' (next + j)
      (lineOut a load .reflect A.zero (kernel h A) (junk j) s (next + j))
  have same (t : Nat) (ht : t ≤ steps n) :
      loop (fun u => d.scatterBlock dst store next n u out) t s = loop single (row n t) s := by
    induction t with
    | zero => rw [row_zero]; rfl
    | succ t ih =>
      have lt : t < steps n := ht
      have := row_fit lt
      rw [loop, ih (by omega), row_next, loop_add, scatterBlock_eq fit lt src,
        putGroup_eq _ _ (apart ok).cells (d.order_once _ (lanes_width n t))]
      refine loop_congr (fun k hk s' => ?_) _
      unfold single putLine
      refine loop_congr (fun i hi s'' => ?_) _
      rw [← Nat.add_assoc, block_slot, agree t lt k hk i hi,
        lineOut_at h A src dst load s _ (by omega) hi]
  have all := same (steps n) (Nat.le_refl _)
  rw [row_end] at all
  exact all

/-- A grouped call to the helper followed by the mathematical tail and scatter.
Either the store identifies all NaNs or the reference results of this visit exclude them. -/
theorem Ready.scatter_eq {h K : Heap} {ib ob count length filter : W64} {vs : List W64}
    (r : d.Ready h ib ob count length filter)
    (p : UniformGroups.post [ib, ob, count, length, filter] h vs K)
    (ok : d.allowed src dst) (fit : next + count.toNat ≤ d.lines)
    {A : Steps W64} (double : Doubles A) (load : β → W64) (store : W64 → β)
    (s : Nat → β) (m : Buffer W64) (junk : Nat → Buffer W64)
    (copied : ∀ a : Nat, a < count.toNat * d.pitch filter.toNat →
      view h (UniformGroups.data h ib).toNat a =
        d.pack (filter.toNat / 2) next count.toNat (source src load s) m a)
    (same : (∀ x y, Like x y → store x = store y) ∨
      ∀ j < count.toNat, ∀ i < d.length,
        isNaN64 (d.result A filter.toNat (next + j) (source src load s) i) = false) :
    d.scatter dst store next count.toNat
      (d.finish A filter.toNat count.toNat (view K (UniformGroups.data K ib).toNat)
        (view K (UniformGroups.data K ob).toNat)) s =
      lineTurn (d.arrays src dst) load store .reflect A.zero (kernel r.eligible A)
        junk s next count.toNat := by
  refine Shape.scatter_eq r.eligible ok fit A load store s _ junk fun t ht k hk i hi => ?_
  have hit := r.post_at p double next _ m copied ht hk hi
  rcases same with stores | numbers
  · exact stores _ _ hit
  · rcases hit with eq | nan
    · exact congrArg store eq
    · have := row_fit ht
      have num := numbers (row count.toNat t + k) (by omega) i hi
      rw [← Nat.add_assoc, nan.2] at num
      contradiction

/-! ## Both mathematical programs on the whole image -/

/-- All reads in a visit use the image at entry, as the pack finishes before any scatter. -/
def visit (d : Shape) (A : Steps W64) (size src dst : Nat)
    (load : β → W64) (store : W64 → β) (m out : Buffer W64) (s : Nat → β) (next n : Nat) : Nat → β :=
  let v := d.pack (size / 2) next n (source src load s) m
  d.scatter dst store next n (d.run A size n v out) s

def call (d : Shape) (A : Steps W64) (size src dst : Nat)
    (load : β → W64) (store : W64 → β) (input output : Nat → Buffer W64) (s : Nat → β) : Nat → β :=
  turns (fun t => d.visit A size src dst load store (input t) (output t)) 0
    (sizes (d.capacity size) d.lines d.lines) 0 s

private theorem turns_congr {σ : Type} {f g : Nat → σ → Nat → Nat → σ} {total : Nat}
    (same : ∀ t s next n, next + n ≤ total → f t s next n = g t s next n)
    (counts : List Nat) (t next : Nat) (s : σ) (fit : next + counts.sum ≤ total) :
    turns f t counts next s = turns g t counts next s := by
  induction counts generalizing t next s with
  | nil => rfl
  | cons n counts ih =>
    rw [List.sum_cons] at fit
    rw [turns, turns, same t s next n (by omega)]
    exact ih _ _ _ (by omega)

private theorem scalar_turns (h : d.Eligible size) (ok : d.allowed src dst)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (junk : Nat → Nat → Buffer W64) {room : Nat} (pos : 0 < room) :
    turns (fun t => lineTurn (d.arrays src dst) load store .reflect A.zero (kernel h A) (junk t))
      0 (sizes room d.lines d.lines) 0 s =
    oneByOne (d.arrays src dst) load store .reflect A.zero (kernel h A) s d.lines (fun _ => A.zero) := by
  have eq := turns_eq (d.arrays src dst) load store .reflect A.zero (kernel h A)
    (apart ok) d.length_pos junk (fun _ => A.zero) (sizes room d.lines d.lines) 0 0 s
  rw [sizes_sum pos _ _ (Nat.le_refl _), Nat.zero_add] at eq
  exact eq

private theorem call_one (h : d.Eligible size) (ok : d.allowed src dst)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (input output : Nat → Buffer W64) :
    d.call A size src dst load store input output s =
    oneByOne (d.arrays src dst) load store .reflect A.zero (kernel h A) s d.lines (fun _ => A.zero) := by
  let junk := fun (_ _ : Nat) (_ : Int) => A.zero
  refine Eq.trans (turns_congr (total := d.lines) ?_ _ _ _ _ (by rw [h.split.1]; omega))
    (scalar_turns h ok A load store s junk h.capacity_pos)
  intro t a j n fit
  refine scatter_eq h ok fit A load store a _ (junk t) (fun u hu k hk i hi => ?_)
  exact congrArg store ((loaded_pack h j n _ (input t)).run_at h A (output t) hu hk hi)

/-- Equality of the final flat word state, for separate arrays or exact in-place use.
The grouped model clips the rounded capacity. The scalar model clips the unrounded slot
count. Neither depends on the old contents of any scratch line. -/
theorem calls_eq (h : d.Eligible size) (ok : d.allowed src dst)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (input output : Nat → Buffer W64) (junk : Nat → Nat → Buffer W64) :
    d.call A size src dst load store input output s =
    turns (fun t => lineTurn (d.arrays src dst) load store .reflect A.zero (kernel h A) (junk t))
      0 (sizes (min (d.slots size) d.lines) d.lines d.lines) 0 s := by
  have pos : 0 < min (d.slots size) d.lines := by have := h.slots_pos; have := d.lines_pos; omega
  exact (call_one h ok A load store s input output).trans (scalar_turns h ok A load store s junk pos).symm

private theorem line_miss (src : Nat) (store : W64 → β) (s : Nat → β) (out : Buffer W64)
    {j a : Nat} (hj : j < d.lines) (away : ∀ i < d.length, a ≠ dst + 4 * d.index j i) :
    putLine (length := d.length) (d.arrays src dst) store s j out a = s a := by
  refine loop_miss (fun b : Nat → β => b a) (fun i hi b => ?_) s
  simp only [arrays, ite_eq_left (And.intro hj hi), putPixel, ite_eq_right (away i hi)]

private theorem line_hit (src dst : Nat) (store : W64 → β) (s : Nat → β) (out : Buffer W64)
    {j i : Nat} (hj : j < d.lines) (hi : i < d.length) :
    putLine (length := d.length) (d.arrays src dst) store s j out (dst + 4 * d.index j i) =
      store (out i) := by
  refine loop_hit (fun b : Nat → β => b (dst + 4 * d.index j i)) (g := fun _ => store (out i))
    hi (fun b => ?_) (fun u hu ne b => ?_) s
  · simp only [arrays, ite_eq_left (And.intro hj hi), putPixel, ite_true]
  · have distinct : d.index j i ≠ d.index j u := fun e => ne (Prod.mk.inj (d.index_inj hi hu e)).2.symm
    simp only [arrays, ite_eq_left (And.intro hj hu), putPixel]
    exact ite_eq_right (by omega)

/-- Every final pixel is the scalar recurrence on its own reflected line of the
*original* image. This includes in-place visits and visits crossing slice boundaries. -/
theorem call_at (h : d.Eligible size) (ok : d.allowed src dst)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (input output : Nat → Buffer W64) {p : Nat} (hp : p < d.pixels) :
    d.call A size src dst load store input output s (dst + 4 * p) =
      store (d.result A size (d.locate p).1 (source src load s) (d.locate p).2) := by
  let a : Arrays (Nat → β) β β := d.arrays src dst
  let j := (d.locate p).1
  let i := (d.locate p).2
  have hj : j < d.lines := (d.locate_lt hp).1
  have hi : i < d.length := (d.locate_lt hp).2
  have ep : d.index j i = p := d.index_locate p
  let value := lineOut a load .reflect A.zero (kernel h A) (fun _ => A.zero)
  let f := fun u b => putLine (length := d.length) a store b u (value b u)
  -- Earlier stores preserve the input. Later stores cannot touch this output.
  have earlier (z : Nat) : a.get (loop f j s) j z = a.get s j z :=
    loop_miss (fun b => a.get b j z)
      (fun _ lt b => loop_miss (fun c => a.get c j z)
        (fun _ _ _ => (apart ok).behind _ _ _ _ _ _ lt) b) s
  have later (b : Nat → β) :
      loop (fun t => f (j + 1 + t)) (d.lines - (j + 1)) b (dst + 4 * p) = b (dst + 4 * p) := by
    refine loop_miss (fun c : Nat → β => c (dst + 4 * p)) (fun t ht _ => ?_) b
    refine line_miss src store _ _ (by omega) (fun z hz eq => ?_)
    have same := d.index_inj hi hz (show d.index j i = d.index (j + 1 + t) z by omega)
    have := (Prod.mk.inj same).1
    omega
  rw [call_one h ok]
  change loop f d.lines s _ = store (d.result A size j (source src load s) i)
  rw [show d.lines = j + 1 + (d.lines - (j + 1)) by omega, loop_add, later, loop]
  have hit := line_hit src dst store (loop f j s) (value (loop f j s) j) hj hi
  rw [ep] at hit
  refine hit.trans (congrArg store ?_)
  exact (lineOut_junk a load .reflect A.zero (kernel h A) _ (fun _ => A.zero) earlier
    d.length_pos _ (by omega) (by omega)).trans (lineOut_at h A src dst load s _ hj hi)

/-- All other addresses in the word state retain their entry values. -/
theorem call_other (h : d.Eligible size) (ok : d.allowed src dst)
    (A : Steps W64) (load : β → W64) (store : W64 → β) (s : Nat → β)
    (input output : Nat → Buffer W64) {a : Nat}
    (away : ∀ p < d.pixels, a ≠ dst + 4 * p) :
    d.call A size src dst load store input output s a = s a := by
  rw [call_one h ok]
  exact loop_miss (fun b : Nat → β => b a)
    (fun _ hj _ => line_miss _ _ _ _ hj fun _ hi => away _ (d.index_lt hj hi)) s

end AsIf.Machine.Lines.Contiguous.Shape
