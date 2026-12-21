import AsIf.Optimizations.AnchorSquare
import AsIf.Optimizations.AnchorScan

/-!
Parallel displacement calculation for a serial sum of squares. The two
masks come from the low bits of the two independent probes in each lane.
A tie requires a one-unit correction exactly when it receives an odd
input. Count these corrections without a sequential loop over the ties.
-/

namespace AsIf.Optimizations.AnchorPacked

open Anchor (Offsets)
open AnchorScan (act before testBit_act_mod)
open AnchorSquare (Shape)

def low (a : Nat) : Bool := a.testBit 0

/-- A reset is a pair of even *result words*, equivalently an even
first and odd second displacement. -/
def reset (p : Offsets) : Bool := !low p.even && low p.odd

/-- The first element supplies bit zero. -/
def mask (f : Offsets → Bool) : List Offsets → Nat
  | [] => 0
  | p :: ps => (f p).toNat + 2 * mask f ps

def toggles (ps : List Offsets) : Nat := mask (fun p => low p.even) ps
def resets (ps : List Offsets) : Nat := mask reset ps

def active (ps : List Offsets) (j : Nat) : Nat :=
  act ps.length (toggles ps) (resets ps) (low j) % 2 ^ ps.length

/-- Count the low `n` bits of `x`. -/
def population (n x : Nat) : Nat :=
  ((List.range n).map fun i => (x.testBit i).toNat).sum

def packed (ps : List Offsets) (j : Nat) : Nat :=
  j + (ps.map Offsets.even).sum + population ps.length (active ps j)

def compose (ps : List Offsets) : Offsets :=
  ps.foldr Offsets.append ⟨0, 0⟩

variable {ps : List Offsets} {p : Offsets} {i : Nat}

theorem testBit_mask (f : Offsets → Bool) (hi : i < ps.length) :
    (mask f ps).testBit i = f ps[i] := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      cases hp : f p <;> simp [mask, hp, Nat.add_mod]
    | succ i =>
      rw [mask, Nat.testBit_succ]
      have h : ((f p).toNat + 2 * mask f ps) / 2 = mask f ps := by
        cases f p <;> simp <;> omega
      rw [h, ih (by simpa using hi)]
      rfl

theorem disjoint (hi : i < ps.length) :
    ((toggles ps).testBit i && (resets ps).testBit i) = false := by
  simp only [toggles, resets, testBit_mask _ hi, reset]
  cases low ps[i].even <;> simp

theorem testBit_active (j : Nat) (hi : i < ps.length) :
    (active ps j).testBit i =
      (reset ps[i] && before (toggles ps) (resets ps) (low j) i) := by
  rw [active, testBit_act_mod (fun _ h => disjoint h) hi]
  rw [resets, testBit_mask _ hi]

private theorem lane (hp : Shape p) (j : Nat) :
    p.advance j = j + p.even + (reset p && low j).toNat ∧
    low (p.advance j) = (if reset p then false else low p.even ^^ low j) := by
  by_cases same : p.even = p.odd
  · simp only [reset, low, Nat.testBit_zero, Offsets.advance, Offsets.select, ← same,
      ite_self]
    rcases Nat.mod_two_eq_zero_or_one p.even with he | he <;>
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
      simp [he, hj, Nat.add_mod]
  · obtain ⟨ho, he⟩ := hp same
    have hz : p.even % 2 = 0 := by omega
    have h1 : p.odd % 2 = 1 := by omega
    have ht : reset p = true := by simp [reset, low, hz, h1]
    simp only [ht, low, Nat.testBit_zero, Offsets.advance, Offsets.select]
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hj, ho, Nat.add_mod, hz, Nat.add_assoc]

theorem compose_concat (ps : List Offsets) (p : Offsets) :
    compose (ps ++ [p]) = (compose ps).append p := by
  induction ps with
  | nil => simp [compose, Offsets.zero_append, Offsets.append_zero]
  | cons q qs ih =>
    change q.append (compose (qs ++ [p])) = (q.append (compose qs)).append p
    rw [ih, Offsets.append_assoc]

private theorem scan_prefix (hs : ∀ p ∈ ps, Shape p) (j : Nat) (hi : i ≤ ps.length) :
    (compose (ps.take i)).advance j =
      j + ((ps.take i).map Offsets.even).sum + population i (active ps j) ∧
    low ((compose (ps.take i)).advance j) =
      before (toggles ps) (resets ps) (low j) i := by
  induction i with
  | zero => simp [compose, Offsets.advance_same, population, before]
  | succ i ih =>
    have lt : i < ps.length := hi
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_lt lt)
    obtain ⟨inc, bit⟩ := lane (hs _ (List.getElem_mem lt)) ((compose (ps.take i)).advance j)
    rw [List.take_succ_eq_append_getElem lt, compose_concat, Offsets.advance_append]
    constructor
    · rw [inc, h2, h1, List.map_append, List.sum_append]
      simp only [population, List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        testBit_active j lt]
      omega
    · rw [bit, h2, before]
      simp only [toggles, resets, testBit_mask _ lt]

/-- One population count suffices for all square tie corrections.
The list order matters only in the two masks. -/
theorem packed_eq (hs : ∀ p ∈ ps, Shape p) (j : Nat) :
    packed ps j = (compose ps).advance j := by
  simpa [packed] using (scan_prefix hs j (Nat.le_refl ps.length)).1.symm

/-! ### Clamping and the numerical guard -/

def capped (n : Nat) (ps : List Offsets) (j : Nat) : Nat :=
  j + (ps.map fun p => min p.even n).sum + population ps.length (active ps j)

private theorem bounds {xs : List Nat} {u : Nat} (h : ∀ x ∈ xs, x ≤ u) :
    xs.sum ≤ xs.length * u := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨l, r⟩ := List.forall_mem_cons.mp h
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih r
    omega

theorem population_le (n x : Nat) : population n x ≤ n := by
  let l := (List.range n).map fun i => (x.testBit i).toNat
  have h : ∀ t ∈ l, t ≤ 1 := by
    intro t mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    cases x.testBit i <;> decide
  simpa [l, population] using bounds h

theorem capped_le (n : Nat) (ps : List Offsets) (j : Nat) :
    capped n ps j ≤ j + ps.length * n + ps.length := by
  let l := ps.map fun p => min p.even n
  have h : ∀ t ∈ l, t ≤ n := by
    intro t mem
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp mem
    exact Nat.min_le_right _ _
  have lsum : l.sum ≤ ps.length * n := by simpa [l] using bounds h
  exact Nat.add_le_add (Nat.add_le_add_left lsum j) (population_le _ _)

private theorem member_le_sum {xs : List Nat} {v : Nat} (mem : v ∈ xs) :
    v ≤ xs.sum := by
  induction xs with
  | nil => simp at mem
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · have := ih tail
      omega

private theorem capped_fit {n j : Nat} (fit : capped n ps j < n) :
    ∀ p ∈ ps, p.even < n := by
  intro p mem
  have h := member_le_sum (List.mem_map_of_mem (f := fun p : Offsets => min p.even n) mem)
  unfold capped at fit
  omega

private theorem capped_eq {n : Nat} (hs : ∀ p ∈ ps, Shape p)
    (fit : ∀ p ∈ ps, p.even < n) (j : Nat) :
    capped n ps j = (compose ps).advance j := by
  rw [← packed_eq hs]
  have h : (ps.map fun p => min p.even n) = ps.map Offsets.even :=
    List.map_congr_left fun p m => Nat.min_eq_left (Nat.le_of_lt (fit p m))
  simp only [capped, packed, h]

open AnchorFMA (square)
open Anchor (summary)
variable {f : Format} {xs : List Nat} {e j : Nat}

/-- Compute both probes from physical input words. The formula permits
overflow to the infinity code even for both probes of a lane. -/
def lanes (f : Format) (nan e : Nat) (xs : List Nat) : List Offsets :=
  let B := f.n * e
  xs.map fun x => ⟨IEEE754.fma f .rn nan x x B - B,
    IEEE754.fma f .rn nan x x (B + 1) - (B + 1)⟩

theorem lanes_eq (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) :
    lanes f nan e xs = (xs.map (square f)).map (Anchor.probe f (2 ^ f.q) (f.n * e)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x m
  have := f.nt
  simp only [Function.comp_apply, Anchor.probe, Anchor.delta,
    AnchorFMA.fma_eq_step nan (hx x m) (show f.n * e ≤ f.inf by omega),
    AnchorFMA.fma_eq_step nan (hx x m) (show f.n * e + 1 ≤ f.inf by omega)]

/-- Use only the two raw word parities to build the masks. This holds
even before the numerical guard, including for overflowing lanes. -/
theorem word_masks (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0) (hi : i < xs.length) :
    let B := f.n * e
    let a := IEEE754.fma f .rn nan xs[i] xs[i] B
    let b := IEEE754.fma f .rn nan xs[i] xs[i] (B + 1)
    let ps := lanes f nan e xs
    (toggles ps).testBit i = low a ∧ (resets ps).testBit i = !(low a || low b) := by
  have h : i < (lanes f nan e xs).length := by simpa [lanes] using hi
  have base : (f.n * e) % 2 = 0 := by rw [Nat.mul_mod, hn, Nat.zero_mul, Nat.zero_mod]
  have ge (u : Nat) (hu : u ≤ f.inf) : u ≤ IEEE754.fma f .rn nan xs[i] xs[i] u := by
    rw [AnchorFMA.fma_eq_step nan (hx _ (List.getElem_mem hi)) hu]
    exact Anchor.step_ge (Nat.two_pow_pos _) hu
  have := f.nt
  have a := ge (f.n * e) (by omega)
  have b := ge (f.n * e + 1) (by omega)
  dsimp only
  rw [toggles, resets, testBit_mask _ h, testBit_mask _ h]
  constructor <;> apply Bool.eq_iff_iff.mpr <;> simp [lanes, low, reset] <;> omega

/-- Clamping *each* first displacement to the number of codes in a
binade gives a sufficient overflow sentinel. On either representation's
acceptance, all lanes are in the regime of the square tie formula. -/
theorem capped_eq_summary (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : capped f.n (lanes f nan e xs) j < f.n ∨
      (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j < f.n) :
    capped f.n (lanes f nan e xs) j =
      (summary f (2 ^ f.q) (f.n * e) (xs.map (square f))).advance j := by
  rw [lanes_eq nan hx hf] at fit ⊢
  have each : ∀ z ∈ xs.map (square f),
      Anchor.step f (2 ^ f.q) (f.n * e) z < f.n * e + f.n := by
    rcases fit with h | h
    · intro z m
      have l := capped_fit h _ (List.mem_map_of_mem m)
      simp only [Anchor.probe, Anchor.delta] at l
      omega
    · exact AnchorTie.fit_of_summary (Nat.two_pow_pos _) hf h
  apply capped_eq
  · intro p m
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp m
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp mz
    exact AnchorSquare.square_shape hf hn (each _ mz)
  · intro p m
    obtain ⟨z, mz, rfl⟩ := List.mem_map.mp m
    have := each _ mz
    simp only [Anchor.probe, Anchor.delta]
    omega

/-- The capped packed test is sound and complete for a serial FMA left
fold ending inside the starting binade. -/
theorem capped_iff (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0) (hj : j < f.n) :
    capped f.n (lanes f nan e xs) j < f.n ↔
      xs.foldl (fun a x => IEEE754.fma f .rn nan x x a) (f.n * e + j) < f.n * e + f.n := by
  rw [← AnchorFMA.summary_fits_iff nan hx hf hj]
  constructor
  · intro h
    rwa [← capped_eq_summary nan hx hf hn (.inl h)]
  · intro h
    rwa [capped_eq_summary nan hx hf hn (.inr h)]

theorem fold_of_capped (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) (hn : f.n % 2 = 0)
    (fit : capped f.n (lanes f nan e xs) j < f.n) :
    xs.foldl (fun a x => IEEE754.fma f .rn nan x x a) (f.n * e + j) =
      f.n * e + capped f.n (lanes f nan e xs) j := by
  have h := capped_eq_summary nan hx hf hn (.inl fit)
  rw [h] at fit ⊢
  exact AnchorFMA.fold_of_summary nan hx hf fit

/-! ### Raw words and bounded horizontal addition -/

/-- Sum clamped probe words *before* subtracting a single multiple of the anchor. -/
def raw (f : Format) (nan e : Nat) (xs : List Nat) : Nat :=
  let B := f.n * e
  (xs.map fun x => min (IEEE754.fma f .rn nan x x B) (B + f.n)).sum

theorem raw_eq (nan : Nat) (hx : ∀ x ∈ xs, x % f.sign < f.inf)
    (hf : f.n * e + f.n ≤ f.inf) :
    raw f nan e xs = xs.length * (f.n * e) +
      ((lanes f nan e xs).map fun p => min p.even f.n).sum := by
  induction xs with
  | nil => simp [raw, lanes]
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp hx
    have h : f.n * e ≤ IEEE754.fma f .rn nan x x (f.n * e) := by
      rw [AnchorFMA.fma_eq_step nan head (by omega)]
      exact Anchor.step_ge (Nat.two_pow_pos _) (by omega)
    specialize ih tail
    simp only [raw, lanes, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

open Format (binary32)

/-- The sum of words and the multiple of the base can wrap independently.
Take the correction count from the original, unclipped probes. -/
def word32 (nan e j : Nat) (xs : List Nat) : Nat :=
  let ps := lanes binary32 nan e xs
  (raw binary32 nan e xs % 2^32 + 2^32 - xs.length * (binary32.n * e) % 2^32 +
    j + population xs.length (active ps j)) % 2^32

theorem word32_mod (nan : Nat) (j : Nat)
    (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf) (he : e < 255) :
    word32 nan e j xs = capped binary32.n (lanes binary32 nan e xs) j % 2^32 := by
  have hf : binary32.n * e + binary32.n ≤ binary32.inf := by
    change 0x800000 * e + 0x800000 ≤ 0x7f800000
    omega
  have len : (lanes binary32 nan e xs).length = xs.length := by simp [lanes]
  rw [word32, raw_eq nan hx hf, capped, len]
  dsimp only
  omega

theorem word32_eq (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (he : e < 255) (hj : j < binary32.n) (hlen : xs.length ≤ 510) :
    word32 nan e j xs = capped binary32.n (lanes binary32 nan e xs) j := by
  rw [word32_mod nan j hx he]
  apply Nat.mod_eq_of_lt
  have bound := capped_le binary32.n (lanes binary32 nan e xs) j
  apply Nat.lt_of_le_of_lt bound
  have len : (lanes binary32 nan e xs).length = xs.length := by simp [lanes]
  change j < 0x800000 at hj
  have n : binary32.n = 0x800000 := rfl
  rw [len, n]
  omega

/-- A binary32 block including up to 510 lanes. Intermediate modular
addition and subtraction can overflow. The guard itself cannot wrap. -/
theorem block32 (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (he : e < 255) (hj : j < binary32.n) (hlen : xs.length ≤ 510) :
    let out := xs.foldl (fun a x => IEEE754.fma binary32 .rn nan x x a)
      (binary32.n * e + j)
    let w := word32 nan e j xs
    (w < binary32.n ↔ out < binary32.n * e + binary32.n) ∧
      (w < binary32.n → out = binary32.n * e + w) := by
  have hf : binary32.n * e + binary32.n ≤ binary32.inf := by
    change 0x800000 * e + 0x800000 ≤ 0x7f800000
    omega
  dsimp only
  rw [word32_eq nan hx he hj hlen]
  exact ⟨capped_iff nan hx hf rfl hj, fold_of_capped nan hx hf rfl⟩

/-- Consecutive reset flags consume at most the initial odd bit. -/
theorem all_reset (j : Nat) (odd : low j = true) (h : ∀ p ∈ ps, reset p = true)
    (ne : 0 < ps.length) : active ps j = 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < ps.length
  · rw [testBit_active j lt, h _ (List.getElem_mem lt), Bool.true_and]
    cases i with
    | zero => exact odd
    | succ i =>
      rw [before, resets, testBit_mask _ (show i < ps.length by omega),
        h _ (List.getElem_mem _)]
      simp [Nat.testBit_succ]
  · have l := Nat.mod_lt (act ps.length (toggles ps) (resets ps) (low j))
      (Nat.two_pow_pos ps.length)
    have m := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt lt)
    change active ps j < 2 ^ ps.length at l
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l m)]
    cases i with
    | zero => omega
    | succ => simp [Nat.testBit_succ]

private theorem population_one (n : Nat) : population (n + 1) 1 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [population] at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [Nat.testBit_succ]

/-- At length 511 a finite counterexample wraps exactly to zero. The
initial code is the greatest positive subnormal. Both probes overflow
in every lane and each pair of result words has two clear low bits. -/
theorem wrap_511 :
    let xs := List.replicate 511 0x7f7fffff
    word32 0 0 0x7fffff xs = 0 ∧
      xs.foldl (fun a x => IEEE754.fma binary32 .rn 0 x x a) 0x7fffff = binary32.inf := by
  let x := 0x7f7fffff
  have hx : ∀ u ∈ List.replicate 511 x, u % binary32.sign < binary32.inf := by
    intro u m
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp m
    decide
  constructor
  · have p : lanes binary32 0 0 (List.replicate 511 x) =
        List.replicate 511 (Offsets.mk 0x7f800000 0x7f7fffff) := by
      simp only [lanes, List.map_replicate]
      congr 1
      decide +kernel
    rw [word32_mod 0 _ hx (by decide), p]
    have each : ∀ q ∈ List.replicate 511 (Offsets.mk 0x7f800000 0x7f7fffff), reset q = true := by
      intro q m
      obtain ⟨_, rfl⟩ := List.mem_replicate.mp m
      decide
    rw [capped, all_reset _ (by decide) each (by rw [List.length_replicate]; decide), List.map_replicate,
      List.sum_replicate_nat, List.length_replicate, population_one 510]
    decide
  · let fma := fun a x => IEEE754.fma binary32 .rn 0 x x a
    have inf (k : Nat) : (List.replicate k x).foldl fma binary32.inf = binary32.inf := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ, List.foldl_cons, show fma binary32.inf x = binary32.inf by
          decide +kernel, ih]
    change (List.replicate (510 + 1) x).foldl fma _ = _
    rw [List.replicate_succ, List.foldl_cons, show fma 0x7fffff x = binary32.inf by
      decide +kernel, inf]

/-! ### Single-probe fast path -/

def base32 (nan e j : Nat) (xs : List Nat) : Nat :=
  (raw binary32 nan e xs % 2^32 + 2^32 - xs.length * (binary32.n * e) % 2^32 + j) % 2^32

open AnchorFMA (firstDelta)

private theorem clamp_equiv {l : List Nat} {n : Nat}
    (fit : (l.map (min n)).sum < n ∨ l.sum < n) :
    (l.map (min n)).sum = l.sum := by
  have h : l.map (min n) = l := by
    refine Eq.trans (b := l.map id) (List.map_congr_left ?_) (by simp)
    intro a mem
    have h := member_le_sum mem
    have h' := member_le_sum (List.mem_map_of_mem (f := min n) mem)
    change min n a = a
    omega
  rw [h]

/-- The positive even exponent shortcut admits one more lane. It
does not need to reserve space for the correction count. -/
theorem base32_eq (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (he : e < 255) (hj : j < binary32.n) (hlen : xs.length ≤ 511) :
    base32 nan e j xs =
      j + ((xs.map (firstDelta binary32 nan e)).map (min binary32.n)).sum := by
  have hf : binary32.n * e + binary32.n ≤ binary32.inf := by
    change 0x800000 * e + 0x800000 ≤ 0x7f800000
    omega
  let ds := xs.map (firstDelta binary32 nan e)
  have h : ((lanes binary32 nan e xs).map fun p => min p.even binary32.n) =
      ds.map (min binary32.n) := by
    simp only [lanes, ds, List.map_map, Function.comp_def, firstDelta, Nat.min_comm]
  have size : (ds.map (min binary32.n)).sum ≤ xs.length * binary32.n := by
    have all : ∀ u ∈ ds.map (min binary32.n), u ≤ binary32.n := by
      intro u m
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp m
      exact Nat.min_le_left _ _
    simpa only [ds, List.length_map] using bounds all
  rw [base32, raw_eq nan hx hf, h]
  change j < 0x800000 at hj
  have n : binary32.n = 0x800000 := rfl
  rw [n] at size ⊢
  unfold ds at size ⊢
  omega

theorem fast32 (nan : Nat) (hx : ∀ x ∈ xs, x % binary32.sign < binary32.inf)
    (hp : 0 < e) (he : e < 255) (even : e % 2 = 0) (hj : j < binary32.n)
    (hlen : xs.length ≤ 511) :
    let out := xs.foldl (fun a x => IEEE754.fma binary32 .rn nan x x a)
      (binary32.n * e + j)
    let w := base32 nan e j xs
    (w < binary32.n ↔ out < binary32.n * e + binary32.n) ∧
      (w < binary32.n → out = binary32.n * e + w) := by
  dsimp only
  rw [base32_eq nan hx he hj hlen, ← AnchorFMA.first_fits_iff nan hx hp he even hj]
  let ds := xs.map (firstDelta binary32 nan e)
  have h : j + (ds.map (min binary32.n)).sum < binary32.n ∨ j + ds.sum < binary32.n →
      (ds.map (min binary32.n)).sum = ds.sum := by
    intro fit
    exact clamp_equiv (by omega)
  constructor
  · constructor
    · intro fit
      rwa [← h (.inl fit)]
    · intro fit
      rwa [h (.inr fit)]
  · intro fit
    have eq := h (.inl fit)
    rw [eq] at fit ⊢
    rw [← Nat.add_assoc]
    exact AnchorFMA.fold_of_first nan hx hp he even fit

end AsIf.Optimizations.AnchorPacked
