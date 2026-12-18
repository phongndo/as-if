import AsIf.X86.Store
import AsIf.Kernels.BF16Correct

/-!
Shared effects for both GPU images. Reuse the little-endian byte
memory operations from the CPU model. A lane can issue a read, compute
with its result, and issue a write. Scheduling one action at a time
permits all loads to run before any stores and also arbitrary overlaps
between groups. There is no atomic whole-invocation step.
-/

namespace AsIf.GPU

open X86 (Memory readLE readD storeLE readLE_agree readLE_storeLE storeLE_frame)

abbrev Word := BitVec 32

/-- Both images are supplied as little-endian dwords. Refuse partial
instructions even if the prefix would otherwise terminate. -/
def wordsLE : List X86.Byte → Option (List Nat)
  | [] => some []
  | a::b::c::e::rest => do
    let tail ← wordsLE rest
    return (a.toNat + 256*(b.toNat + 256*(c.toNat + 256*e.toNat))) :: tail
  | _ => none

structure Layout where
  src : Nat
  dst : Nat
  srcBytes : Nat
  dstBytes : Nat
  groups : Nat

def Layout.count (d : Layout) := d.srcBytes / 4
def Layout.threads (d : Layout) := d.groups * 64
def Layout.input (d : Layout) (i : Nat) := d.src + 4*i
def Layout.output (d : Layout) (i : Nat) := d.dst + 4*i

/-- A one-dimensional dispatch. Lengths and base addresses are in bytes.
The caller supplies backed, accessible nonaliasing regions. -/
structure Valid (d : Layout) : Prop where
  positive : 0 < d.srcBytes
  aligned : d.src % 4 = 0 ∧ d.dst % 4 = 0 ∧ d.srcBytes % 4 = 0 ∧ d.dstBytes % 4 = 0
  fits : d.srcBytes ≤ d.dstBytes
  offsets : d.dstBytes < 2^31
  srcEnd : d.src + d.srcBytes ≤ 2^48
  dstEnd : d.dst + d.dstBytes ≤ 2^48
  separate : d.src + d.srcBytes ≤ d.dst ∨ d.dst + d.dstBytes ≤ d.src
  cover : d.count ≤ d.threads
  grid : d.threads ≤ 2^32

variable {d : Layout} {i j p : Nat}

theorem bounds (h : Valid d) (hi : i < d.count) :
    d.input i + 4 ≤ d.src + d.srcBytes ∧ d.output i + 4 ≤ d.dst + d.dstBytes ∧
    d.input i + 4 ≤ 2^48 ∧ d.output i + 4 ≤ 2^48 ∧ 4*i < 2^31 := by
  have := h.fits
  have := h.offsets
  have := h.srcEnd
  have := h.dstEnd
  unfold Layout.count at hi
  unfold Layout.input Layout.output
  omega

theorem global_id (d : Layout) (i : Nat) (hi : i < d.threads) :
    i / 64 < d.groups ∧ i % 64 < 64 ∧ i / 64 * 64 + i % 64 = i := by
  unfold Layout.threads at hi
  omega

inductive Task where
  | fault
  | done
  | load (addr : Nat) (resume : Word → Task)
  | store (addr : Nat) (value : Word) (rest : Task)

def encode (x : Word) : Word := BitVec.ofNat 32 (BF16.spec x)

theorem encode_eq (x : Word) : (encode x).toNat = BF16.spec x := by
  rw [encode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := BF16.fits x
  omega

def fetch (d : Layout) (i : Nat) : Task :=
  .load (d.input i) fun x => .store (d.output i) (encode x) .done

def ideal (d : Layout) (i : Nat) : Task := if i < d.count then fetch d i else .done

/-- A possible byte access along *any* sequence of read results. -/
inductive Access (p : Nat) : Bool → Task → Prop
  | read {a k} : a ≤ p → p < a+4 → Access p false (.load a k)
  | write {a x k} : a ≤ p → p < a+4 → Access p true (.store a x k)
  | loaded {a k w x} : Access p w (k x) → Access p w (.load a k)
  | stored {a x k w} : Access p w k → Access p w (.store a x k)

theorem footprint {w : Bool} (a : Access p w (ideal d i)) :
    i < d.count ∧ (if w then d.output i else d.input i) ≤ p ∧
      p < (if w then d.output i else d.input i) + 4 := by
  unfold ideal at a
  split at a
  · rename_i hi
    refine ⟨hi, ?_⟩
    unfold fetch at a
    cases a with
    | read lo up => exact ⟨lo, up⟩
    | loaded a =>
      cases a with
      | write lo up => exact ⟨lo, up⟩
      | stored bad => cases bad
  · cases a

def Exact (d : Layout) (code : Nat → Task) : Prop :=
  ∀ i, i < d.threads → code i = ideal d i

def RaceFree (d : Layout) (code : Nat → Task) : Prop :=
  ∀ i j, i < d.threads → j < d.threads → i ≠ j → ∀ p w,
    Access p true (code i) → Access p w (code j) → False

variable {code : Nat → Task}

theorem race_free (h : Valid d) (e : Exact d code) : RaceFree d code := by
  intro i j hi hj ne p w a b
  rw [e i hi] at a
  rw [e j hj] at b
  obtain ⟨il, a₁, a₂⟩ := footprint a
  obtain ⟨jl, b₁, b₂⟩ := footprint b
  have := (bounds h il).2.1
  have := (bounds h jl).1
  have := h.separate
  cases w <;> simp only [Bool.false_eq_true, ↓reduceIte, Layout.input, Layout.output] at * <;> omega

structure State where
  mem : Memory
  lane : Nat → Task

def replace (code : Nat → Task) (i : Nat) (t : Task) : Nat → Task :=
  fun j => if j = i then t else code j

def step (s : State) (i : Nat) : Option State :=
  match s.lane i with
  | .load a k => some ⟨s.mem, replace s.lane i (k (readD s.mem a))⟩
  | .store a x k => some ⟨storeLE s.mem a x.toNat 4, replace s.lane i k⟩
  | _ => none

def run (s : State) : List Nat → Option State
  | [] => some s
  | i :: rest => (step s i).bind (fun t => run t rest)

def plan (d : Layout) : List Nat := List.range d.count ++ List.range d.count

def Frame (d : Layout) (m t : Memory) : Prop :=
  ∀ p, p < d.dst ∨ d.dst + 4*d.count ≤ p → t p = m p

def answer (d : Layout) (m : Memory) (i : Nat) := BF16.spec (readD m (d.input i))

structure Post (d : Layout) (m : Memory) (s : State) : Prop where
  done : ∀ i, i < d.threads → s.lane i = .done
  values : ∀ i, i < d.count → readLE s.mem (d.output i) 4 = answer d m i
  frame : Frame d m s.mem

private def pending (d : Layout) (m : Memory) (i : Nat) (n : Nat) : Task :=
  if n = 0 then .done
  else if n = 1 then .store (d.output i) (encode (readD m (d.input i))) .done
  else fetch d i

private structure Inv (d : Layout) (m : Memory) (s : State) (xs : List Nat) : Prop where
  bound : ∀ i ∈ xs, i < d.count
  twice : ∀ i, xs.count i ≤ 2
  ready : ∀ i, i < d.threads → s.lane i = pending d m i (xs.count i)
  values : ∀ i, i < d.count → i ∉ xs → readLE s.mem (d.output i) 4 = answer d m i
  frame : Frame d m s.mem

variable {m : Memory} {s : State} {xs : List Nat}

private theorem begin_run (e : Exact d code) (perm : xs.Perm (plan d)) (m : Memory) :
    Inv d m ⟨m, code⟩ xs := by
  have count (i : Nat) : xs.count i = if i < d.count then 2 else 0 := by
    rw [perm.count_eq i, plan, List.count_append, List.count_range]
    split <;> rfl
  have mem (i : Nat) : i ∈ xs ↔ i < d.count := by
    simp [perm.mem_iff, plan]
  refine ⟨fun i => (mem i).mp, fun i => by rw [count]; split <;> decide, ?_, ?_, fun _ _ => rfl⟩
  · intro i hi
    change code i = _
    rw [e i hi, count, ideal]
    split <;> rfl
  · exact fun i hi off => False.elim (off ((mem i).mpr hi))

private theorem input_unchanged (h : Valid d) (fr : Frame d m s.mem) (hi : i < d.count) :
    readD s.mem (d.input i) = readD m (d.input i) := by
  unfold readD
  apply congrArg
  apply readLE_agree
  intro a lo up
  have := (bounds h hi).1
  have := h.fits
  have := h.separate
  apply fr
  unfold Layout.input Layout.count at *
  omega

private theorem advance (h : Valid d) (w : Inv d m s (i::xs)) :
    ∃ t, step s i = some t ∧ Inv d m t xs := by
  have inside := w.bound i (by simp)
  have head := w.ready i (Nat.lt_of_lt_of_le inside h.cover)
  have hn := w.twice i
  simp only [List.count_cons_self] at head hn
  have tailBound : ∀ j ∈ xs, j < d.count := fun j hj => w.bound j (by simp [hj])
  have tailTwice : ∀ j, xs.count j ≤ 2 := by
    intro j
    have := w.twice j
    rw [List.count_cons] at this
    omega
  have ready : ∀ j, j < d.threads → j ≠ i → s.lane j = pending d m j (xs.count j) := by
    intro j hj ne
    simpa [ne, Ne.symm ne] using w.ready j hj
  have saved : ∀ j, j < d.count → j ∉ xs → j ≠ i →
      readLE s.mem (d.output j) 4 = answer d m j := by
    intro j hj off ne
    exact w.values j hj (by simp [ne, off])
  rcases (show xs.count i = 0 ∨ xs.count i = 1 by omega) with zero | one
  · rw [zero] at head
    let v := encode (readD m (d.input i))
    change s.lane i = .store (d.output i) v .done at head
    refine ⟨⟨storeLE s.mem (d.output i) v.toNat 4, replace s.lane i .done⟩,
      by rw [step, head], tailBound, tailTwice, ?_, ?_, ?_⟩
    · intro j hj
      by_cases eq : j = i
      · subst j; simp [replace, zero, pending]
      · simpa [replace, eq] using ready j hj eq
    · intro j hj off
      by_cases eq : j = i
      · subst j
        exact (readLE_storeLE s.mem (d.output i) v.toNat 4 v.isLt).trans (encode_eq _)
      · refine Eq.trans (readLE_agree (t := s.mem) ?_) (saved j hj off eq)
        intro p lo up
        apply storeLE_frame
        unfold Layout.output at *
        omega
    · intro p far
      refine Eq.trans (storeLE_frame _ _ _ _ _ ?_) (w.frame p far)
      unfold Layout.output
      omega
  · rw [one] at head
    change s.lane i = .load (d.input i) (fun x => .store (d.output i) (encode x) .done) at head
    refine ⟨⟨s.mem, replace s.lane i (pending d m i 1)⟩, ?_, tailBound, tailTwice,
      ?_, ?_, w.frame⟩
    · rw [step, head]
      dsimp
      rw [input_unchanged h w.frame inside]
      rfl
    · intro j hj
      by_cases eq : j = i
      · subst j; simp [replace, one]
      · simpa [replace, eq] using ready j hj eq
    · intro j hj off
      apply saved j hj off
      intro eq
      subst j
      have := List.count_eq_zero_of_not_mem off
      omega

/-- The frame holds after every prefix of every complete schedule.
In particular data stores cannot transiently modify a descriptor. -/
theorem prefix_frame (h : Valid d) (e : Exact d code) (m : Memory) {before after : List Nat}
    (perm : (before ++ after).Perm (plan d)) :
    ∃ s, run ⟨m, code⟩ before = some s ∧ Frame d m s.mem := by
  suffices ∀ (xs : List Nat) (s : State), Inv d m s (xs ++ after) →
      ∃ t, run s xs = some t ∧ Frame d m t.mem from
    this before _ (begin_run e perm m)
  intro xs
  induction xs with
  | nil => exact fun s w => ⟨s, rfl, w.frame⟩
  | cons i xs ih =>
    intro s w
    obtain ⟨t, next, inv⟩ := advance h w
    obtain ⟨u, tail, frame⟩ := ih t inv
    exact ⟨u, by rw [run, next]; exact tail, frame⟩

/-- Every ordering with two memory actions per active invocation terminates.
The first action must fetch from the original source even if some other
invocations have already stored. No actions are owed by padded lanes. -/
theorem any_order (h : Valid d) (e : Exact d code) (m : Memory) (perm : xs.Perm (plan d)) :
    ∃ t, run ⟨m, code⟩ xs = some t ∧ Post d m t := by
  suffices ∀ (steps : List Nat) (s : State), Inv d m s steps →
      ∃ t, run s steps = some t ∧ Post d m t from
    this xs _ (begin_run e perm m)
  intro steps
  induction steps with
  | nil =>
    intro s w
    refine ⟨s, rfl, ?_, fun i hi => w.values i hi (by simp), w.frame⟩
    intro i hi
    simpa [pending] using w.ready i hi
  | cons i rest ih =>
    intro s w
    obtain ⟨t, next, inv⟩ := advance h w
    obtain ⟨u, tail, post⟩ := ih t inv
    exact ⟨u, by rw [run, next]; exact tail, post⟩

end AsIf.GPU
