import AsIf.X86.FixedConcurrent

/-!
An instruction can read the memory left by any prefix of the shared
stores. The memory consulted at RET can differ from every prior read.
The slot and the input arrays are outside the destination. It follows
that even the control flow and return addresses agree with isolated
execution. No assumption about the values being stored is needed.
-/

namespace AsIf.X86.Dot.Interleaved

abbrev Views := Nat → Memory

def view (s : State) (m : Memory) : State :=
  { s with toCore := { s.toCore with mem := m } }

-- The local state tracks the entry memory. Every actual access, including
-- the return address, goes to a fresh view of shared byte memory.
def block (read : Views) : Nat → State → List Op → State
  | _, s, [] => s
  | i, s, op :: ops =>
    block read (i+1) (view (step x86 (view s (read i)) op) s.mem) ops

def leave (s : State) (m : Memory) :=
  view { s with toCore := (view s m).ret } s.mem

inductive Run (code : Code) (read : Views) : Nat → Nat → State → State → Prop
  | branch {i pc s ops yes no t} :
    decodeAt code pc = some (ops, .jnz yes no) →
    Run code read (i+ops.length+1) (if (block read i s ops).zf then no else yes)
      (block read i s ops) t →
    Run code read i pc s t
  | done {i pc s ops} :
    decodeAt code pc = some (ops, .ret) →
    Run code read i pc s (leave (block read i s ops) (read (i+ops.length)))

structure Stable (p : Permissions) (read : Views) (m : Memory) : Prop where
  data : ∀ i b k, p.read b k → ∀ j, b ≤ j → j < b+k → read i j = m j
  stack : ∀ i b, p.stack b → readLE (read i) b 8 = readLE m b 8

variable {s t u : State} {code : Code} {i pc : Nat} {read : Views} {p : Permissions}

theorem Run.unique (a : Run code read i pc s t) (b : Run code read i pc s u) : t = u := by
  induction a with
  | branch dec _ ih =>
    cases b with
    | branch dec' rest => rw [dec] at dec'; cases dec'; exact ih rest
    | done dec' => rw [dec] at dec'; cases dec'
  | done dec =>
    cases b with
    | branch dec' _ => rw [dec] at dec'; cases dec'
    | done dec' => rw [dec] at dec'; cases dec'; rfl

private theorem unchanged (s : State) (op : Op) : (step x86 s op).mem = s.mem := by
  cases op <;> rfl

theorem execute (stable : Stable p read s.mem) {ops : List Op}
    (safe : Safe x86 p s ops) (i : Nat) :
    block read i s ops = eval x86 s ops ∧ (eval x86 s ops).mem = s.mem := by
  induction ops generalizing s i with
  | nil => exact ⟨rfl,rfl⟩
  | cons op ops ih =>
    obtain ⟨allowed, tail⟩ := safe
    have one : view (step x86 (view s (read i)) op) s.mem = step x86 s op := by
      cases op <;> try rfl
      case load d b disp =>
        have eq : loaded (view s (read i)).toCore b disp = loaded s.toCore b disp := by
          funext l
          simp only [loaded, show addr (view s (read i)).toCore b disp =
            addr s.toCore b disp from rfl]
          split
          · apply congrArg (BitVec.ofNat 32)
            apply readLE_agree
            intro j lo hi
            exact stable.data i (addr s.toCore b disp) 64 allowed j (by omega) (by omega)
          · rfl
        rw [step, eq]
        rfl
    rw [block, one]
    obtain ⟨more, mem⟩ := ih (by rw [unchanged]; exact stable) tail (i+1)
    exact ⟨more, mem.trans (unchanged _ _)⟩

theorem replay (stable : Stable p read s.mem) (run : Dot.Run x86 p code pc s t)
    (i : Nat) : Run code read i pc s t := by
  induction run generalizing i with
  | @branch pc s ops yes no t dec safe _ ih =>
    have e := execute stable safe i
    refine .branch dec ?_
    rw [e.1]
    exact ih (by rw [e.2]; exact stable) _
  | @done pc s ops dec safe slot =>
    have e := execute stable safe i
    have obs := stable.stack (i+ops.length) _ slot
    have run := Run.done (read := read) (i := i) (s := s) dec
    rw [e.1] at run
    have ret : leave (eval x86 s ops) (read (i+ops.length)) =
        { eval x86 s ops with toCore := (eval x86 s ops).ret } := by
      simp only [leave, view, Core.ret, Core.write]
      rw [e.2, obs]
    rw [ret] at run
    exact run

end AsIf.X86.Dot.Interleaved

namespace AsIf.X86.Dot.Fixed.Product.Workers

open Panel (Shape Tile Index grid address Frame)

abbrev Clock := Tile → Nat → Nat

/-- Instructions can consult different prefixes of the stores. There
is no monotonicity requirement on `clock`. Each tile may have its own
initial registers and return address. -/
def Concurrent (d : Shape) (a : Layout) (code : Code) (snap result : Tile → State)
    (ts : List Tile) (xs : List Store) (clock : Clock) : Prop :=
  ∀ t ∈ ts, Interleaved.Run code
    (fun i => drain d a result (snap t).mem (xs.take (clock t i)))
    0 0 (start d a t (snap t)) (result t)

variable {d : Shape} {a : Layout} {s : State} {p n : Nat} {t : Tile}
  {code : Code} {g : Program} {snap result : Tile → State}
  {ts : List Tile} {xs : List Store}

/-- A per-instruction execution observes exactly the same registers as
an isolated run, in both directions. The frame argument works even for
an arbitrary family of provisional result registers. -/
theorem independent (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (ready : ∀ t ∈ ts, Snapshot d a s (snap t))
    (valid : ∀ t ∈ ts, Valid d a t) (allowed : ∀ x ∈ xs, x ∈ writes d a ts)
    (clock : Clock) :
    Concurrent d a code snap result ts xs clock ↔ Finish d a code snap result ts := by
  have exec (t) (ht : t ∈ ts) :
      let w := start d a t (snap t)
      ∃ u, Run x86 (permissions a w) code 0 w u ∧ Interleaved.Run code
        (fun i => drain d a result (snap t).mem (xs.take (clock t i))) 0 0 w u := by
    have r := ready t ht
    have size := r.args.size.trans (h.size.symm.trans pitch)
    obtain ⟨u, run, _⟩ := cert.correct (call_args r.args size (valid t ht) (snap t).mem)
    refine ⟨u, run, Interleaved.replay ?_ run 0⟩
    have fr (i : Nat) : Frame (snap t) d
        (drain d a result (snap t).mem (xs.take (clock t i))) :=
      prefix_frame cert.shape h valid (fun x hx => allowed x (List.mem_of_mem_take hx))
        result (fun _ _ => rfl)
    constructor
    · intro i b k access j lo hi
      exact fr i j (r.read h pitch (valid t ht) access lo hi).2.2
    · intro i b stack
      change b = ((snap t).reg rsp).toNat at stack
      rw [stack]
      exact Panel.stack_same r.args (fr i)
  constructor <;> intro run t ht <;> obtain ⟨u, a, b⟩ := exec t ht
  · exact b.unique (run t ht) ▸ a
  · exact a.unique (run t ht) ▸ b

theorem interleaved (cert : Image a code g) {ggml : Code} (lib : Library.Image ggml)
    (h : Panel.Shared d s a.m a.n) (pitch : count s = a.k) (hp : 0 < p) (hn : 0 < n)
    (ready : ∀ t ∈ team d a p n, Snapshot d a s (snap t))
    {ys : List Index} (order : ys.Perm (grid d)) :
    ∃ ref, Panel.Rows x86 s d ggml ys s.mem ref ∧
      ∀ xs, xs.Perm (writes d a (team d a p n)) → ∀ clock,
        (∃ result, Concurrent d a code snap result (team d a p n) xs clock) ∧
        ∀ result, Concurrent d a code snap result (team d a p n) xs clock →
          let out := drain d a result s.mem xs
          Panel.Post x86 s d out ∧ Panel.Agree s out ref ∧
          ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) = readD ref (address d i j) := by
  obtain ⟨ref, rows, same⟩ := Panel.any_order lib h order x86
  have v := team_valid hp cert.shape d n
  obtain ⟨u, good⟩ := complete cert h.toArgs pitch ready v
  refine ⟨ref, rows, ?_⟩
  intro xs perm clock
  have eq (r : Tile → State) := independent (result := r) cert h.toArgs pitch ready v
    (xs := xs) (fun _ hx => perm.mem_iff.mp hx) clock
  refine ⟨⟨u, (eq u).mpr good⟩, ?_⟩
  intro r done
  dsimp only
  rw [result_eq cert h.toArgs pitch hp hn ready ((eq r).mp done) perm]
  exact ⟨Panel.ideal_post _ _ _, same, fun _ hi _ hj => same.read h hi hj⟩

end AsIf.X86.Dot.Fixed.Product.Workers
