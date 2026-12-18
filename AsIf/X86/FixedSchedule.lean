import AsIf.X86.DotNarrow

/-!
Validate the straight-line load/dot part of a fixed-pitch BF16 loop.
The register allocator and instruction scheduler can choose different
orders. A small symbolic interpreter recovers the ordered expression in
each accumulator, including both byte displacements and both operands.
All loads must be in range, including those whose results are dead.
-/

namespace AsIf.X86.Dot.Fixed

structure Layout where
  m : Nat
  n : Nat
  k : Nat
  deriving DecidableEq, Repr

def Layout.size (d : Layout) := d.m * d.n

def Layout.Valid (d : Layout) : Prop :=
  (d.size = 8 ∨ d.size = 12) ∧ 0 < d.k ∧ d.k % 64 = 0

instance (d : Layout) : Decidable d.Valid := by unfold Layout.Valid; infer_instance

-- The first eight pairs use the same reduction as the general 4×2
-- tile. Registers 16 and 17 are its scratch; extra pairs start at 18.
def acc (i p : Nat) := if i < 8 then i + 8*p else 18 + (i-8) + 4*p

inductive Term where
  | input (r : Nat)
  | load (base : Reg) (disp : Nat)
  | dot (c a b : Term)
  deriving DecidableEq, Repr

def Term.value (f : Arithmetic) (s : State) (j : Nat) : Term → DWord
  | .input r => s.z r j
  | .load b d => loaded s.toCore b d j
  | .dot c x y => f.dp (value f s j c) (value f s j x) (value f s j y)

abbrev Symbols := Nat → Term

def record (z : Symbols) : Op → Symbols
  | .load d b k => fun i => if i = d then .load b k else z i
  | .dot d a b => fun i => if i = d then .dot (z d) (z a) (z b) else z i
  | _ => z

def interpret (ops : List Op) : Symbols := ops.foldl record Term.input

def expected (d : Layout) (i p : Nat) : Term :=
  .dot (.input (acc i p)) (.load rdi (2*d.k*(i%d.m) + 64*p))
    (.load rsi (2*d.k*(i/d.m) + 64*p))

-- At the last iteration RAX = 2*k-128. Every read takes 64 bytes.
def bounded (d : Layout) : Op → Bool
  | .load _ r disp =>
    decide ((r = rdi ∧ 2*d.k + disp ≤ 2*d.k*d.m + 64) ∨
            (r = rsi ∧ 2*d.k + disp ≤ 2*d.k*d.n + 64))
  | .dot .. => true
  | _ => false

def check (d : Layout) (ops : List Op) : Bool :=
  ops.all (bounded d) &&
    (List.range d.size).all fun i =>
      (List.range 2).all fun p => decide (interpret ops (acc i p) = expected d i p)

def permissions (d : Layout) (s : State) : Permissions where
  read a k :=
    ((s.reg rdi).toNat ≤ a ∧ a+k ≤ (s.reg rdi).toNat + 2*d.k*d.m) ∨
    ((s.reg rsi).toNat ≤ a ∧ a+k ≤ (s.reg rsi).toNat + 2*d.k*d.n)
  stack a := a = (s.reg rsp).toNat

private def realize (f : Arithmetic) (s : State) (z : Symbols) : State :=
  { s with z := fun r j => (z r).value f s j }

variable {d : Layout} {ops : List Op} {s t : State}

private theorem simulation (h : ops.all (bounded d) = true)
    (f : Arithmetic) (s : State) (z : Symbols) :
    eval f (realize f s z) ops = realize f s (ops.foldl record z) := by
  induction ops generalizing z with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have one : step f (realize f s z) op = realize f s (record z op) := by
      cases op <;> try simp [bounded] at h
      all_goals
        simp only [step, realize, record, State.put, State.mk.injEq, true_and]
        funext i j
        unfold Bank.put
        split <;> rfl
    change eval f (step f (realize f s z) op) ops = _
    rw [one]
    exact ih h.2 _

theorem symbolic (h : check d ops = true) (f : Arithmetic) (s : State) :
    (eval f s ops).toCore = s.toCore ∧ ∀ i, i < d.size → ∀ p, p < 2 → ∀ j,
      (eval f s ops).z (acc i p) j = f.dp (s.z (acc i p) j)
        (loaded s.toCore rdi (2*d.k*(i%d.m) + 64*p) j)
        (loaded s.toCore rsi (2*d.k*(i/d.m) + 64*p) j) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have eq : eval f s ops = realize f s (interpret ops) :=
    simulation (List.all_eq_true.mpr h.1) f s Term.input
  rw [eq]
  refine ⟨rfl, ?_⟩
  intro i hi p hp j
  change (interpret ops (acc i p)).value f s j = _
  rw [h.2 i hi p hp]
  rfl

theorem safe (h : ops.all (bounded d) = true) (f : Arithmetic)
    (a : t.reg rdi = s.reg rdi) (b : t.reg rsi = s.reg rsi)
    (x : (t.reg rax).toNat + 128 ≤ 2*d.k) :
    Safe f (permissions d s) t ops := by
  induction ops generalizing t with
  | nil => trivial
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have same : (step f t op).toCore = t.toCore := by
      cases op <;> first | rfl | simp [bounded] at h
    refine ⟨?_, ih h.2 (by rw [same]; exact a) (by rw [same]; exact b)
      (by rw [same]; exact x)⟩
    cases op <;> try trivial
    simp only [bounded, decide_eq_true_eq] at h
    rcases h.1 with ⟨rfl, ha⟩ | ⟨rfl, hb⟩
    · left
      simp only [addr, a]
      omega
    · right
      simp only [addr, b]
      omega

end AsIf.X86.Dot.Fixed
