import AsIf.X86.FixedInterleave
import AsIf.Semantics.Causal

/-!
The last attention output and skip connection reach the row selector
before the last gated FFN. Which rows are requested can therefore change
the width and implementation of *four* BF16 products. Compose decoded
row and tile executions with arbitrary deterministic functions operating
on individual positions between products. Inputs to a product are packed
pairs of BF16 values; outputs contain binary32 words.
-/

namespace AsIf.X86.Dot.Readout

open Panel (Shape address grid)
open Fixed.Product.Workers (Snapshot team writes Concurrent drain)

abbrev Scores (m : Nat) := Fin m → DWord

structure Matrix (m : Nat) where
  steps : Nat
  weight : Fin m → Vec

variable {m n z h v k : Nat} {X K : Type}

def Matrix.one (a : Matrix m) (x : Vec) : Scores m :=
  fun i => row x86 (a.weight i) x a.steps

def shape (a : Matrix m) (n dst : Nat) : Shape := ⟨m, n, a.steps, dst⟩

/-- Only the pairs actually consumed by this projection have to match.
There is no equality requirement on unused memory, strides between
calls, initial register states or the address of either matrix. -/
structure Inputs (a : Matrix m) (x : Fin n → Vec) (s : State) : Prop where
  left : ∀ i j, j < 32*a.steps → source s.mem (baseA s i.val) j = a.weight i j
  right : ∀ i j, j < 32*a.steps → source s.mem (baseB s i.val) j = x i j

def view (d : Shape) (mem : Memory) (j : Fin n) (i : Fin m) : DWord :=
  readD mem (address d i j)

inductive Method
  | rows (code : Code)
  | tiles (code : Code) (layout : Fixed.Layout) (panels workers : Nat)

/-- Each product can use a different tile shape, worker count and
load/store schedule, or call the decoded row once per cell. The
caller supplies the input bytes and reads the output of the run. -/
inductive Product (a : Matrix m) (x : Fin n → Vec) : Method → (Fin n → Scores m) → Prop
  | rows {s dst code ys out}
      (loaded : Inputs a x s)
      (lib : Library.Image code)
      (args : Panel.Shared (shape a n dst) s 1 1)
      (order : ys.Perm (grid (shape a n dst)))
      (exec : Panel.Rows x86 s (shape a n dst) code ys s.mem out) :
      Product a x (.rows code) (view (shape a n dst) out)
  | tiles {s dst code g p w snap result xs clock} {l : Fixed.Layout}
      (loaded : Inputs a x s)
      (cert : Fixed.Image l code g)
      (args : Panel.Args (shape a n dst) s l.m l.n)
      (pitch : count s = l.k) (panels : 0 < p) (workers : 0 < w)
      (ready : ∀ t ∈ team (shape a n dst) l p w, Snapshot (shape a n dst) l s (snap t))
      (order : xs.Perm (writes (shape a n dst) l (team (shape a n dst) l p w)))
      (exec : Concurrent (shape a n dst) l code snap result
        (team (shape a n dst) l p w) xs clock) :
      Product a x (.tiles code l p w) (view (shape a n dst) (drain (shape a n dst) l result s.mem xs))

variable {a : Matrix m} {x : Fin n → Vec} {y : Fin n → Scores m} {q q' : Method}

theorem Inputs.cell {s : State} (loaded : Inputs a x s) (dst : Nat) (j : Fin n) (i : Fin m) :
    Panel.cell x86 s (shape a n dst) i j = a.one (x j) i :=
  row_congr x86 (loaded.left i) (loaded.right j)

theorem Product.correct (run : Product a x q y) (j : Fin n) : y j = a.one (x j) := by
  funext i
  cases run with
  | rows loaded lib args order exec =>
    obtain ⟨_, calls, same⟩ := Panel.any_order lib args order x86
    rw [exec.unique calls]
    exact ((same.read args i.isLt j.isLt).symm.trans
      ((Panel.ideal_post x86 _ _).result i i.isLt j j.isLt)).trans (loaded.cell _ j i)
  | tiles loaded cert args pitch hp hw ready order exec =>
    have done := (Fixed.Product.Workers.independent cert args pitch ready
      (Fixed.Product.Workers.team_valid hp cert.shape _ _)
      (fun _ hx => order.mem_iff.mp hx) _).mp exec
    rw [Fixed.Product.Workers.result_eq cert args pitch hp hw ready done order]
    exact ((Panel.ideal_post x86 _ _).result i i.isLt j j.isLt).trans (loaded.cell _ j i)

theorem Product.gather {u : Fin k → Scores m} (ix : Fin k → Fin n)
    (full : Product a x q y) (part : Product a (x ∘ ix) q' u) : u = y ∘ ix := by
  funext i
  exact (part.correct i).trans (full.correct (ix i)).symm

structure Methods where
  up : Method
  branch : Method
  down : Method
  output : Method

/-- `X` can include the residual and the attention result. `prepare`,
`gate` and `finish` include any normalization, activation and conversion
to packed BF16. Their per-position semantics must be fixed. -/
structure Head (X : Type) (z h v : Nat) where
  up : Matrix z
  branch : Matrix z
  down : Matrix h
  output : Matrix v
  prepare : X → Vec
  gate : Scores z → Scores z → Vec
  finish : X → Scores h → Vec

namespace Head

def readout (a : Head X z h v) (r : X) : Scores v :=
  let t := a.prepare r
  let act := a.gate (a.up.one t) (a.branch.one t)
  a.output.one (a.finish r (a.down.one act))

def Run (a : Head X z h v) (r : Fin n → X) (plan : Methods) (out : Fin n → Scores v) : Prop :=
  ∃ u g d, Product a.up (a.prepare ∘ r) plan.up u ∧
    Product a.branch (a.prepare ∘ r) plan.branch g ∧
    Product a.down (fun j => a.gate (u j) (g j)) plan.down d ∧
    Product a.output (fun j => a.finish (r j) (d j)) plan.output out

variable {a : Head X z h v} {r : Fin n → X} {out : Fin n → Scores v} {plan other : Methods}

theorem Run.correct (run : a.Run r plan out) (j : Fin n) : out j = a.readout (r j) := by
  obtain ⟨u, g, d, u₁, g₁, d₁, o₁⟩ := run
  rw [o₁.correct j, d₁.correct j, u₁.correct j, g₁.correct j]
  rfl

/-- Selection may change the implementation of every product. It may
also permute or duplicate positions. The common output rows are exact. -/
theorem gather {part : Fin k → Scores v} (ix : Fin k → Fin n)
    (full : a.Run r plan out) (picked : a.Run (r ∘ ix) other part) : part = out ∘ ix := by
  funext i
  exact (picked.correct i).trans (full.correct (ix i)).symm

open Causal

theorem length (net : Network X K) (xs : List X) : (batch net xs).2.length = xs.length := by
  induction net generalizing xs with
  | nil => rfl
  | cons l ls ih => simp only [batch, ih, Layer.length]

def select (embed : Nat → X) (net : Network X K) (ts : List Nat)
    (ix : Fin n → Fin ts.length) (j : Fin n) : X :=
  let rows := (batch net (ts.map embed)).2
  rows[(ix j).val]'(by simp [rows, length, (ix j).isLt])

/-- Build KV and attention on every position, then gather the inputs
to the last four products. The selected scores and the entire network
state agree with evaluating every token separately. -/
theorem requested (embed : Nat → X) (net : Network X K) (ts : List Nat)
    (ix : Fin n → Fin ts.length) (run : a.Run (select embed net ts ix) plan out) :
    let model : Model X (Scores v) := ⟨embed, a.readout⟩
    let ref := model.teacher net ts
    (batch net (ts.map embed)).1 = ref.1 ∧
      ∀ j, ref.2[(ix j).val]? = some (ts[ix j], out j) := by
  dsimp only
  rw [← Model.evaluate_teacher]
  refine ⟨rfl, fun j => ?_⟩
  rw [run.correct j]
  simp [Model.evaluate, length, (ix j).isLt, select]

end Head
end AsIf.X86.Dot.Readout
