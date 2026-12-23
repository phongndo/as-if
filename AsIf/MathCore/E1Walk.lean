import AsIf.MathCore.E1Cells
import AsIf.MathCore.E1Inverse

/-!
Runs of the walks for `E_1` and `e^x*E_1`. A run is one kernel computation: it starts from a known state, passes over
some cells and ends in the state with which the next run starts. The inputs that a run lists come with their results.
-/

namespace AsIf.E1
open Packed Poly Sweep Cell EFT.Lane MathCore Grid

/-- Which function a run belongs to: `up` is `E_1` and `lin` is `e^x*E_1` above 5/4. -/
inductive Kind where
  | up
  | lin (back : Bool)
deriving DecidableEq

/-- A run over inputs. The state `a` is at the upper end, `b` at the lower end, `n` cells further down. `cuts` lists the
places where the results pass a power of 2. The tolerance is `P.T`. -/
structure Run where
  P : Par
  kind : Kind
  n : Nat
  a : State
  b : State
  cuts : List Nat
  list : List (Nat × Nat)

def Run.skip (u : Run) : List Nat := u.list.map Prod.fst

def State.same (s t : State) : Bool :=
  Nat.beq s.X t.X && (Nat.beq s.e t.e && (Nat.beq s.f t.f && (Nat.beq s.y t.y && Nat.beq s.κ t.κ)))

theorem State.same_eq {s t : State} (h : s.same t = true) : s = t := by
  cases s; cases t
  simp only [State.same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The kernel computation of a run. -/
noncomputable def Run.sweep (u : Run) : Bool :=
  powers (wide u.P.r u.P.t u.P.d) u.P.d u.P.r fun m =>
  match u.kind with
  | .up => u.P.up m u.list (u.list.map Prod.fst) (fun s => s.same u.b) u.n u.a.X u.a.e u.a.f u.a.y u.a.κ u.cuts
  | .lin back => u.P.lin m back u.list (u.list.map Prod.fst) (fun s => s.same u.b) u.n u.a.X u.a.e u.a.y u.a.κ u.cuts

/-- The next run starts where this one ends. The width of a cell may change, but not the units. -/
def Run.link (u v : Run) : Bool :=
  Nat.beq u.P.U v.P.U && (Nat.beq u.b.f v.a.f && (Nat.beq u.b.y v.a.y && (Nat.beq u.b.κ v.a.κ &&
    Nat.beq (u.b.X*2^u.P.w*2^v.P.g) (v.a.X*2^v.P.w*2^u.P.g))))

/-- The size conditions, for inputs `n/2^q` with `q = g + r - w`. -/
def Run.ok (u : Run) : Bool :=
  Nat.ble 1 u.P.g && (Nat.ble u.P.T (2^24) && (Nat.blt u.n u.a.X && (Nat.beq (u.b.X + u.n) u.a.X &&
  (Nat.ble (2^23) (u.b.X*2^u.P.r) && Nat.ble (u.a.X*2^u.P.r) (2^24)))))

/-- Neighbours in the list are linked. -/
def linked : List Run → Bool
  | [] => true
  | u::l => match l with
    | [] => true
    | v::_ => u.link v && linked l

/-- A run over the midpoints `(2*s+1)/2^(g+r+1)` of the results for inputs up to 5/4. -/
structure Back where
  P : Par
  own : Bool
  n : Nat
  a : Mark
  b : Mark
  list : List Hit

def Mark.same (s t : Mark) : Bool :=
  Nat.beq s.M t.M && (Nat.beq s.x t.x && (Nat.beq s.e t.e && (Nat.beq s.κ t.κ && (Nat.beq s.η t.η && Nat.beq s.a t.a))))

theorem Mark.same_eq {s t : Mark} (h : s.same t = true) : s = t := by
  cases s; cases t
  simp only [Mark.same, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

noncomputable def Back.sweep (u : Back) : Bool :=
  powers (wide u.P.r u.P.t u.P.d) u.P.d u.P.r fun m =>
  u.P.inv u.own m u.list (u.list.map Hit.s) (fun s => s.same u.b) u.n u.a.M u.a.x u.a.e u.a.κ u.a.η u.a.a

def Back.link (u v : Back) : Bool :=
  (u.own == v.own) && (Nat.beq u.P.U v.P.U && (Nat.beq u.b.x v.a.x && (Nat.beq u.b.e v.a.e && (Nat.beq u.b.κ v.a.κ &&
    (Nat.beq u.b.η v.a.η && Nat.beq (u.b.M*2^v.P.g) (v.a.M*2^u.P.g))))))

def Back.ok (u : Back) : Bool :=
  Nat.ble u.P.T (2^24) && (Nat.ble 5 (u.P.g + u.P.r) && (Nat.ble (u.P.g + u.P.r) 35 && (Nat.beq (u.a.M + u.n) u.b.M &&
  (Nat.ble (2^23) (u.a.M*2^u.P.r) && Nat.ble (u.b.M*2^u.P.r) (2^24)))))

def linkedB : List Back → Bool
  | [] => true
  | u::l => match l with
    | [] => true
    | v::_ => u.link v && linkedB l

end AsIf.E1
