import AsIf.Optimizations.ReductionProbe

/-!
A finite-state invariant checked by the kernel. The four bits record the
presence of four labeled leaves. A flag becomes true when a subtree
contains a required pair without its outgroup. The fourth label is
absent in a triple. The word records the actual binary32 computation,
including all additions of zeros and both operand orders.
-/
namespace AsIf.Reduction.Monitor
open Probe

inductive Shape where
  | triple | comb | fork
  deriving DecidableEq

inductive Style where
  | positive | signed
  deriving DecidableEq

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def zero : Mask := ⟨false,false,false,false⟩
def A : Mask := ⟨true,false,false,false⟩
def B : Mask := ⟨false,true,false,false⟩
def C : Mask := ⟨false,false,true,false⟩
def D : Mask := ⟨false,false,false,true⟩

def Mask.disjoint (p q : Mask) :=
  !(p.a && q.a || p.b && q.b || p.c && q.c || p.d && q.d)

def Mask.union (p q : Mask) : Mask :=
  ⟨p.a || q.a,p.b || q.b,p.c || q.c,p.d || q.d⟩

def full (k : Shape) : Mask := ⟨true,true,true,k != .triple⟩

def term (s : Style) (k : Shape) (p : Mask) : Nat :=
  match s, k with
  | .signed, _ =>
    if p.a then 0x3f80 else if p.b then 0x33a0 else if p.c then 0xbf80 else if p.d then 0x3340 else 0
  | .positive, .triple =>
    if p.a then 0x33a0 else if p.b then 0x3f80 else if p.c then 0x3380 else 0
  | .positive, .comb =>
    if p.a || p.b then 0x3340 else if p.c then 0x3f80 else if p.d then 0x3380 else 0
  | .positive, .fork =>
    if p.a || p.b then 0x3300 else if p.c then 0x3f80 else if p.d then 0x33a0 else 0

def expected : Style → Shape → Nat
  | .positive, _ => 0x3f800002
  | .signed, .triple => 0x34000000
  | .signed, .comb => 0x34300000
  | .signed, .fork => 0x34400000

def observe (s : Style) (k : Shape) (v : Nat) : Bool :=
  match s with
  | .positive => bit v
  | .signed => v / 65536 == expected s k / 65536

structure State where
  mask : Mask
  first : Bool
  second : Bool
  value : Nat
  deriving DecidableEq

def atom (s : Style) (k : Shape) (m : Mask) : State :=
  ⟨m,false,false,leaf (term s k m)⟩

def step (k : Shape) (l r : State) : State :=
  let m := l.mask.union r.mask
  let x := m.a && m.b && !m.c
  let y := match k with
    | .triple => false
    | .comb => m.a && m.c && !m.d
    | .fork => m.c && m.d && !m.a
  ⟨m,l.first || r.first || x,l.second || r.second || y,add l.value r.value⟩

def good (k : Shape) (p : State) := p.first && (k == .triple || p.second)

def singletons (k : Shape) := if k == .triple then [A,B,C] else [A,B,C,D]

/-- Low to high bits of m encode a through d. Low to high bits of f
encode the two recorded pairs. These are proof witnesses only. -/
private def st (m f v : Nat) : State :=
  ⟨⟨m.testBit 0,m.testBit 1,m.testBit 2,m.testBit 3⟩,f.testBit 0,f.testBit 1,v⟩

def states : Style → Shape → List State
  | .positive, .triple =>
    [st 0 0 0x0, st 1 0 0x33a00000, st 2 0 0x3f800000,
     st 4 0 0x33800000, st 3 1 0x3f800001, st 5 0 0x34100000,
     st 6 0 0x3f800000, st 7 1 0x3f800002, st 7 0 0x3f800001]
  | .positive, .comb =>
    [st 0 0 0x0, st 1 0 0x33400000, st 2 0 0x33400000,
     st 4 0 0x3f800000, st 8 0 0x33800000, st 3 1 0x33c00000,
     st 5 2 0x3f800000, st 9 0 0x33e00000, st 6 0 0x3f800000,
     st 10 0 0x33e00000, st 12 0 0x3f800000, st 7 3 0x3f800001,
     st 11 1 0x34200000, st 7 2 0x3f800000, st 13 2 0x3f800000,
     st 13 0 0x3f800001, st 14 0 0x3f800000, st 14 0 0x3f800001,
     st 13 0 0x3f800000, st 15 3 0x3f800002, st 15 1 0x3f800001,
     st 15 2 0x3f800000, st 15 0 0x3f800001, st 15 0 0x3f800000,
     st 15 2 0x3f800001]
  | .positive, .fork =>
    [st 0 0 0x0, st 1 0 0x33000000, st 2 0 0x33000000,
     st 4 0 0x3f800000, st 8 0 0x33a00000, st 3 1 0x33800000,
     st 5 0 0x3f800000, st 9 0 0x33e00000, st 6 0 0x3f800000,
     st 10 0 0x33e00000, st 12 2 0x3f800001, st 7 1 0x3f800000,
     st 11 1 0x34100000, st 7 0 0x3f800000, st 13 0 0x3f800001,
     st 14 2 0x3f800001, st 13 2 0x3f800001, st 15 1 0x3f800001,
     st 15 0 0x3f800001, st 15 2 0x3f800001, st 15 3 0x3f800002]
  | .signed, .triple =>
    [st 0 0 0x0, st 1 0 0x3f800000, st 2 0 0x33a00000,
     st 4 0 0xbf800000, st 3 1 0x3f800001, st 5 0 0x0,
     st 6 0 0xbf7fffff, st 7 1 0x34000000, st 7 0 0x33a00000,
     st 7 0 0x33800000]
  | .signed, .comb =>
    [st 0 0 0x0, st 1 0 0x3f800000, st 2 0 0x33a00000,
     st 4 0 0xbf800000, st 8 0 0x33400000, st 3 1 0x3f800001,
     st 5 2 0x0, st 9 0 0x3f800000, st 6 0 0xbf7fffff,
     st 10 0 0x34000000, st 12 0 0xbf7fffff, st 7 3 0x34000000,
     st 11 1 0x3f800001, st 7 2 0x33a00000, st 13 2 0x33400000,
     st 13 0 0x0, st 7 2 0x33800000, st 14 0 0xbf7ffffe,
     st 13 0 0x33800000, st 15 3 0x34300000, st 15 1 0x34000000,
     st 15 2 0x34000000, st 15 0 0x33a00000, st 15 2 0x33e00000,
     st 15 0 0x34000000, st 15 0 0x34100000, st 15 1 0x34400000,
     st 15 0 0x33800000]
  | .signed, .fork =>
    [st 0 0 0x0, st 1 0 0x3f800000, st 2 0 0x33a00000,
     st 4 0 0xbf800000, st 8 0 0x33400000, st 3 1 0x3f800001,
     st 5 0 0x0, st 9 0 0x3f800000, st 6 0 0xbf7fffff,
     st 10 0 0x34000000, st 12 2 0xbf7fffff, st 7 1 0x34000000,
     st 11 1 0x3f800001, st 7 0 0x33a00000, st 13 0 0x33400000,
     st 13 0 0x0, st 7 0 0x33800000, st 14 2 0xbf7ffffe,
     st 13 2 0x33800000, st 15 1 0x34300000, st 15 1 0x34000000,
     st 15 0 0x34000000, st 15 0 0x33a00000, st 15 0 0x33e00000,
     st 15 2 0x34000000, st 15 2 0x34100000, st 15 3 0x34400000,
     st 15 0 0x33800000]

def neutral (p : State) :=
  add 0 p.value == p.value && add p.value 0 == p.value

def checks (s : Style) (k : Shape) : Bool :=
  let xs := states s k
  ((zero :: singletons k).all fun m => xs.contains (atom s k m)) &&
  xs.all fun p =>
    neutral p && (p.mask != full k ||
     (observe s k p.value == good k p &&
      (p.value == expected s k) == good k p &&
      (s != .signed || p.value % 65536 == 0))) &&
    xs.all fun q => !(p.mask.disjoint q.mask) || xs.contains (step k p q)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked (s : Style) (k : Shape) : checks s k = true := by
  cases s <;> cases k <;> decide +kernel

variable {s : Style} {k : Shape} {p q : State}

theorem single (s : Style) (k : Shape) {m : Mask} (h : m = zero ∨ m ∈ singletons k) :
    atom s k m ∈ states s k := by
  have g := checked s k
  simp only [checks, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at g
  exact g.1 m (List.mem_cons.mpr h)

theorem closed (hp : p ∈ states s k) (hq : q ∈ states s k) (d : p.mask.disjoint q.mask) :
    step k p q ∈ states s k := by
  have h := checked s k
  simp only [checks, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem] at h
  exact ((h.2 p hp).2 q hq).resolve_left (by simp [d])

theorem pad (hp : p ∈ states s k) :
    add 0 p.value = p.value ∧ add p.value 0 = p.value := by
  have h := checked s k
  simp only [checks, List.all_eq_true, neutral, Bool.and_eq_true, beq_iff_eq] at h
  exact (h.2 p hp).1.1

theorem atRoot (h : p ∈ states s k) (e : p.mask = full k) :
    observe s k p.value = good k p ∧ (p.value = expected s k ↔ good k p) ∧
    (s = .signed → p.value % 65536 = 0) := by
  have g := checked s k
  simp only [checks, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at g
  have ⟨⟨a,b⟩,c⟩ := ((g.2 p h).1.2).resolve_left (fun ne => ne e)
  exact ⟨a,by rw [← beq_iff_eq, b],fun h => c.resolve_left (fun ne => ne h)⟩

end AsIf.Reduction.Monitor
