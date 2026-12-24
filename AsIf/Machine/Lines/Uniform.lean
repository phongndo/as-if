import AsIf.Machine.Lines

/-!
The contracts of `as_if_uniform_line` and `as_if_uniform_group`: the arrays hold what
`LineBatch.uniformLine` and `LineBatch.uniformGroup` make.

`run` and `mem` say the same in the order of the machine code, and `UniformGroup.same` says that a
line of the group is what the function for one line makes.
-/

namespace AsIf.Machine.Lines

open AsIf.Math64 AsIf.Optimizations Sym

/-! ## `uniform_filter1d`, one line -/

namespace UniformLine

/-- `length` results from `size + length - 1` numbers. The arrays do not meet. -/
def pre : List W64 → Heap → Prop
  | [i, o, length, size], h => 0 < length.toNat ∧
      h.Array 8 i.toNat (size.toNat + length.toNat - 1) false ∧
      h.Array 8 o.toNat length.toNat true ∧
      Apart i.toNat (8*(size.toNat + length.toNat - 1)) o.toNat (8*length.toNat)
  | _, _ => False

/-- The line that `LineBatch.uniformLine` makes is in the array, and nothing else has changed. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [i, o, length, size], h, vs, K => vs = [] ∧ ∀ A, Doubles A →
      Out h o.toNat length.toNat (LineBatch.uniformLine A size.toNat length.toNat
        (view h i.toNat) (view h o.toNat)) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- The sum of the first `n` numbers. -/
def sum (v : LineBatch.Mem W64) (n : Nat) : W64 :=
  LineBatch.loop (fun ll t => dadd t (v ll)) n 0#64

/-- The sum and the line after `n` more results. -/
def run (v o : LineBatch.Mem W64) (size : W64) (n : Nat) : W64 × LineBatch.Mem W64 :=
  LineBatch.loop (fun t r => (dadd r.1 (dsub (v (size.toNat + t)) (v t)),
    LineBatch.set r.2 (t + 1) (ddiv (dadd r.1 (dsub (v (size.toNat + t)) (v t))) (i64d size)))) n
    (sum v size.toNat, LineBatch.set o 0 (ddiv (sum v size.toNat) (i64d size)))

theorem uniform_run {A : LineBatch.Steps W64} (D : Doubles A) (v o : LineBatch.Mem W64)
    (size : W64) (length : Nat) :
    LineBatch.uniformLine A size.toNat length v o = (run v o size (length - 1)).2 := by
  unfold LineBatch.uniformLine
  rw [D.add, D.slide, D.mean, D.zero]
  dsimp only
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem sum_succ (v : LineBatch.Mem W64) (n : Nat) : sum v (n+1) = dadd (sum v n) (v n) := rfl

theorem run_zero (v o : LineBatch.Mem W64) (size : W64) :
    run v o size 0 = (sum v size.toNat, LineBatch.set o 0 (ddiv (sum v size.toNat) (i64d size))) :=
  rfl

theorem run_succ (v o : LineBatch.Mem W64) (size : W64) (n : Nat) : run v o size (n+1) =
    (dadd (run v o size n).1 (dsub (v (size.toNat + n)) (v n)), LineBatch.set
      (run v o size n).2 (n + 1)
      (ddiv (dadd (run v o size n).1 (dsub (v (size.toNat + n)) (v n))) (i64d size))) := rfl

/-- At the first loop: `c` numbers are left, and `a` is the address of the next one. -/
def Sum (h : Heap) (i size a c s : W64) (K : Heap) : Prop :=
  K = h ∧ ∃ n, a.toNat = i.toNat + 8*n ∧ c.toNat + n = size.toNat ∧ c.toNat ≠ 0 ∧
    s = sum (view h i.toNat) n

/-- At the second loop: `n` results are there after the first one. -/
def Run (h : Heap) (i o length size : W64) (n : Nat) (s q : W64) (K : Heap) : Prop :=
  n + 1 < length.toNat ∧ s = (run (view h i.toNat) (view h o.toNat) size n).1 ∧ q = i64d size ∧
    Out h o.toNat length.toNat (run (view h i.toNat) (view h o.toNat) size n).2 K

theorem Run.done {h K : Heap} {i o length size : W64} {n : Nat} (e : n + 1 = length.toNat)
    (w : Out h o.toNat length.toNat (run (view h i.toNat) (view h o.toNat) size n).2 K) :
    post [i, o, length, size] h [] K :=
  ⟨rfl, fun A D => by rw [uniform_run D, ← e]; rw [← e] at w; exact w⟩

end UniformLine

/-! ## `uniform_filter1d`, 16 lines -/

namespace UniformGroup

open UniformLine (sum run)

/-- `16*length` results from `16*(size + length - 1)` numbers. The arrays do not meet. -/
def pre : List W64 → Heap → Prop
  | [i, o, length, size], h => 0 < length.toNat ∧
      h.Array 8 i.toNat (16*(size.toNat + length.toNat - 1)) false ∧
      h.Array 8 o.toNat (16*length.toNat) true ∧
      Apart i.toNat (8*(16*(size.toNat + length.toNat - 1))) o.toNat (8*(16*length.toNat))
  | _, _ => False

/-- The numbers that `LineBatch.uniformGroup` makes are in the array, and nothing else has
changed. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [i, o, length, size], h, vs, K => vs = [] ∧ ∀ A, Doubles A →
      Out h o.toNat (16*length.toNat) (LineBatch.uniformGroup A 16 size.toNat length.toNat
        (view h i.toNat) (view h o.toNat)) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- The sum of line `k` after `n` more results. -/
def tmp (v o : LineBatch.Mem W64) (size : W64) (n k : Nat) : W64 :=
  (run (LineBatch.lane 16 v k) (LineBatch.lane 16 o k) size n).1

/-- The array after `n` more results. -/
def mem (v o : LineBatch.Mem W64) (size : W64) (n : Nat) : LineBatch.Mem W64 := fun e =>
  (run (LineBatch.lane 16 v (e % 16).toNat) (LineBatch.lane 16 o (e % 16).toNat) size n).2 (e / 16)

theorem group {A : LineBatch.Steps W64} (D : Doubles A) (v o : LineBatch.Mem W64) (size : W64)
    (length i : Nat) : LineBatch.uniformGroup A 16 size.toNat length v o i =
      mem v o size (length - 1) i := by
  have k : ((i : Int) % 16).toNat < 16 := by omega
  have e := congrFun (LineBatch.uniform_lane A k size.toNat length v o) (i / 16)
  rw [UniformLine.uniform_run D] at e
  unfold mem
  rw [← e]
  unfold LineBatch.lane
  exact congrArg _ (by omega)

/-- The first row. -/
theorem mem_zero (v o : LineBatch.Mem W64) (size : W64) : (∀ k < 16, mem v o size 0 (0 + k : Nat) =
      ddiv (sum (LineBatch.lane 16 v k) size.toNat) (i64d size)) ∧
    ∀ i : Nat, i < 0 ∨ 0 + 16 ≤ i → mem v o size 0 i = o i := by
  refine ⟨fun k lt => ?_, fun i c => ?_⟩
  · unfold mem
    rw [show (((0 + k : Nat) : Int) % 16).toNat = k by omega, UniformLine.run_zero,
      show ((0 + k : Nat) : Int) / 16 = 0 by omega]
    dsimp only
    rw [LineBatch.set_same]
  · unfold mem
    rw [UniformLine.run_zero]
    dsimp only
    rw [LineBatch.set_other (by omega)]
    unfold LineBatch.lane
    exact congrArg _ (by omega)

/-- What the first row gets. -/
def mean0 (v : LineBatch.Mem W64) (size : W64) (n k : Nat) : W64 :=
  ddiv (sum (LineBatch.lane 16 v k) n) ((Un.i2d 64).eval size)

theorem first_row {h K : Heap} {p N : Nat} {v o : LineBatch.Mem W64} {size : W64} {n : Nat}
  {D : List Nat}
    (e : n = size.toNat) (r : Row h p N o 0 (mean0 v size n) D K)
    (all : (List.range 16).all (D.contains ·) = true := by decide)
    (le : D.all (Nat.blt · 16) = true := by decide) : Out h p N (mem v o size 0) K :=
  r.out all le (fun k lt => by rw [(mem_zero v o size).1 k lt, mean0, i2d64_eq, e])
    (mem_zero v o size).2

/-- Another row. -/
theorem mem_succ (v o : LineBatch.Mem W64) (size : W64) (n : Nat) :
    (∀ k < 16, mem v o size (n+1) (16*(n+1) + k : Nat) =
      ddiv (tmp v o size (n+1) k) (i64d size)) ∧
    ∀ i : Nat, i < 16*(n+1) ∨ 16*(n+1) + 16 ≤ i → mem v o size (n+1) i = mem v o size n i := by
  refine ⟨fun k lt => ?_, fun i c => ?_⟩
  · unfold mem tmp
    rw [show (((16*(n+1) + k : Nat) : Int) % 16).toNat = k by omega, UniformLine.run_succ,
      show ((16*(n+1) + k : Nat) : Int) / 16 = n + 1 by omega]
    exact LineBatch.set_same ..
  · unfold mem
    rw [UniformLine.run_succ]
    dsimp only
    exact LineBatch.set_other (by omega) ..

/-- The sums behind the first loop. -/
theorem tmp_all {v o : LineBatch.Mem W64} {size : W64} {n : Nat} {l : List Nat}
    (e : n = size.toNat) :
    l.map (fun k => sum (LineBatch.lane 16 v k) n) = l.map (tmp v o size 0) := by subst e; rfl

theorem tmp_succ (v o : LineBatch.Mem W64) (size : W64) (n k : Nat) : tmp v o size (n+1) k =
    dadd (tmp v o size n k) (dsub (v ((size.toNat + n : Int) * 16 + k)) (v ((n : Int) * 16 + k))) :=
  rfl

/-- What the row behind `n` more results gets. -/
def meanNext (v o : LineBatch.Mem W64) (size : W64) (n k : Nat) : W64 :=
  ddiv (dadd (tmp v o size n k) (dsub (v (((size.toNat + n : Nat) : Int) * 16 + (k : Nat)))
    (v ((n : Int) * 16 + (k : Nat))))) (i64d size)

theorem next_row {h K : Heap} {p N : Nat} {v o : LineBatch.Mem W64} {size : W64} {n : Nat}
    {D : List Nat} (r : Row h p N (mem v o size n) (16*(n+1)) (meanNext v o size n) D K)
    (all : (List.range 16).all (D.contains ·) = true := by decide)
    (le : D.all (Nat.blt · 16) = true := by decide) : Out h p N (mem v o size (n+1)) K :=
  r.out all le (fun k lt => (mem_succ v o size n).1 k lt) (mem_succ v o size n).2

/-- At the first loop: `n` rows are added. The sums `s` are those of the lines `l`. -/
def Sum (h : Heap) (i size : W64) (n : Nat) (l : List Nat) (s : List W64) (K : Heap) : Prop :=
  K = h ∧ n < size.toNat ∧ s = l.map fun k => sum (LineBatch.lane 16 (view h i.toNat) k) n

/-- At the second loop: `n` rows are there after the first one. -/
def Run (h : Heap) (i o length size : W64) (n : Nat) (l : List Nat) (s : List W64) (q : W64)
    (K : Heap) : Prop :=
  n + 1 < length.toNat ∧ s = l.map (tmp (view h i.toNat) (view h o.toNat) size n) ∧
    q = i64d size ∧
    Out h o.toNat (16*length.toNat) (mem (view h i.toNat) (view h o.toNat) size n) K

theorem Run.done {h K : Heap} {i o length size : W64} {n : Nat} (e : n + 1 = length.toNat)
    (w : Out h o.toNat (16*length.toNat) (mem (view h i.toNat) (view h o.toNat) size n) K) :
    post [i, o, length, size] h [] K :=
  ⟨rfl, fun A D => w.congr fun j _ => by rw [group D, ← e]; rfl⟩

/-- **Line `k` of a group is the line that the function for one line makes**, if both read the same
numbers. A NaN counts as any other one. `LineBatch.batch_eq` asks the two pieces of code for equal
words, so this says it up to which NaN. -/
theorem same {i o i' o' length size : W64} {h K h' K' : Heap} {k : Nat} (hk : k < 16)
    (l0 : 0 < length.toNat) (g : post [i, o, length, size] h [] K)
    (l : UniformLine.post [i', o', length, size] h' [] K')
    (e : ∀ j : Nat, j < size.toNat + length.toNat - 1 →
      view h' i'.toNat j = view h i.toNat ((j : Int) * 16 + k)) {n : Nat} (hn : n < length.toNat) :
    Like (view K o.toNat (16*n + k : Nat)) (view K' o'.toNat n) := by
  have a := (g.2 _ steps_doubles).like (16*n + k) (by omega)
  have b := (l.2 _ steps_doubles).like n hn
  have c := congrFun (LineBatch.uniform_lane steps hk size.toNat length.toNat (view h i.toNat)
    (view h o.toNat)) n
  have d := LineBatch.uniformLine_congr steps l0 (view h' o'.toNat)
    (LineBatch.lane 16 (view h o.toNat) k) (iline := view h' i'.toNat)
    (iline' := LineBatch.lane 16 (view h i.toNat) k) (size := size.toNat)
    (fun j j0 j1 => by
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le j0
      exact e j (by omega)) (i := n) (by omega) (by omega)
  rw [d, ← c] at b
  unfold LineBatch.lane at b
  rw [show ((16*n + k : Nat) : Int) = (n : Int) * (16 : Nat) + k by omega] at a ⊢
  exact a.trans b.symm

end UniformGroup

end AsIf.Machine.Lines
