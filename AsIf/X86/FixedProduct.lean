import AsIf.X86.FixedPanel

/-!
Composition of fixed-pitch calls in shared memory. An accepted image,
matching pitch and caller checks suffice for every positive panel
height and any permutation of the reference calls.
-/

namespace AsIf.X86.Dot.Fixed.Product

open Panel (Shape Tile Index grid cell Frame ideal address limit Shared Rows Agree)

def enter (s : State) (d : Shape) (a : Layout) (t : Tile) (m : Memory) : State :=
  let x := BitVec.ofNat 64 (baseA s (rowBase a t))
  let y := BitVec.ofNat 64 (baseB s (colBase d a t))
  { s with toCore := { (s.write rdi x).write rsi y with mem := m } }

def slot (d : Shape) (a : Layout) (t : Tile) (l : Nat) :=
  address d (dest d a t l).1 (dest d a t l).2

def save (d : Shape) (a : Layout) (t : Tile) (z : Vec) (m : Memory) (ls : List Nat) :=
  ls.foldl (fun mem l => storeLE mem (slot d a t l) (z l).toNat 4) m

inductive Exec (s : State) (d : Shape) (a : Layout) (code : Code) :
    List Tile → Memory → Memory → Prop
  | done {m} : Exec s d a code [] m m
  | call {t ts m u out} :
    Run x86 (permissions a (enter s d a t m)) code 0 (enter s d a t m) u →
    Exec s d a code ts (save d a t (u.z 0) u.mem (lanes d a t)) out →
    Exec s d a code (t :: ts) m out

variable {s : State} {d : Shape} {a : Layout} {t : Tile} {m out : Memory}
  {g : Program} {code : Code} {p l : Nat}

theorem Exec.unique {ts : List Tile} {other : Memory}
    (u : Exec s d a code ts m out) (v : Exec s d a code ts m other) : out = other := by
  induction u with
  | done => cases v; rfl
  | call run _ ih =>
    cases v with
    | call run' rest =>
      cases run.unique run'
      exact ih rest

private theorem bounds (h : Panel.Args d s a.m a.n) (v : Valid d a t) :
    baseA s (rowBase a t) + 2*count s*a.m ≤ baseA s d.m ∧
    baseB s (colBase d a t) + 2*count s*a.n ≤ baseB s d.n := by
  obtain ⟨rows, cols⟩ := fit h.cols v
  have le := Nat.mul_le_mul_left (2*count s) rows
  have ri := Nat.mul_le_mul_left (2*count s) cols
  rw [Nat.mul_add] at le ri
  unfold baseA baseB
  omega

theorem pointers (h : Panel.Args d s a.m a.n) (v : Valid d a t) (m : Memory) :
    ((enter s d a t m).reg rdi).toNat = baseA s (rowBase a t) ∧
    ((enter s d a t m).reg rsi).toNat = baseB s (colBase d a t) := by
  have := bounds h v
  have := h.leftEnd
  have := h.rightEnd
  change (BitVec.ofNat 64 (baseA s (rowBase a t))).toNat = _ ∧
    (BitVec.ofNat 64 (baseB s (colBase d a t))).toNat = _
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem call_args (h : Panel.Args d s a.m a.n) (pitch : count s = a.k)
    (v : Valid d a t) (m : Memory) : Args a (enter s d a t m) := by
  obtain ⟨u,w⟩ := bounds h v
  obtain ⟨x,y⟩ := pointers h v m
  refine ⟨pitch, ?_, ?_, h.slotEnd, h.gradual⟩
  · rw [← pitch, x]; exact Nat.lt_of_le_of_lt u h.leftEnd
  · rw [← pitch, y]; exact Nat.lt_of_le_of_lt w h.rightEnd

theorem load_bound (h : Panel.Args d s a.m a.n) (pitch : count s = a.k)
    (v : Valid d a t) (m : Memory) {b k : Nat}
    (allowed : (permissions a (enter s d a t m)).read b k) :
    ((s.reg rdi).toNat ≤ b ∧ b+k ≤ baseA s d.m) ∨
    ((s.reg rsi).toNat ≤ b ∧ b+k ≤ baseB s d.n) := by
  obtain ⟨x,y⟩ := pointers h v m
  have := bounds h v
  simp only [permissions, x, y, ← pitch] at allowed
  unfold baseA baseB at *
  omega

theorem store_bound (h : Panel.Args d s a.m a.n) (ok : a.Valid) (v : Valid d a t)
    (hl : l ∈ lanes d a t) :
    d.dst ≤ slot d a t l ∧ slot d a t l+4 ≤ limit d ∧ slot d a t l+4 < 2^64 := by
  have ⟨hi,hj,_⟩ := inverse ok h.cols v hl
  have ⟨a,b⟩ := Panel.bounded hi hj
  exact ⟨a,b,Nat.lt_of_le_of_lt b h.outEnd⟩

private theorem value (h : Panel.Args d s a.m a.n) (ok : a.Valid) (pitch : count s = a.k)
    (fr : Frame s d m) (v : Valid d a t) (hl : l ∈ lanes d a t) :
    row x86 (left (enter s d a t m) a l) (right (enter s d a t m) a l) (a.k/64) =
    cell x86 s d (dest d a t l).1 (dest d a t l).2 := by
  have ⟨hi,hj,_⟩ := inverse ok h.cols v hl
  have ⟨x,y⟩ := pointers h v m
  have size : a.k/64 = d.steps := by have := h.size; omega
  have eq : count (enter s d a t m) = count s := rfl
  rw [size, left, right, baseA, baseB, eq, x, y, baseA, baseB, Nat.add_assoc, Nat.add_assoc,
    ← Nat.mul_add, ← Nat.mul_add, cell]
  exact row_congr x86 (Panel.inputs h fr _ _ h.left hi) (Panel.inputs h fr _ _ h.right hj)

private theorem stores (h : Panel.Args d s a.m a.n) (cert : Image a code g)
    (pitch : count s = a.k) (fr : Frame s d m) (v : Valid d a t)
    {u : State} (post : Post a (enter s d a t m) u) :
    save d a t (u.z 0) u.mem (lanes d a t) = ideal x86 s d m (cells d a t) := by
  have mem : u.mem = m := post.mem
  rw [mem, cells]
  suffices ∀ (ls : List Nat) (mem : Memory), (∀ l ∈ ls, l ∈ lanes d a t) →
      save d a t (u.z 0) mem ls = ideal x86 s d mem (ls.map (dest d a t)) from
    this _ _ (fun _ e => e)
  intro ls mem valid
  induction ls generalizing mem with
  | nil => rfl
  | cons l ls ih =>
    have hl := valid l (by simp)
    simp only [save, ideal, List.foldl_cons, List.map_cons]
    rw [post.result l (List.mem_range.mp (List.mem_filter.mp hl).1),
      value h cert.shape pitch fr v hl]
    exact ih _ (fun x hx => valid x (by simp [hx]))

private theorem traverse (h : Panel.Args d s a.m a.n) (cert : Image a code g)
    (pitch : count s = a.k) (fr : Frame s d m) (ts : List Tile)
    (valid : ∀ t ∈ ts, Valid d a t) :
    Exec s d a code ts m (ideal x86 s d m (ts.flatMap (cells d a))) := by
  induction ts generalizing m with
  | nil => exact .done
  | cons t ts ih =>
    have v := valid t (by simp)
    obtain ⟨u, run, post⟩ := cert.correct (call_args h pitch v m)
    refine .call run ?_
    rw [stores h cert pitch fr v post, List.flatMap_cons, ideal, ideal, List.foldl_append]
    refine ih ?_ (fun y hy => valid y (by simp [hy]))
    refine Panel.ideal_frame ?_ fr
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
    have b := inverse cert.shape h.cols v hl
    exact ⟨b.1,b.2.1⟩

/-- For every positive panel height the execution leaves the same final
memory, including all bytes outside the destination. -/
theorem correct (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (hp : 0 < p) :
    Exec s d a code (schedule d a p) s.mem (ideal x86 s d s.mem (grid d)) := by
  have perm := calls_grid hp cert.shape h.rows h.cols
  have v := fun x hx => (Panel.in_grid d x).mp (perm.mem_iff.mp hx)
  rw [← Panel.reorder _ _ _ v perm]
  exact traverse h cert pitch (fun _ _ => rfl) _
    (fun _ ht => (scheduled hp (inputs_pos cert.shape).2).mp ht)

theorem result (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (hp : 0 < p)
    (run : Exec s d a code (schedule d a p) s.mem out) : Panel.Post x86 s d out := by
  rw [run.unique (correct cert h pitch hp)]
  exact Panel.ideal_post x86 s d

/-- Comparing two independent traversals. The only permitted difference
in memory is ggml's eight-byte saved RBP. -/
theorem matched (cert : Image a code g) {ggml : Code} (lib : Library.Image ggml)
    (h : Shared d s a.m a.n) (pitch : count s = a.k) (hp : 0 < p)
    {xs : List Index} (order : xs.Perm (grid d)) :
    ∃ out ref, Exec s d a code (schedule d a p) s.mem out ∧
      Rows x86 s d ggml xs s.mem ref ∧ Panel.Post x86 s d out ∧ Agree s out ref ∧
      ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) = readD ref (address d i j) := by
  obtain ⟨ref, rows, same⟩ := Panel.any_order lib h order x86
  exact ⟨_, ref, correct cert h.toArgs pitch hp, rows, Panel.ideal_post x86 s d, same,
    fun _ hi _ hj => same.read h hi hj⟩

end AsIf.X86.Dot.Fixed.Product
