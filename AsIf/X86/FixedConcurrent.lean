import AsIf.X86.FixedWorkers

/-!
Combine independently executed tile functions, allowing their callers
to interleave even the individual output words. Each tile has its own
register and memory snapshot. Only the addressed input bytes must agree
with the initial memory. An arbitrary return slot is allowed for each
tile, disjoint from the destination. The callee itself only reads.
-/

namespace AsIf.X86.Dot.Fixed.Product.Workers

open Panel (Shape Tile Index grid address limit cell ideal Frame Outside)

def Input (d : Shape) (s : State) (b : Nat) :=
  ((s.reg rdi).toNat ≤ b ∧ b < baseA s d.m) ∨
  ((s.reg rsi).toNat ≤ b ∧ b < baseB s d.n)

structure Snapshot (d : Shape) (a : Layout) (s w : State) : Prop where
  args : Panel.Args d w a.m a.n
  left : w.reg rdi = s.reg rdi
  right : w.reg rsi = s.reg rsi
  data : ∀ b, Input d s b → w.mem b = s.mem b

def start (d : Shape) (a : Layout) (t : Tile) (w : State) :=
  enter w d a t w.mem

def Finish (d : Shape) (a : Layout) (code : Code) (snap result : Tile → State)
    (ts : List Tile) : Prop :=
  ∀ t ∈ ts,
    let w := start d a t (snap t)
    Run x86 (permissions a w) code 0 w (result t)

def commit (d : Shape) (a : Layout) (result : Tile → State) (m : Memory) (op : Store) :=
  storeLE m (slot d a op.1 op.2) ((result op.1).z 0 op.2).toNat 4

def drain (d : Shape) (a : Layout) (result : Tile → State) (m : Memory) (xs : List Store) :=
  xs.foldl (commit d a result) m

variable {d : Shape} {a : Layout} {s w : State} {p n : Nat} {t : Tile}
  {code : Code} {g : Program} {snap result : Tile → State} {m : Memory}

theorem separate (h : Panel.Args d s a.m a.n) {b : Nat} (hb : Input d s b) :
    Outside d b := by
  have := h.left
  have := h.right
  unfold Outside
  unfold Input at hb
  omega

theorem Snapshot.of_frame (h : Panel.Args d s a.m a.n) (fr : Frame s d m) :
  Snapshot d a s { s with toCore := { s.toCore with mem := m } } :=
  ⟨⟨h.positive, h.rows, h.cols, h.size, h.nonempty, h.leftEnd, h.rightEnd,
    h.outEnd, h.slotEnd, h.left, h.right, h.stack, h.gradual⟩,
   rfl, rfl, fun b hb => fr b (separate h hb)⟩

theorem Snapshot.initial (h : Panel.Args d s a.m a.n) : Snapshot d a s s :=
  ⟨h, rfl, rfl, fun _ _ => rfl⟩

theorem Snapshot.read (h : Panel.Args d s a.m a.n) (pitch : count s = a.k)
    (r : Snapshot d a s w)
    (v : Valid d a t) {b k i : Nat}
    (access : (permissions a (start d a t w)).read b k) (lo : b ≤ i) (hi : i < b+k) :
    Input d s i ∧ w.mem i = s.mem i ∧ Outside d i := by
  have e := load_bound r.args (r.args.size.trans (h.size.symm.trans pitch)) v w.mem access
  have count_eq := r.args.size.trans h.size.symm
  simp only [baseA, baseB, r.left, r.right, count_eq] at e
  have inp : Input d s i := by unfold Input baseA baseB; omega
  exact ⟨inp, r.data i inp, separate h inp⟩

theorem Snapshot.cell (h : Panel.Args d s a.m a.n) (r : Snapshot d a s w)
    {i j : Nat} (hi : i < d.m) (hj : j < d.n) :
    cell x86 w d i j = cell x86 s d i j := by
  have e := r.args.size.trans h.size.symm
  have size := h.size
  have left := Nat.mul_le_mul_left (2*count s) (show i+1 ≤ d.m from hi)
  have right := Nat.mul_le_mul_left (2*count s) (show j+1 ≤ d.n from hj)
  rw [Nat.mul_succ] at left right
  simp only [Panel.cell, baseA, baseB, r.left, r.right, e]
  apply row_congr x86 <;> intro l hl <;> unfold source readD <;>
    apply congrArg (BitVec.ofNat 32) <;> apply readLE_agree <;>
    intro b low high <;> apply r.data <;> unfold Input baseA baseB <;> omega

variable {ts : List Tile} {xs : List Store}

theorem complete (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (ready : ∀ t ∈ ts, Snapshot d a s (snap t))
    (valid : ∀ t ∈ ts, Valid d a t) :
    ∃ result, Finish d a code snap result ts := by
  have exists_state (t : Tile) :
      ∃ u, t ∈ ts →
        let w := start d a t (snap t)
        Run x86 (permissions a w) code 0 w u := by
    by_cases ht : t ∈ ts
    · have hw := (ready t ht).args
      have size := hw.size.trans (h.size.symm.trans pitch)
      obtain ⟨u, run, _⟩ := cert.correct (call_args hw size (valid t ht) (snap t).mem)
      exact ⟨u, fun _ => run⟩
    · exact ⟨s, fun yes => False.elim (ht yes)⟩
  exact Classical.axiomOfChoice exists_state

theorem returned (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (r : Snapshot d a s (snap t))
    (done : Finish d a code snap result ts) (ht : t ∈ ts) (v : Valid d a t) :
    Post a (start d a t (snap t)) (result t) ∧
    ∀ l ∈ lanes d a t, (result t).z 0 l =
      cell x86 s d (dest d a t l).1 (dest d a t l).2 := by
  have size := r.args.size.trans (h.size.symm.trans pitch)
  have post := cert.result (call_args r.args size v (snap t).mem) (done t ht)
  refine ⟨post, ?_⟩
  intro l hl
  have b := inverse cert.shape h.cols v hl
  rw [post.result l (List.mem_range.mp (List.mem_filter.mp hl).1),
      value r.args cert.shape size (fun _ _ => rfl) v hl, r.cell h b.1 b.2.1]

theorem store_order (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (ready : ∀ t ∈ ts, Snapshot d a s (snap t))
    (valid : ∀ t ∈ ts, Valid d a t) (done : Finish d a code snap result ts)
    (allowed : ∀ x ∈ xs, x ∈ writes d a ts) (m : Memory) :
    drain d a result m xs = ideal x86 s d m (xs.map (index d a)) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨t,l⟩
    have ⟨ht, hl⟩ := writes_iff.mp (allowed (t,l) (by simp))
    have eq := (returned cert h pitch (ready t ht) done ht (valid t ht)).2 l hl
    simp only [drain, List.foldl_cons, List.map_cons, commit, eq]
    exact ih (fun x hx => allowed x (by simp [hx])) _

/-- This does not depend on the *values* stored, so it can be used
before showing that any of the concurrent computations are correct. -/
theorem prefix_frame (ok : a.Valid) (h : Panel.Args d s a.m a.n)
    (valid : ∀ t ∈ ts, Valid d a t) (allowed : ∀ x ∈ xs, x ∈ writes d a ts)
    (result : Tile → State) (fr : Frame w d m) :
    Frame w d (drain d a result m xs) := by
  induction xs generalizing m with
  | nil => exact fr
  | cons x xs ih =>
    obtain ⟨t, l⟩ := x
    apply ih (fun y hy => allowed _ (by simp [hy]))
    have ⟨ht, hl⟩ := writes_iff.mp (allowed (t,l) (by simp))
    have := store_bound h ok (valid t ht) hl
    intro b hb
    rw [commit, storeLE_frame _ _ _ _ _ (by dsimp; unfold Outside at hb; omega)]
    exact fr b hb

theorem team_valid (hp : 0 < p) (ok : a.Valid) (d : Shape) (n : Nat) :
    ∀ t ∈ team d a p n, Valid d a t := by
  intro t ht
  obtain ⟨_, hj, hw⟩ := List.mem_flatMap.mp ht
  exact valid hp ok (List.mem_range.mp hj) hw

/-- The choice of return registers comes from actual decoded runs.
Every order of every output word gives the same byte memory, for any
independent choice of input-preserving snapshots. -/
theorem result_eq (cert : Image a code g) (h : Panel.Args d s a.m a.n)
    (pitch : count s = a.k) (hp : 0 < p) (hn : 0 < n)
    (ready : ∀ t ∈ team d a p n, Snapshot d a s (snap t))
    (done : Finish d a code snap result (team d a p n))
    (order : xs.Perm (writes d a (team d a p n))) :
    drain d a result s.mem xs = ideal x86 s d s.mem (grid d) := by
  rw [store_order cert h pitch ready (team_valid hp cert.shape _ _) done
        (fun _ hx => order.mem_iff.mp hx)]
  have perm := covered hp hn cert.shape h.rows h.cols order
  exact Panel.reorder _ _ _ (fun x hx => (Panel.in_grid _ _).mp (perm.mem_iff.mp hx)) perm

theorem matched (cert : Image a code g) {ggml : Code} (lib : Library.Image ggml)
    (h : Panel.Shared d s a.m a.n) (pitch : count s = a.k) (hp : 0 < p) (hn : 0 < n)
    (ready : ∀ t ∈ team d a p n, Snapshot d a s (snap t))
    {ys : List Index} (order : ys.Perm (grid d)) :
    ∃ result ref,
      Finish d a code snap result (team d a p n) ∧ Panel.Rows x86 s d ggml ys s.mem ref ∧
      ∀ xs, xs.Perm (writes d a (team d a p n)) →
        let out := drain d a result s.mem xs
        Panel.Post x86 s d out ∧ Panel.Agree s out ref ∧
        ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) = readD ref (address d i j) := by
  obtain ⟨u, done⟩ := complete cert h.toArgs pitch ready (team_valid hp cert.shape d n)
  obtain ⟨ref, rows, same⟩ := Panel.any_order lib h order x86
  refine ⟨u, ref, done, rows, ?_⟩
  intro xs perm
  dsimp only
  rw [result_eq cert h.toArgs pitch hp hn ready done perm]
  exact ⟨Panel.ideal_post _ _ _, same, fun _ hi _ hj => same.read h hi hj⟩

end AsIf.X86.Dot.Fixed.Product.Workers
