import AsIf.X86.DotPanel
import AsIf.X86.DotNarrow

/-!
Compose the decoded tile with the panel schedule and its stores. The
caller supplies a register template and the return slot for each call.
Only the two input pointers and the shared memory change between call
entries. The caller itself is a model of the loops, not decoded C code.
-/

namespace AsIf.X86.Dot.Panel

structure Args (d : Shape) (s : State) (r : Nat := 4) (c : Nat := 2) : Prop where
  positive : 0 < d.m
  rows : d.m % r = 0
  cols : c ≤ d.n
  size : count s = 64*d.steps
  nonempty : 0 < d.steps
  leftEnd : baseA s d.m < 2^64
  rightEnd : baseB s d.n < 2^64
  outEnd : limit d < 2^64
  slotEnd : (s.reg rsp).toNat + 8 < 2^64
  left : baseA s d.m ≤ d.dst ∨ limit d ≤ (s.reg rdi).toNat
  right : baseB s d.n ≤ d.dst ∨ limit d ≤ (s.reg rsi).toNat
  stack : (s.reg rsp).toNat + 8 ≤ d.dst ∨ limit d ≤ (s.reg rsp).toNat
  /-- DAZ and FTZ are clear. The rounding control may have any value. -/
  gradual : s.mxcsr &&& 0x8040 = 0

def enter (s : State) (d : Shape) (t : Tile) (m : Memory) : State :=
  let a := BitVec.ofNat 64 (baseA s t.i)
  let b := BitVec.ofNat 64 (baseB s (start d t))
  { s with toCore := { (s.write rdi a).write rsi b with mem := m } }

def cell (f : Arithmetic) (s : State) (d : Shape) (i j : Nat) :=
  row f (source s.mem (baseA s i)) (source s.mem (baseB s j)) d.steps

def Frame (s : State) (d : Shape) (m : Memory) :=
  ∀ a, Outside d a → m a = s.mem a

structure Post (f : Arithmetic) (s : State) (d : Shape) (out : Memory) : Prop where
  result : ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) = cell f s d i j
  frame : Frame s d out

inductive Exec (f : Arithmetic) (s : State) (d : Shape) (code : Code) :
    List Tile → Memory → Memory → Prop
  | done {m} : Exec f s d code [] m m
  | call {t ts m u out} :
    Run f (permissions (enter s d t m)) code 0 (enter s d t m) u →
    Exec f s d code ts (save d t (u.z 0) u.mem (lanes d t)) out →
    Exec f s d code (t :: ts) m out

variable {f : Arithmetic} {s : State} {d : Shape} {t : Tile} {code : Code}
  {suffix : List Op} {m out : Memory} {i j : Nat}

theorem Exec.unique {xs : List Tile} {other : Memory}
    (a : Exec f s d code xs m out) (b : Exec f s d code xs m other) : out = other := by
  induction a with
  | done => cases b; rfl
  | call run _ ih =>
    cases b with
    | call run' rest =>
      cases run.unique run'
      exact ih rest

private theorem bounds (h : Args d s) (v : Valid d t) :
    baseA s t.i + 8*count s ≤ baseA s d.m ∧
    baseB s (start d t) + 4*count s ≤ baseB s d.n := by
  have left := Nat.mul_le_mul_left (2*count s) v.2.1
  have right := Nat.mul_le_mul_left (2*count s) (cols_fit h.cols t)
  rw [Nat.mul_add] at left right
  unfold baseA baseB
  omega

private theorem pointers (h : Args d s) (v : Valid d t) (m : Memory) :
    ((enter s d t m).reg rdi).toNat = baseA s t.i ∧
    ((enter s d t m).reg rsi).toNat = baseB s (start d t) := by
  have := bounds h v
  have := h.leftEnd
  have := h.rightEnd
  change (BitVec.ofNat 64 (baseA s t.i)).toNat = _ ∧
    (BitVec.ofNat 64 (baseB s (start d t))).toNat = _
  simp only [BitVec.toNat_ofNat]
  exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem call_args (h : Args d s) (v : Valid d t) (m : Memory) :
    Dot.Args (enter s d t m) d.steps := by
  have eq : count (enter s d t m) = count s := rfl
  have ⟨a,b⟩ := pointers h v m
  have ⟨l,r⟩ := bounds h v
  refine ⟨h.size, h.nonempty, ?_, ?_, h.slotEnd, h.gradual⟩
  · rw [a,eq]; exact Nat.lt_of_le_of_lt l h.leftEnd
  · rw [b,eq]; exact Nat.lt_of_le_of_lt r h.rightEnd

/-- Every permitted tile load fits one of the two full matrix buffers. -/
theorem load_bound (h : Args d s) (v : Valid d t) (m : Memory) {a k : Nat}
    (allowed : (permissions (enter s d t m)).read a k) :
    ((s.reg rdi).toNat ≤ a ∧ a+k ≤ baseA s d.m) ∨
    ((s.reg rsi).toNat ≤ a ∧ a+k ≤ baseB s d.n) := by
  have eq : count (enter s d t m) = count s := rfl
  have ⟨l,r⟩ := bounds h v
  have ⟨x,y⟩ := pointers h v m
  simp only [permissions, x, y, eq] at allowed
  unfold baseA baseB at *
  omega

theorem output_bound (h : Args d s) (v : Valid d t) {l : Nat} (hl : l ∈ lanes d t) :
    d.dst ≤ slot d t l ∧ slot d t l + 4 ≤ limit d ∧ slot d t l + 4 < 2^64 := by
  have ⟨a,b⟩ := store_bound v h.cols hl
  exact ⟨a,b,Nat.lt_of_le_of_lt b h.outEnd⟩

theorem stack_same {r c : Nat} (h : Args d s r c) (fr : Frame s d m) :
    readLE m (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
  apply readLE_agree
  intro a lo hi
  have := h.stack
  exact fr a (by unfold Outside; omega)

theorem inputs {r c : Nat} (h : Args d s r c) (fr : Frame s d m) (a rows : Nat)
    (disjoint : a + 2*count s*rows ≤ d.dst ∨ limit d ≤ a) (hi : i < rows) :
    ∀ l, l < 32*d.steps →
      source m (a + 2*count s*i) l = source s.mem (a + 2*count s*i) l := by
  have := Nat.mul_le_mul_left (2*count s) (show i+1 ≤ rows from hi)
  rw [Nat.mul_succ] at this
  have := h.size
  intro l hl
  unfold source readD
  apply congrArg (BitVec.ofNat 32)
  apply readLE_agree
  intro b lo up
  exact fr b (by unfold Outside; omega)

theorem value (h : Args d s) (v : Valid d t) (fr : Frame s d m)
    (hi : i < d.m) (hj : j < d.n) (w : Writes d t i j) :
    output f (enter s d t m) d.steps (lane d t i j) = cell f s d i j := by
  have ⟨a,b⟩ := pointers h v m
  have eq : count (enter s d t m) = count s := rfl
  let l := lane d t i j
  have x : baseA (enter s d t m) (l%4) = baseA s i := by
    have : t.i + l%4 = i := by unfold Writes at w; unfold l lane; omega
    rw [baseA, a, eq, baseA, Nat.add_assoc, ← Nat.mul_add, this]
    rfl
  have y : baseB (enter s d t m) (l/4) = baseB s j := by
    have : start d t + l/4 = j := by unfold Writes at w; unfold l lane; omega
    rw [baseB, b, eq, baseB, Nat.add_assoc, ← Nat.mul_add, this]
    rfl
  rw [output, x, y]
  exact row_congr f (inputs h fr _ _ h.left hi) (inputs h fr _ _ h.right hj)

private theorem traverse (cert : TileImage f code suffix) (h : Args d s)
    (xs : List Tile) (valid : ∀ t ∈ xs, Valid d t) (fr : Frame s d m) :
    ∃ out, Exec f s d code xs m out ∧ Frame s d out ∧
      ∀ i, i < d.m → ∀ j, j < d.n → readD out (address d i j) =
        if owner i j ∈ xs then cell f s d i j else readD m (address d i j) := by
  induction xs generalizing m with
  | nil => exact ⟨m, .done, fr, by simp⟩
  | cons t ts ih =>
    have v := valid t (by simp)
    obtain ⟨u, run, _, mem, result, _⟩ := cert.correct (call_args h v m)
    change u.mem = m at mem
    have next : Frame s d (save d t (u.z 0) u.mem (lanes d t)) := by
      intro a ha
      rw [frame v h.cols _ _ a ha, mem]
      exact fr a ha
    obtain ⟨out, rest, keep, cells⟩ := ih (fun x hx => valid x (by simp [hx])) next
    refine ⟨out, .call run rest, keep, ?_⟩
    intro i hi j hj
    rw [cells i hi j hj, read v h.cols _ _ hi hj, mem]
    by_cases covered : owner i j ∈ ts
    · simp [covered]
    by_cases eq : t = owner i j
    · have w := (writes_iff h.cols v hj).mpr eq
      have lt := List.mem_range.mp (List.mem_filter.mp (lane_fit w).1).1
      rw [ite_eq_right covered, ite_eq_left eq, result _ lt, value h v fr hi hj w,
        ite_eq_left (List.mem_cons.mpr (.inl eq.symm))]
    · simp [covered, eq, Ne.symm eq]

/-- Every scheduled call returns, all `m*n` words have the original
two-chain dot value, and no other byte has changed. -/
theorem correct (cert : TileImage f code suffix) (h : Args d s) :
    ∃ out, Exec f s d code (schedule d) s.mem out ∧ Post f s d out := by
  obtain ⟨out, run, keep, cells⟩ := traverse cert h (schedule d)
    (fun _ ht => scheduled.mp ht) (m := s.mem) (fun _ _ => rfl)
  refine ⟨out, run, ?_, keep⟩
  intro i hi j hj
  rw [cells i hi j hj, ite_eq_left (owner_mem h.rows hi hj)]

theorem result (cert : TileImage f code suffix) (h : Args d s)
    (run : Exec f s d code (schedule d) s.mem out) : Post f s d out := by
  obtain ⟨_, other, post⟩ := correct cert h
  rw [run.unique other]
  exact post

/-- Both executions can share the exact same memory at every call
boundary. The tile's other caller-saved registers are unobserved. -/
theorem change_image {code' : Code} {suffix' : List Op}
    (cert : TileImage f code suffix) (other : TileImage f code' suffix')
    (h : Args d s) {xs : List Tile} (valid : ∀ t ∈ xs, Valid d t)
    (run : Exec f s d code xs m out) : Exec f s d code' xs m out := by
  induction run with
  | done => exact .done
  | @call t ts m u out run _ ih =>
    have args := call_args h (valid t (by simp)) m
    obtain ⟨w, one, _, oldMem, old, _⟩ := cert.correct args
    cases run.unique one
    obtain ⟨v, two, _, newMem, new, _⟩ := other.correct args
    refine .call two ?_
    have eq : save d t (v.z 0) v.mem (lanes d t) =
        save d t (u.z 0) u.mem (lanes d t) := by
      rw [oldMem, newMem]
      apply save_congr
      intro l hl
      have lt := List.mem_range.mp (List.mem_filter.mp hl).1
      rw [old l lt, new l lt]
    rw [eq]
    exact ih (fun x hx => valid x (by simp [hx]))

theorem same_memory (h : Args d s) :
    ∃ out, Exec x86 s d bytes (schedule d) s.mem out ∧
      Exec x86 s d Narrow.bytes (schedule d) s.mem out ∧ Post x86 s d out := by
  obtain ⟨out, run, post⟩ := correct (image x86) h
  exact ⟨out, run, change_image (image x86) Narrow.image h (fun _ ht => scheduled.mp ht) run, post⟩

/-- Compare any matrix entry against the destination of a separately
laid out row call with exactly that pair of input rows. -/
theorem equivalent (cert : TileImage f code suffix) (h : Args d s)
    {ggml : Code} (image : Library.Image ggml) {lib : State}
    (hl : Library.Args lib d.steps) (hi : i < d.m) (hj : j < d.n)
    (a : ∀ k, k < 32*d.steps →
      source s.mem (baseA s i) k = source lib.mem (Library.left lib) k)
    (b : ∀ k, k < 32*d.steps →
      source s.mem (baseB s j) k = source lib.mem (Library.right lib) k) :
    ∃ out u, Exec f s d code (schedule d) s.mem out ∧
      Library.Run f (Library.permissions lib) ggml 0 lib u ∧
      Post f s d out ∧ Library.Post f lib u d.steps ∧
      readD out (address d i j) = readD u.mem (Library.dst lib) := by
  obtain ⟨out, run, post⟩ := correct cert h
  obtain ⟨u, exec, rowPost⟩ := Library.correct image f lib hl
  exact ⟨out, u, run, exec, post, rowPost,
    (post.result i hi j hj).trans ((row_congr f a b).trans rowPost.result.symm)⟩

end AsIf.X86.Dot.Panel
