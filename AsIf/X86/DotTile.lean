import AsIf.X86.DotSchedules

/-!
Contract of the decoded 4-by-2 tile. Its read-only inputs may alias.
The initial length k counts BF16 elements; there are k/64 iterations.
Each vector in the invariant holds the partial sum for one output and
one parity. All three address regions must be accessible to the caller.
-/

namespace AsIf.X86.Dot

def count (s : State) := (s.reg rdx).toNat
def baseA (s : State) (i : Nat) := (s.reg rdi).toNat + 2*count s*i
def baseB (s : State) (i : Nat) := (s.reg rsi).toNat + 2*count s*i
def source (m : Memory) (a : Nat) : Vec := fun j => readD m (a + 4*j)

structure Args (s : State) (n : Nat) : Prop where
  length : count s = 64*n
  positive : 0 < n
  leftEnd : (s.reg rdi).toNat + 8*count s < 2^64
  rightEnd : (s.reg rsi).toNat + 4*count s < 2^64
  slotEnd : (s.reg rsp).toNat + 8 < 2^64
  /-- DAZ and FTZ are clear. The rounding control may have any value. -/
  gradual : s.mxcsr &&& 0x8040 = 0

def permissions (s : State) : Permissions where
  read a k :=
    ((s.reg rdi).toNat ≤ a ∧ a+k ≤ (s.reg rdi).toNat + 8*count s) ∨
    ((s.reg rsi).toNat ≤ a ∧ a+k ≤ (s.reg rsi).toNat + 4*count s)
  stack a := a = (s.reg rsp).toNat

def output (f : Arithmetic) (s : State) (n i : Nat) : DWord :=
  row f (source s.mem (baseA s (i%4))) (source s.mem (baseB s (i/4))) n

def Post (f : Arithmetic) (s t : State) (n : Nat) : Prop :=
  Returns s.toCore t.toCore ∧ t.mem = s.mem ∧
  (∀ i, i < 8 → t.z 0 i = output f s n i) ∧
  (∀ i, 8 ≤ i → i < 16 → t.z 0 i = 0)

private def saved (s : State) :=
  (s.reg rsp, s.reg rbx, s.reg rbp, s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.mxcsr)

private structure AtStep (f : Arithmetic) (s t : State) (n j : Nat) : Prop where
  keep : saved t = saved s
  mem : t.mem = s.mem
  a : ∀ i, i < 4 → (t.reg (aReg i)).toNat = baseA s i
  b : ∀ i, i < 2 → (t.reg (bReg i)).toNat = baseB s i
  offset : (t.reg rax).toNat = 128*j
  remaining : (t.reg rdx).toNat = 64*(n-j)
  accum : ∀ r, r < 16 → ∀ i, i < 16 →
    t.z r i = chain f (source s.mem (baseA s (r%4)))
      (source s.mem (baseB s (r/4%2))) (r/8) j i

variable {s t : State} {f : Arithmetic} {n j : Nat}

private theorem start (h : Args s n) (f : Arithmetic) : AtStep f s (eval f s setup) n 0 := by
  have := h.leftEnd
  have := h.rightEnd
  have stride : (2 * s.reg rdx).toNat = 2*count s := by
    rw [BitVec.toNat_mul]
    change 2*count s % 2^64 = _
    omega
  have lea (x : QWord) (h : x.toNat + 2*count s < 2^64) :
      (x + 2 * s.reg rdx).toNat = x.toNat + 2*count s := by
    rw [BitVec.toNat_add, stride, Nat.mod_eq_of_lt h]
  have a1 := lea (s.reg rdi) (by omega)
  have a2 := lea (s.reg rdi + 2 * s.reg rdx) (by omega)
  have a3 := lea (s.reg rdi + 2 * s.reg rdx + 2 * s.reg rdx) (by omega)
  refine ⟨rfl, rfl, ?_, ?_, rfl, h.length, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · rfl
    · rw [baseA, Nat.mul_one]; exact a1
    · change (s.reg rdi + 2 * s.reg rdx + 2 * s.reg rdx).toNat = baseA s 2
      unfold baseA; omega
    · change (s.reg rdi + 2 * s.reg rdx + 2 * s.reg rdx + 2 * s.reg rdx).toNat = baseA s 3
      unfold baseA; omega
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl
    · rfl
    · rw [baseB, Nat.mul_one]; exact lea (s.reg rsi) (by omega)
  · intro r hr i _
    rw [setup_zero f s r hr]
    rfl

private def registerOnly : Op → Bool
  | .load .. => false
  | _ => true

private theorem noReads (ops : List Op) (h : ops.all registerOnly = true)
    (f : Arithmetic) (p : Permissions) (s : State) : Safe f p s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, ih h.2 _⟩
    cases op <;> simp_all [Allowed, registerOnly]

private def vectorOnly : Op → Bool
  | .lea .. | .clear | .advance .. | .sub .. => false
  | _ => true

private theorem sameCore (ops : List Op) (h : ops.all vectorOnly = true)
    (f : Arithmetic) (s : State) : (eval f s ops).toCore = s.toCore := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine (ih h.2 (step f s op)).trans ?_
    cases op <;> first | rfl | simp_all [vectorOnly]

private theorem allowedHalf (h : Args s n) (w : AtStep f s t n j) (hj : j < n)
    (d r : Nat) (hd : d ≤ 64) (u : State) (same : u.toCore = t.toCore) :
    Safe f (permissions s) u (half d r) := by
  have := h.length
  have fromA (i : Nat) (hi : i < 4) : (permissions s).read (addr u.toCore (aReg i) d) 64 := by
    have le := Nat.mul_le_mul_left (2*count s) (show i ≤ 3 by omega)
    left
    rw [same, addr, w.a i hi, w.offset, baseA]
    omega
  have fromB (i : Nat) (hi : i < 2) : (permissions s).read (addr u.toCore (bReg i) d) 64 := by
    have le := Nat.mul_le_mul_left (2*count s) (show i ≤ 1 by omega)
    right
    rw [same, addr, w.b i hi, w.offset, baseB]
    omega
  simp only [half, Safe, Allowed, and_true]
  exact ⟨fromB 0 (by decide), fromB 1 (by decide), fromA 0 (by decide),
    fromA 1 (by decide), fromA 2 (by decide), fromA 3 (by decide)⟩

private theorem allowedBody (h : Args s n) (w : AtStep f s t n j) (hj : j < n) :
    Safe f (permissions s) t body := by
  rw [body, safe_append, safe_append]
  exact ⟨⟨allowedHalf h w hj 0 0 (by decide) t rfl,
    allowedHalf h w hj 64 8 (by decide) (eval f t (half 0 0)) rfl⟩,
    noReads [.advance 128, .sub 64] (by decide) _ _ _⟩

private theorem progress (h : Args s n) (w : AtStep f s t n j) (hj : j < n) :
    AtStep f s (eval f t body) n (j+1) := by
  have := h.leftEnd
  have := h.length
  refine ⟨w.keep, w.mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> exact w.a _ hi
  · intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl|rfl <;> exact w.b _ hi
  · change (t.reg rax + 128).toNat = _
    rw [BitVec.toNat_add, w.offset]
    change (128*j + 128) % 2^64 = _
    omega
  · change (t.reg rdx - 64).toNat = _
    rw [BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, w.remaining]
      change 64 ≤ _
      omega), w.remaining]
    change 64*(n-j) - 64 = _
    omega
  · intro r hr i hi
    rw [body_lane f t r hr, w.accum r hr i hi, chain]
    simp only [loaded, addr, w.mem, w.offset, w.a _ (Nat.mod_lt _ (by decide : 0 < 4)),
      w.b _ (Nat.mod_lt _ (by decide : 0 < 2)), hi, ↓reduceIte, source]
    congr 2 <;> omega

private theorem return_ok (w : AtStep f s t n n) : Returns s.toCore t.ret := by
  have keep := w.keep
  simp only [saved, Prod.mk.injEq] at keep
  obtain ⟨sp, b, bp, r12, r13, r14, r15, mx⟩ := keep
  simp [Returns, Core.ret, Core.write, rsp, rbx, rbp, sp, b, bp, r12, r13, r14, r15, mx, w.mem]

private theorem upperZero (f : Arithmetic) (t : State) (i : Nat) (hi : 8 ≤ i) :
    (eval f t (tree ++ merge)).z 0 i = 0 := by
  rw [eval_append]
  let u := eval f (eval f t tree) (merge.take 6)
  change first8 (fun j => f.trunc (toDouble (u.z 0) j)) i = 0
  exact ite_eq_right (Nat.not_lt.mpr hi)

private theorem lowerResult (w : AtStep f s t n n) (i : Nat) (hi : i < 8) :
    (eval f t (tree ++ merge)).z 0 i = output f s n i := by
  rw [reduced f t hi, output, row]
  congr 1
  · apply reduce_congr
    intro k hk
    rw [w.accum i (by omega) k hk, show i/4%2 = i/4 by omega, show i/8 = 0 by omega]
  · apply reduce_congr
    intro k hk
    rw [w.accum (8+i) (by omega) k hk, show (8+i)%4 = i%4 by omega,
      show (8+i)/4%2 = i/4 by omega, show (8+i)/8 = 1 by omega]

/-- A replacement merge must decode at the actual loop targets, avoid
all memory and scalar effects, and agree on the entire return register.
The other vector registers are caller-saved. -/
structure TileImage (f : Arithmetic) (code : Code) (suffix : List Op) : Prop where
  entry : decodeAt code 0 = some (setup ++ body, .jnz 0x72 0x13c)
  again : decodeAt code 0x72 = some (body, .jnz 0x72 0x13c)
  last : decodeAt code 0x13c = some (tree ++ suffix, .ret)
  regs : (tree ++ suffix).all registerOnly = true
  vector : (tree ++ suffix).all vectorOnly = true
  result : ∀ s, (eval f s suffix).z 0 = (eval f s merge).z 0

theorem image (f : Arithmetic) : TileImage f bytes merge :=
  ⟨entry, again, last, by decide, by decide, fun _ => rfl⟩

variable {code : Code} {suffix : List Op}

private theorem finalize (cert : TileImage f code suffix) (w : AtStep f s t n n) :
    ∃ u, Run f (permissions s) code 0x13c t u ∧ Post f s u n := by
  have sp : t.reg rsp = s.reg rsp := congrArg Prod.fst w.keep
  have slot : (permissions s).stack (t.reg rsp).toNat := congrArg BitVec.toNat sp
  have core := sameCore _ cert.vector f t
  have stack : (permissions s).stack ((eval f t (tree ++ suffix)).reg rsp).toNat := by
    rw [core]; exact slot
  have eq : (eval f t (tree ++ suffix)).z 0 = (eval f t (tree ++ merge)).z 0 := by
    rw [eval_append, eval_append, cert.result]
  refine ⟨_, .done cert.last (noReads _ cert.regs _ _ _) stack, ?_, ?_, ?_, ?_⟩
  · rw [core]; exact return_ok w
  · rw [core]; exact w.mem
  · exact fun i hi => (congrFun eq i).trans (lowerResult w i hi)
  · exact fun i hi _ => (congrFun eq i).trans (upperZero f t i hi)

private theorem loop (cert : TileImage f code suffix) (h : Args s n)
    (w : AtStep f s t n j) (hj : j < n) :
    ∃ u, Run f (permissions s) code 0x72 t u ∧ Post f s u n := by
  generalize rem : n - (j+1) = remaining
  induction remaining generalizing t j with
  | zero =>
    have eq : j+1 = n := by omega
    have next := progress h w hj
    rw [eq] at next
    have flag : (eval f t body).zf = true := by
      change ((eval f t body).reg rdx == 0) = true
      rw [beq_iff_eq, BitVec.toNat_eq, next.remaining, Nat.sub_self, Nat.mul_zero]
      rfl
    obtain ⟨u, run, post⟩ := finalize cert next
    refine ⟨u, .branch cert.again (allowedBody h w hj) ?_, post⟩
    rw [ite_eq_left flag]
    exact run
  | succ i ih =>
    have next := progress h w hj
    have flag : ¬(eval f t body).zf = true := by
      change ¬((eval f t body).reg rdx == 0) = true
      rw [beq_iff_eq, BitVec.toNat_eq, next.remaining]
      change ¬64*(n-(j+1)) = 0
      omega
    obtain ⟨u, run, post⟩ := ih next (by omega) (by omega)
    refine ⟨u, .branch cert.again (allowedBody h w hj) ?_, post⟩
    rw [ite_eq_right flag]
    exact run

theorem TileImage.correct (cert : TileImage f code suffix) (h : Args s n) :
    ∃ t, Run f (permissions s) code 0 s t ∧ Post f s t n := by
  obtain ⟨u, run, post⟩ := loop cert h (start h f) h.positive
  refine ⟨u, ?_, post⟩
  cases run with
  | branch dec safe more =>
    rw [cert.again] at dec
    cases dec
    apply Run.branch cert.entry
    · exact (safe_append _ _ _ _ _).mpr ⟨noReads setup (by decide) _ _ _, safe⟩
    · rw [eval_append]
      exact more
  | done dec _ _ => rw [cert.again] at dec; cases dec

/-- For every defined input bit pattern and initial vector state, the
decoded function terminates within its two read-only regions and the
return slot. Its eight outputs are the separate row results, in order,
for any uniform deterministic lane arithmetic. -/
theorem correct (f : Arithmetic) (s : State) (h : Args s n) :
    ∃ t, Run f (permissions s) bytes 0 s t ∧ Post f s t n :=
  (image f).correct h

theorem result (h : Args s n) (run : Run x86 (permissions s) bytes 0 s t) :
    Post x86 s t n := by
  obtain ⟨_, other, post⟩ := correct x86 s h
  rw [run.unique other]
  exact post

end AsIf.X86.Dot
