import AsIf.X86.FixedCode

/-!
Soundness of the fixed-pitch image check for complete functions. The
length argument is in BF16 elements. Each iteration advances the byte
offset by 128 and consumes 64 elements of every participating row.
-/

namespace AsIf.X86.Dot.Fixed

structure Args (d : Layout) (s : State) : Prop where
  length : count s = d.k
  leftEnd : (s.reg rdi).toNat + 2*d.k*d.m < 2^64
  rightEnd : (s.reg rsi).toNat + 2*d.k*d.n < 2^64
  slotEnd : (s.reg rsp).toNat + 8 < 2^64
  /-- DAZ and FTZ are clear. The rounding control may have any value. -/
  gradual : s.mxcsr &&& 0x8040 = 0

def left (s : State) (d : Layout) (i : Nat) := source s.mem (baseA s (i%d.m))
def right (s : State) (d : Layout) (i : Nat) := source s.mem (baseB s (i/d.m))

structure Post (d : Layout) (s t : State) : Prop where
  abi : Returns s.toCore t.toCore
  mem : t.mem = s.mem
  result : ∀ i, i < d.size → t.z 0 i = row x86 (left s d i) (right s d i) (d.k/64)
  high : ∀ i, d.size ≤ i → i < 16 → t.z 0 i = if d.size = 8 then 0 else t.z 0 (i-4)

private def saved (s : State) :=
  (s.reg rsp, s.reg rbx, s.reg rbp, s.reg 12, s.reg 13, s.reg 14, s.reg 15, s.mxcsr)

private structure Inv (d : Layout) (s t : State) (j : Nat) : Prop where
  keep : saved t = saved s
  mem : t.mem = s.mem
  a : t.reg rdi = s.reg rdi
  b : t.reg rsi = s.reg rsi
  offset : (t.reg rax).toNat = 128*j
  remaining : (t.reg rdx).toNat = d.k - 64*j
  accum : ∀ i, i < d.size → ∀ p, p < 2 → ∀ l, l < 16 →
    t.z (acc i p) l = chain x86 (left s d i) (right s d i) p j l

variable {d : Layout} {s t : State} {g : Program} {code : Code} {j : Nat}

private theorem start (h : Args d s) (ok : d.Valid) :
    Inv d s (eval x86 s (init d.size)) 0 := by
  have e := (init_effect d.size s (permissions d s) x86).1
  constructor
  · unfold saved; rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; rfl
  · rw [e]; exact h.length
  · intro i hi p hp l _
    rw [initialized d.size ok.1 _ _ i p hi hp]
    rfl

private theorem increment (cert : Image d code g) (h : Args d s)
    (w : Inv d s t j) (hj : j < d.k/64) :
    Inv d s (eval x86 t (g.ops ++ update)) (j+1) := by
  have big := h.leftEnd
  have m : 0 < d.m := by
    apply Nat.pos_of_ne_zero
    intro bad
    have width := cert.shape.1
    simp [Layout.size, bad] at width
  have := Nat.mul_le_mul_left (2*d.k) (show 1 ≤ d.m from m)
  obtain ⟨e, sym⟩ := symbolic cert.schedule x86 t
  rw [eval_append]
  constructor
  · change saved (eval x86 t g.ops) = _
    unfold saved
    rw [e]
    exact w.keep
  · change (eval x86 t g.ops).mem = _
    rw [e]; exact w.mem
  · change (eval x86 t g.ops).reg rdi = _
    rw [e]; exact w.a
  · change (eval x86 t g.ops).reg rsi = _
    rw [e]; exact w.b
  · change ((eval x86 t g.ops).reg rax + 128).toNat = _
    rw [e, BitVec.toNat_add, w.offset]
    change (128*j + 128) % 2^64 = _
    omega
  · change ((eval x86 t g.ops).reg rdx - 64).toNat = _
    rw [e, BitVec.toNat_sub_of_le (by
      rw [BitVec.le_def, w.remaining]
      change 64 ≤ _
      omega), w.remaining]
    change d.k - 64*j - 64 = _
    omega
  · intro i hi p hp l hl
    change (eval x86 t g.ops).z (acc i p) l = _
    rw [sym i hi p hp l, w.accum i hi p hp l hl, chain]
    simp only [loaded, addr, w.mem, w.offset, w.a, w.b, hl, ↓reduceIte, left, right,
      source, baseA, baseB, h.length]
    congr 2 <;> omega

private theorem step_safe (cert : Image d code g) (w : Inv d s t j) (hj : j < d.k/64) :
    Safe x86 (permissions d s) t (g.ops ++ update) := by
  have ok := (Bool.and_eq_true _ _).mp cert.schedule
  rw [safe_append]
  exact ⟨safe ok.1 x86 w.a w.b (by rw [w.offset]; omega), trivial, trivial, trivial⟩

private theorem finalize (cert : Image d code g) (w : Inv d s t (d.k/64)) :
    ∃ u, Run x86 (permissions d s) code g.done t u ∧ Post d s u := by
  have sp : t.reg rsp = s.reg rsp := congrArg Prod.fst w.keep
  obtain ⟨core, ok⟩ := finish_effect d.size t (permissions d s) x86
  have slot : (permissions d s).stack ((eval x86 t (finishOps d.size)).reg rsp).toNat := by
    rw [core, sp]; rfl
  refine ⟨_, .done cert.last ok slot, ?_, ?_, ?_, fun _ => upper t cert.shape.1⟩
  · rw [core]
    have save := w.keep
    simp only [saved, Prod.mk.injEq] at save
    obtain ⟨_, b, bp, r12, r13, r14, r15, mx⟩ := save
    simp [Returns, Core.ret, Core.write, rsp, rbx, rbp, sp, b, bp, r12, r13, r14, r15, mx, w.mem]
  · rw [core]; exact w.mem
  · intro i hi
    rw [lane t cert.shape.1 hi, row]
    rw [reduce_congr _ (w.accum i hi 0 (by decide)),
      reduce_congr _ (w.accum i hi 1 (by decide))]

private theorem loop (cert : Image d code g) (h : Args d s)
    (w : Inv d s t j) (hj : j < d.k/64) :
    ∃ u, Run x86 (permissions d s) code g.head t u ∧ Post d s u := by
  generalize eq : d.k/64 - (j+1) = remaining
  induction remaining generalizing t j with
  | zero =>
    have next := increment cert h w hj
    have flag : (eval x86 t (g.ops ++ update)).zf = true := by
      rw [eval_append]
      change ((eval x86 (eval x86 t g.ops) update).reg rdx == 0) = true
      rw [← eval_append, beq_iff_eq, BitVec.toNat_eq, next.remaining]
      have := cert.shape.2.2
      change _ = 0
      omega
    rw [show j+1 = d.k/64 by omega] at next
    obtain ⟨u, run, post⟩ := finalize cert next
    refine ⟨u, .branch cert.again (step_safe cert w hj) ?_, post⟩
    rw [ite_eq_left flag]
    exact run
  | succ k ih =>
    have next := increment cert h w hj
    have flag : ¬(eval x86 t (g.ops ++ update)).zf = true := by
      rw [eval_append]
      change ¬((eval x86 (eval x86 t g.ops) update).reg rdx == 0) = true
      rw [← eval_append, beq_iff_eq, BitVec.toNat_eq, next.remaining]
      change ¬_ = 0
      omega
    obtain ⟨u, run, post⟩ := ih next (by omega) (by omega)
    refine ⟨u, .branch cert.again (step_safe cert w hj) ?_, post⟩
    rw [ite_eq_right flag]
    exact run

theorem Image.correct (cert : Image d code g) (h : Args d s) :
    ∃ t, Run x86 (permissions d s) code 0 s t ∧ Post d s t := by
  obtain ⟨hk, hd⟩ := cert.shape.2
  obtain ⟨u, run, post⟩ := loop cert h (start h cert.shape) (by omega)
  refine ⟨u, ?_, post⟩
  cases run with
  | branch dec ok more =>
    rw [cert.again] at dec
    cases dec
    apply Run.branch cert.entry
    · rw [safe_append]
      exact ⟨(init_effect _ _ _ _).2, ok⟩
    · rw [eval_append]
      exact more
  | done dec _ _ => rw [cert.again] at dec; cases dec

theorem Image.result (cert : Image d code g) (h : Args d s)
    (run : Run x86 (permissions d s) code 0 s t) : Post d s t := by
  obtain ⟨_, other, post⟩ := cert.correct h
  rw [run.unique other]
  exact post

structure SameInputs (d : Layout) (tile lib : State) (i : Nat) : Prop where
  a : ∀ j, j < 32*(d.k/64) → left tile d i j = source lib.mem (Library.left lib) j
  b : ∀ j, j < 32*(d.k/64) → right tile d i j = source lib.mem (Library.right lib) j

theorem Image.equivalent (cert : Image d code g) {bytes : Code} (libImage : Library.Image bytes)
    {tile lib : State} {i : Nat} (ht : Args d tile) (hl : Library.Args lib (d.k/64))
    (hi : i < d.size) (same : SameInputs d tile lib i) :
    ∃ u v, Run x86 (permissions d tile) code 0 tile u ∧
      Library.Run x86 (Library.permissions lib) bytes 0 lib v ∧
      Post d tile u ∧ Library.Post x86 lib v (d.k/64) ∧
      u.z 0 i = readD v.mem (Library.dst lib) := by
  obtain ⟨u, a, b⟩ := cert.correct ht
  obtain ⟨v, c, e⟩ := Library.correct libImage x86 lib hl
  exact ⟨u, v, a, c, b, e, (b.result i hi).trans
    ((row_congr x86 same.a same.b).trans e.result.symm)⟩

end AsIf.X86.Dot.Fixed
