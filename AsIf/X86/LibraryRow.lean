import AsIf.X86.LibraryLoop

/-!
Correctness from a decoded library image, with a memory result and
System V return. The one write outside the destination is the saved
frame pointer at RSP-8. Compare with the assembly tile in `equivalent`.
-/

namespace AsIf.X86.Library

def stored (f : Arithmetic) (s : State) (n : Nat) :=
  storeLE (pushed s) (dst s) (output f s n).toNat 4

structure Post (f : Arithmetic) (s t : State) (n : Nat) : Prop where
  returns : Returns (project s.toCore) (project t.toCore)
  mem : t.mem = stored f s n

variable {bytes : Code} {f : Arithmetic} {s t : State} {n j : Nat}

theorem Post.result (post : Post f s t n) : readD t.mem (dst s) = output f s n := by
  rw [readD, post.mem, stored, readLE_storeLE _ _ _ _ (output f s n).isLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Post.frame (post : Post f s t n) (i : Nat)
    (hd : i < dst s ∨ dst s + 4 ≤ i) (hb : i < spill s ∨ spill s + 8 ≤ i) :
    t.mem i = s.mem i := by
  rw [post.mem, stored, storeLE_frame _ _ _ _ _ hd, pushed, storeLE_frame _ _ _ _ _ hb]

private theorem bp (h : Args s n) (f : Arithmetic) :
    BitVec.ofNat 64 (readLE (stored f s n) (spill s) 8) = s.reg rbp := by
  have := h.stack
  have := h.dstDisjoint
  rw [readLE_agree (t := pushed s) (by
    intro i lo up
    exact storeLE_frame _ _ _ _ _ (by omega)), pushed,
    readLE_storeLE _ _ _ _ (s.reg rbp).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ra (h : Args s n) (f : Arithmetic) :
    readLE (stored f s n) (slot s) 8 = readLE s.mem (slot s) 8 := by
  have := h.stack
  have := h.dstDisjoint
  apply readLE_agree
  intro i lo up
  rw [stored, storeLE_frame _ _ _ _ _ (by omega), pushed, storeLE_frame _ _ _ _ _ (by omega)]

private theorem exit (image : Image bytes) (h : Args s n)
    (sp : t.reg rsp = s.reg rsp - 8) (save : saved t = saved s)
    (out : dst t = dst s) (mem : t.mem = pushed s)
    (v : f.trunc (Dot.toDouble (t.z 0) 0) = output f s n) :
    ∃ u, Run f (permissions s) bytes 0x245 t u ∧ Post f s u n := by
  let u := eval f t finish
  have us : u.reg rsp = s.reg rsp := by
    change t.reg rsp + 8 = _
    rw [sp, BitVec.sub_add_cancel]
  have um : u.mem = stored f s n := by
    change storeLE t.mem (dst t) (f.trunc (Dot.toDouble (t.z 0) 0)).toNat 4 = _
    rw [mem, out, v]; rfl
  have ub : u.reg rbp = s.reg rbp := by
    change BitVec.ofNat 64 (readLE u.mem (t.reg rsp).toNat 8) = _
    rw [um, sp]; exact bp h f
  have uk : saved u = saved s := save
  have ua : readLE u.mem (s.reg rsp).toNat 8 = readLE s.mem (s.reg rsp).toNat 8 := by
    rw [um]; exact ra h f
  have safe : Safe f (permissions s) t finish := by
    simp only [finish, Safe, Allowed, and_true, true_and]
    refine ⟨Or.inr ⟨out, rfl⟩, Or.inr (Or.inr ⟨?_, rfl⟩)⟩
    change (t.reg rsp).toNat = spill s
    rw [sp]; rfl
  refine ⟨_, Run.done image.done safe (congrArg BitVec.toNat us), ?_, um⟩
  change Returns (project s.toCore) (project u.ret)
  simp only [saved, Prod.mk.injEq] at uk
  obtain ⟨b, r12, r13, r14, r15, mx⟩ := uk
  simp [Returns, project, Core.ret, Core.write, rbx, rsp, rbp, ua, us, ub, b,
    r12, r13, r14, r15, mx]

private theorem skip_tail (u : State) (eq : u.low rdi = u.low rax) : taken u complete = true := by
  change decide ((u.low rdi).toInt ≤ (u.low rax).toInt) = true
  rw [eq, decide_eq_true_eq]
  exact Int.le_refl _

private theorem last (image : Image bytes) (h : Args s n) (w : AtStep f s t n) :
    ∃ u, Run f (permissions s) bytes 0x4b t u ∧ Post f s u n := by
  have acc (p : Nat) (hp : p < 2) :
      Dot.reduce f.add (t.z (1-p)) =
        Dot.reduce f.add (Dot.chain f (Dot.source s.mem (left s)) (Dot.source s.mem (right s)) p n) :=
    Dot.reduce_congr _ (w.accum p hp)
  have v : f.trunc (Dot.toDouble ((eval f t reduce).z 0) 0) = output f s n := by
    rw [reduced, output, Dot.row, ← acc 0 (by decide), ← acc 1 (by decide)]
  obtain ⟨core, safe⟩ := reduce_core f t (permissions s)
  let q := eval f t reduce
  have sp : q.reg rsp = s.reg rsp - 8 := by rw [show q.toCore = t.toCore from core]; exact w.sp
  have save : saved q = saved s := by
    rw [saved, show q.toCore = t.toCore from core]; exact w.keep
  have out : dst q = dst s := by rw [dst, show q.toCore = t.toCore from core]; exact w.out
  have mem : q.mem = pushed s := by rw [show q.toCore = t.toCore from core]; exact w.mem
  obtain ⟨u, run, post⟩ := exit (t := compare32 q complete) image h sp save out mem v
  have flag : taken (eval f t reduce) complete = true := by
    have eq : t.low rdi = t.low rax := by
      rw [BitVec.toNat_eq, w.offset]
      exact w.k.trans h.length
    apply skip_tail
    rw [core]
    exact eq
  refine ⟨u, Run.branch image.last safe ?_, post⟩
  rw [ite_eq_left flag]; exact run

private theorem loop (image : Image bytes) (h : Args s n) (w : AtStep f s t j) (hj : j < n) :
    ∃ u, Run f (permissions s) bytes 0x20 t u ∧ Post f s u n := by
  generalize rem : n - (j+1) = remaining
  induction remaining generalizing t j with
  | zero =>
    have next := progress h w hj
    rw [show j+1 = n by omega] at next
    obtain ⟨u, run, post⟩ := last image h next
    refine ⟨u, Run.branch image.again (body_safe h w hj) ?_, post⟩
    rw [ite_eq_right (mt (continue_iff h w hj).mp (by omega))]
    exact run
  | succ i ih =>
    obtain ⟨u, run, post⟩ := ih (progress h w hj) (by omega) (by omega)
    refine ⟨u, Run.branch image.again (body_safe h w hj) ?_, post⟩
    rw [ite_eq_left ((continue_iff h w hj).mpr (by omega))]
    exact run

/-- Termination, access bounds, stack restoration, frame, output bits
and preservation of MXCSR controls. Sticky exception bits are unobserved. -/
theorem correct (image : Image bytes) (f : Arithmetic) (s : State) (h : Args s n) :
    ∃ u, Run f (permissions s) bytes 0 s u ∧ Post f s u n := by
  obtain ⟨u, run, post⟩ := loop image h (start f s) h.positive
  refine ⟨u, Run.branch image.entry ?_ ?_, post⟩
  · exact ⟨Or.inl ⟨rfl, rfl⟩, trivial, trivial⟩
  rw [ite_eq_left (enter h f)]
  cases run with
  | branch dec safe next =>
    rw [image.again] at dec
    cases dec
    apply Run.branch image.first
    · rw [safe_append]
      exact ⟨by simp [init, Safe, Allowed], safe⟩
    · rw [eval_append]; exact next
  | done dec _ _ => rw [image.again] at dec; cases dec

theorem result (image : Image bytes) (h : Args s n)
    (run : Run Dot.x86 (permissions s) bytes 0 s t) : Post Dot.x86 s t n := by
  obtain ⟨_, other, post⟩ := correct image Dot.x86 s h
  rw [run.unique other]
  exact post

/-- Only the 2k input bytes in each row must agree. The two calls
can have different addresses, register contents, stacks and layouts. -/
structure SameInputs (tile lib : State) (n i : Nat) : Prop where
  a : ∀ j, j < 32*n →
    Dot.source tile.mem (Dot.baseA tile (i%4)) j = Dot.source lib.mem (left lib) j
  b : ∀ j, j < 32*n →
    Dot.source tile.mem (Dot.baseB tile (i/4)) j = Dot.source lib.mem (right lib) j

private theorem sameWord (f : Arithmetic) {tile lib : State} {i : Nat}
    (same : SameInputs tile lib n i) : Dot.output f tile n i = output f lib n := by
  unfold Dot.output output Dot.row
  have chains (p : Nat) (hp : p < 2) (k : Nat) (hk : k ≤ n) (j : Nat) (hj : j < 16) :
      Dot.chain f (Dot.source tile.mem (Dot.baseA tile (i%4)))
        (Dot.source tile.mem (Dot.baseB tile (i/4))) p k j =
      Dot.chain f (Dot.source lib.mem (left lib)) (Dot.source lib.mem (right lib)) p k j := by
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [Dot.chain, ih (by omega), same.a (32*m+16*p+j) (by omega),
        same.b (32*m+16*p+j) (by omega)]
  rw [Dot.reduce_congr _ (chains 0 (by decide) n (Nat.le_refl _)),
    Dot.reduce_congr _ (chains 1 (by decide) n (Nat.le_refl _))]

theorem equivalent_image (image : Image bytes) {f : Arithmetic} {code : Code} {suffix : List Dot.Op}
    (cert : Dot.TileImage f code suffix) {tile lib : State} {i : Nat}
    (ht : Dot.Args tile n) (hl : Args lib n) (hi : i < 8) (same : SameInputs tile lib n i) :
    ∃ u v, Dot.Run f (Dot.permissions tile) code 0 tile u ∧
      Run f (permissions lib) bytes 0 lib v ∧ Dot.Post f tile u n ∧ Post f lib v n ∧
      u.z 0 i = readD v.mem (dst lib) := by
  obtain ⟨u, a, b⟩ := cert.correct ht
  obtain ⟨v, c, d⟩ := correct image f lib hl
  exact ⟨u, v, a, c, b, d, (b.2.2.1 i hi).trans ((sameWord f same).trans d.result.symm)⟩

/-- A particular YMM lane of the decoded assembly tile equals the word
stored by a complete execution of the decoded ggml row routine. -/
theorem equivalent (image : Image bytes) (f : Arithmetic) {tile lib : State} {i : Nat}
    (ht : Dot.Args tile n) (hl : Args lib n) (hi : i < 8) (same : SameInputs tile lib n i) :
    ∃ u v, Dot.Run f (Dot.permissions tile) Dot.bytes 0 tile u ∧
      Run f (permissions lib) bytes 0 lib v ∧ Dot.Post f tile u n ∧ Post f lib v n ∧
      u.z 0 i = readD v.mem (dst lib) :=
  equivalent_image image (Dot.image f) ht hl hi same

end AsIf.X86.Library
