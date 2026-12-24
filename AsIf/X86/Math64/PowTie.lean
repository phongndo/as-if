import AsIf.Machine.Math64.PowTie
import AsIf.Machine.Proof
import AsIf.X86.Math64.Free
import AsIf.X86.Math64.Limbs
import AsIf.X86.Math64.MulLimb

/-!
The bytes of `asif_m64_powf_tie` and `asif_m64_pow_tie` in the x86-64 image decide whether
`x^y = z` as the source functions do. Both allocate two arrays and give them back, so their callers
see the same heap as before. This rests on the assumptions about the C library in `Library`.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls AsIf.Machine.Math64.PowTie
open AsIf.Machine.Math64 (zero_sub_cond)
open AsIf.Math64.PowfNear (ctzll_spec)

set_option maxRecDepth 100000

namespace PowTie

abbrev regs : List (Nat × Val) := [(4, .plus 4 (2^64-184)), (3, .node 8)]

/-- The return address, the registers of the caller, and its vector registers `xmm8` to `xmm15`. -/
abbrev saved : List (Nat × Val) := [(0, .node 127), (2^64-8, .node 15), (2^64-16, .node 14),
  (2^64-24, .node 13), (2^64-32, .node 12), (2^64-40, .node 5), (2^64-48, .node 3),
  (2^64-184, .node 48), (2^64-176, .node 49), (2^64-168, .node 52), (2^64-160, .node 53),
  (2^64-152, .node 56), (2^64-144, .node 57), (2^64-136, .node 60), (2^64-128, .node 61),
  (2^64-120, .node 64), (2^64-112, .node 65), (2^64-104, .node 68), (2^64-96, .node 69),
  (2^64-88, .node 72), (2^64-80, .node 73), (2^64-72, .node 76), (2^64-64, .node 77)]

def words (l : List Nat) : List (Nat × Tag × Nat) := l.map fun r => (r, .word, 64)

/-- What holds before the arrays and at the three loops. -/
def heads (a b c d : Nat) : Heads := [
  (a, { vars := words [5, 12, 13], regs, saved }),
  (b, { vars := words [5, 12, 13, 14, 15], regs, saved }),
  (c, { vars := words [12, 13, 14, 15], regs, saved }),
  (d, { vars := words [0, 3, 14, 15], regs := [(4, .plus 4 (2^64-184))], saved })]

abbrev hs : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  MulLimb.callee Calls64.asif_m64_mul_limb, Free.callee Calls64.asif_m64_free]

lift_loops D (X64.hcfg [] hs) { Calls64.asif_m64_pow_tie with heap := true }
  (heads 0x7068 0x7095 0x70b0 0x70d1) 200
lift_loops F (X64.hcfg [] hs) { Calls64.asif_m64_powf_tie with heap := true }
  (heads 0x68ac 0x68d9 0x68f4 0x6915) 200

theorem keep_heap {E : Env} {Ab : State → Prop} : ∀ d ∈ hs, X64.HFn E Ab d := by
  intro d m
  rcases List.mem_cons.1 m with rfl | m
  · exact limbs
  rcases List.mem_cons.1 m with rfl | m
  · exact mul_limb E Ab
  · cases List.mem_singleton.1 m
    exact free

/-- The pieces of a lifted function with the invariant `I`. -/
theorem hfn_of_loops {E : Env} {Ab : State → Prop} {c : HCallee} {H : Heads} {fuel : Nat}
    {p : Prog} {S : List Piece} (l : Lifted (X64.hcfg [] hs c.call H.cut) fuel c.call H p S)
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → Nat)
    (start : ∀ X K args regs ret, X.rom = X64.rodata → X.specs = specs [] hs →
      args.length = c.call.args.length → c.pre args K →
      p.wpH X (MeetsH (X64.hcfg [] hs c.call H.cut) H X.base c.call (c.post args K) (I args K)) K
        (Defs.start regs ret c.call.args args))
    (step : EachPiece (fun s => ∀ X K₀ K args regs ret, X.specs = specs [] hs →
      args.length = c.call.args.length → c.pre args K₀ → ∀ vs, vs.length = s.head.size →
      I args K₀ s.off vs K →
      s.prog.wpH X (MeetsH (X64.hcfg [] hs c.call H.cut) H X.base c.call (c.post args K₀)
        fun off us K' => I args K₀ off us K' ∧ μ args K₀ off us K' < μ args K₀ s.off vs K) K
        ((Defs.start regs ret c.call.args args).loop 128 vs)) S) : X64.HFn E Ab c := by
  refine X64.hfn_cut Nat.lt_wfRel.wf I μ l.start (lifted_fit l) (lifted_run l) rfl
    (fun _ m => nomatch m) keep_heap start ?_
  intro X K₀ K args regs ret _ hs hl hp d m vs hv hi
  rw [← l.heads] at m
  obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
  dsimp only at hv hi ⊢
  rw [progAt_mem l.once ms]
  exact step.of_mem ms X K₀ K args regs ret hs hl hp vs hv hi

/-! ### The tests before the arrays -/

theorem d_first {J : List W64 → Nat → List W64 → Prop}
    (hJ : ∀ xm xe i ym ye zm ze n a r, asif_m64_pow_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ =
      equal 32 a zm n r.toNat → r.toNat ≤ 5 → n.toNat ≤ 34 →
      J [xm, xe, i, ym, ye, zm, ze] 0x7068 [n, a, r]) :
    ∀ X args regs ret, X.rom = X64.rodata → X.fn = Callees.fn [] → X.pre = Callees.need [] →
      args.length = D.call.args.length → (Math64.pow_tie Calls64.asif_m64_pow_tie).pre args →
      D.prog.wp X (Meets D.cfg D.heads X.base D.call
        (Math64.pow_tie Calls64.asif_m64_pow_tie).f args (J args))
        (Defs.start regs ret D.call.args args) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze]
  simp only [machine_simp]
  have lx := (ctzll_spec hp.x0).1
  have ly := (ctzll_spec hp.y0).1
  dsimp only at lx ly
  rw [ctz64_eq hp.x0, ctz64_eq hp.y0]
  simp only [Machine.lo_up, Machine.toNat_up, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly]
  have hJ := hJ xm xe i ym ye zm ze
  have hR := pow_tie_eq ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ (lo i)
  generalize asif_m64_pow_tie _ _ _ _ = R at hJ hR ⊢
  rw [(out_x86 _).1]
  refine ⟨fun h1 => ?_, fun h1 => word ?_⟩
  · rw [Bool.not_eq_true'] at h1
    have ⟨e0, e1⟩ := (out_iff (by decide) (by decide)).1 h1
    have e0 := Int.le_trans (by decide : (-10 : Int) ≤ _) e0
    have e1 := Int.le_trans e1 (by decide : _ ≤ (10 : Int))
    have ⟨r1, r2⟩ := few_roots (y := ⟨ym, lo ye⟩) e0 e1 (k := 5) (by decide)
    have deep := deep_eq (y := ⟨ym, lo ye⟩) e0 e1 5 (by decide)
    rw [odd_eq (y := ⟨ym, lo ye⟩) e1, zero_sub_cond, roots_eq ⟨ym, lo ye⟩,
      ult_succ (m := 0x433) _ (by decide)]
    refine ⟨fun h2 => ?_, fun h2 => word ?_⟩
    · rw [Bool.not_eq_true'] at h2
      refine rest_goal (L := 32) (most := 34) (deep := 5#32) (x := ⟨xm, lo xe⟩)
        (z := ⟨zm, lo ze⟩) (r := roots ⟨ym, lo ye⟩) r1 (by decide) ?_ rfl rfl
        deep.symm rfl fun eq s le => hJ _ _ _ eq (r2 (deep.trans s)) le
      rw [hR, h1, h2]; rfl
    · rw [Bool.not_eq_false'] at h2
      rw [hR, h1, h2]; rfl
  · rw [Bool.not_eq_false'] at h1
    rw [hR, h1]; rfl

theorem f_first {J : List W64 → Nat → List W64 → Prop}
    (hJ : ∀ xm xe i ym ye zm ze n a r,
      asif_m64_powf_tie ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ = equal 8 a zm n r.toNat →
      r.toNat ≤ 5 → n.toNat ≤ 34 →
      J [xm, xe, i, ym, ye, zm, ze] 0x68ac [n, a, r]) :
    ∀ X args regs ret, X.rom = X64.rodata → X.fn = Callees.fn [] → X.pre = Callees.need [] →
      args.length = F.call.args.length → (Math64.powf_tie Calls64.asif_m64_powf_tie).pre args →
      F.prog.wp X (Meets F.cfg F.heads X.base F.call
        (Math64.powf_tie Calls64.asif_m64_powf_tie).f args (J args))
        (Defs.start regs ret F.call.args args) := by
  machine_goal [xm, xe, i, ym, ye, zm, ze]
  simp only [machine_simp]
  have lx := (ctzll_spec hp.x0).1
  have ly := (ctzll_spec hp.y0).1
  dsimp only at lx ly
  rw [ctz64_eq hp.x0, ctz64_eq hp.y0]
  simp only [Machine.lo_up, Machine.toNat_up, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly]
  have hJ := hJ xm xe i ym ye zm ze
  have hR := powf_tie_eq ⟨xm, lo xe⟩ ⟨ym, lo ye⟩ ⟨zm, lo ze⟩ (lo i)
  generalize asif_m64_powf_tie _ _ _ _ = R at hJ hR ⊢
  rw [(out_x86 _).2]
  refine ⟨fun h1 => ?_, fun h1 => word ?_⟩
  · rw [Bool.not_eq_true'] at h1
    have ⟨e0, e1⟩ := (out_iff (by decide) (by decide)).1 h1
    have e0 := Int.le_trans (by decide : (-10 : Int) ≤ _) e0
    have e1 := Int.le_trans e1 (by decide : _ ≤ (10 : Int))
    have ⟨r1, r2⟩ := few_roots (y := ⟨ym, lo ye⟩) e0 e1 (k := 3) (by decide)
    have deep := deep_eq (y := ⟨ym, lo ye⟩) e0 e1 3 (by decide)
    rw [odd_eq (y := ⟨ym, lo ye⟩) e1, zero_sub_cond, roots_eq ⟨ym, lo ye⟩]
    refine rest_goal (L := 8) (most := 16) (deep := 3#32) (x := ⟨xm, lo xe⟩)
      (z := ⟨zm, lo ze⟩) (r := roots ⟨ym, lo ye⟩) r1 (by decide) ?_ rfl rfl
      deep.symm rfl fun eq s le => hJ _ _ _ eq (r2 (deep.trans s)) (Nat.le_trans le (by decide))
    rw [hR, h1]; rfl
  · rw [Bool.not_eq_false'] at h1
    rw [hR, h1]; rfl

/-! ### The loops -/

/-- The piece of the third loop, with `n` limbs. -/
local macro "tie_third" n:num hs:ident p:ident R:ident j:ident u:ident w:ident : tactic =>
  `(tactic| (
  obtain ⟨t, ht, lt, lu, lw, ru, rw, next, last, f1, f2⟩ := ($p).step
  rw [Nat.one_mul] at ht
  subst ht
  repeat wp_step
  refine Prog.peek_at _ ?_ rw fun y hy => ?_
  · wp_vals
    exact Limb.shl_at lw
  repeat wp_step
  refine Prog.peek_at _ ?_ ru fun x hx => ?_
  · wp_vals
    exact Limb.shl_at lu
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    rename_i b
    unfold words
    wp_ends
    wp_prune
    wp_inline
    rw [eq_flip, beq_eq_false_iff_ne] at b
    have ⟨e, i⟩ := up_to (k := $j) (t := 1) (n := $n) (by decide) (by decide) (by omega)
    have ne : ¬(($j).toNat + 1 = $n) := fun q => b (i.2 q)
    have n := next ($j + 1#64) (e.trans (Nat.one_mul _).symm) (by omega)
    rw [BitVec.xor_comm] at n
    exact ⟨n, (by omega : 300 - ($j + 1#64).toNat < 300 - ($j).toNat)⟩
  · rename_i b
    refine Prog.heap0 $hs rfl [$u] rfl f1 fun K1 q1 => ?_
    have ⟨f3, f4⟩ := f2 K1 q1
    refine Prog.heap0 $hs rfl [$w] rfl f3 fun K2 q2 => ?_
    unfold Prog.wpH
    intro g fits
    clear fits
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.back rfl ?_
    refine ⟨[up $R], rfl, ⟨⟨?_, Machine.up_lt $R⟩, trivial⟩, rfl, f4 K2 q2⟩
    wp_ends
    wp_vals
    rw [eq_flip, beq_iff_eq] at b
    have ⟨_, i⟩ := up_to (k := $j) (t := 1) (n := $n) (by decide) (by decide) (by omega)
    have l := last (i.1 b)
    rw [BitVec.xor_comm] at l
    rw [l]
    exact congrArg lo (byte _ g)))

section
variable {R : W} {xm xe i ym ye zm ze ret : W64} {h K : Heap} {regs : Defs} {X : HCtx}
variable {n m a r k j d u w : W64}

abbrev DInv := Inv 32 1 0x7068 0x7095 0x70b0
abbrev DLeft := left 0x7068 0x7095 0x70b0
abbrev DMeets (B : W64) (R : W) (z : W64) (h : Heap) (args : List W64) (n : Nat) : Post :=
  MeetsH D.cfg D.heads B D.call (fun vs h' => vs = [up R] ∧ h' = h) fun off vs K =>
    DInv R z h off vs K ∧ DLeft args h off vs K < n

/-- The invariant at the first head, where the heap is that of the caller. -/
def DOpen (args : List W64) (off : Nat) (vs : List W64) : Prop :=
  ∀ K, DInv (result asif_m64_pow_tie args) (args.getD 5 0#64) K off vs K

theorem d_prog1 (hs : X.specs = specs [] hs) (p : InvA 32 R zm h [n, a, r] K) :
    D.prog1.wpH X (DMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] 2000) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [n, a, r]) := by
  unfold D.prog1
  tie_start 32 hs p a zm words

theorem d_prog2 (hs : X.specs = specs [] hs) (p : InvB 32 R zm h [m, a, r, u, w] K) :
    D.prog2.wpH X (DMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (1000 + m.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [m, a, r, u, w])
      := by
  unfold D.prog2
  tie_first 32 hs p u a words

theorem d_prog3 (hs : X.specs = specs [] hs) (p : InvC 32 R zm h [k, r, u, w] K) :
    D.prog3.wpH X (DMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (564 - k.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [k, r, u, w])
      := by
  unfold D.prog3
  tie_second 32 1 hs p w zm words

theorem d_prog4 (hs : X.specs = specs [] hs) (p : InvD 32 1 R h [j, d, u, w] K) :
    D.prog4.wpH X (DMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (300 - j.toNat)) K
      ((Defs.start regs ret D.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [j, d, u, w])
      := by
  unfold D.prog4
  tie_third 32 hs p R j u w
abbrev FInv := Inv 8 1 0x68ac 0x68d9 0x68f4
abbrev FLeft := left 0x68ac 0x68d9 0x68f4
abbrev FMeets (B : W64) (R : W) (z : W64) (h : Heap) (args : List W64) (n : Nat) : Post :=
  MeetsH F.cfg F.heads B F.call (fun vs h' => vs = [up R] ∧ h' = h) fun off vs K =>
    FInv R z h off vs K ∧ FLeft args h off vs K < n

/-- The invariant at the first head, where the heap is that of the caller. -/
def FOpen (args : List W64) (off : Nat) (vs : List W64) : Prop :=
  ∀ K, FInv (result asif_m64_powf_tie args) (args.getD 5 0#64) K off vs K

theorem f_prog1 (hs : X.specs = specs [] hs) (p : InvA 8 R zm h [n, a, r] K) :
    F.prog1.wpH X (FMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] 2000) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [n, a, r]) := by
  unfold F.prog1
  tie_start 8 hs p a zm words

theorem f_prog2 (hs : X.specs = specs [] hs) (p : InvB 8 R zm h [m, a, r, u, w] K) :
    F.prog2.wpH X (FMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (1000 + m.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [m, a, r, u, w])
      := by
  unfold F.prog2
  tie_first 8 hs p u a words

theorem f_prog3 (hs : X.specs = specs [] hs) (p : InvC 8 R zm h [k, r, u, w] K) :
    F.prog3.wpH X (FMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (564 - k.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [k, r, u, w])
      := by
  unfold F.prog3
  tie_second 8 1 hs p w zm words

theorem f_prog4 (hs : X.specs = specs [] hs) (p : InvD 8 1 R h [j, d, u, w] K) :
    F.prog4.wpH X (FMeets X.base R zm h [xm, xe, i, ym, ye, zm, ze] (300 - j.toNat)) K
      ((Defs.start regs ret F.call.args [xm, xe, i, ym, ye, zm, ze]).loop 128 [j, d, u, w])
      := by
  unfold F.prog4
  tie_third 8 hs p R j u w
end

end PowTie

open PowTie in
attribute [local irreducible] Prog.wp Prog.wpH in
/-- **The machine code of `asif_m64_pow_tie` is right.** This assumes what `Library` says about the
C library. -/
theorem pow_tie {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.pow_tie Calls64.asif_m64_pow_tie) := by
  have l : Lifted (X64.hcfg [] hs (Math64.pow_tie Calls64.asif_m64_pow_tie).heap.call D.heads.cut)
      200 (Math64.pow_tie Calls64.asif_m64_pow_tie).heap.call D.heads D.prog D.pieces := D.lifted
  refine X64.fn_of_heap ?_
  refine hfn_of_loops (c := (Math64.pow_tie Calls64.asif_m64_pow_tie).heap) l
    (fun args h off vs K => DInv (result asif_m64_pow_tie args) (args.getD 5 0#64) h off vs K)
    (fun args h => DLeft args h) ?_ ?_
  · intro X K args regs ret rom hs hl hp
    have g := d_first (J := DOpen) (fun _ _ _ _ _ _ _ _ _ _ eq few le _ => ⟨eq, few, le, rfl⟩)
      X.toCtx args regs ret rom (congrArg Specs.fn hs) (congrArg Specs.pre hs) hl hp
    exact no_heap (I := fun off vs K' => DInv (result asif_m64_pow_tie args) (args.getD 5 0#64)
      K off vs K') (fun off vs q => q K) g
  · loop_pieces
    all_goals
      intro X h K args regs ret hs hl _ vs hv p
      match args, hl with
      | [xm, xe, i, ym, ye, zm, ze], _ => ?_
    · match vs, hv with
      | [n, a, r], _ => exact d_prog1 hs p
    · match vs, hv with
      | [m, a, r, u, w], _ => exact d_prog2 hs p
    · match vs, hv with
      | [k, r, u, w], _ => exact d_prog3 hs p
    · match vs, hv with
      | [j, d, u, w], _ => exact d_prog4 hs p

open PowTie in
attribute [local irreducible] Prog.wp Prog.wpH in
/-- **The machine code of `asif_m64_powf_tie` is right.** This assumes what `Library` says about the
C library. -/
theorem powf_tie {E : Env} {Ab : State → Prop} :
    X64.Fn E Ab (Math64.powf_tie Calls64.asif_m64_powf_tie) := by
  have l : Lifted (X64.hcfg [] hs (Math64.powf_tie Calls64.asif_m64_powf_tie).heap.call F.heads.cut)
      200 (Math64.powf_tie Calls64.asif_m64_powf_tie).heap.call F.heads F.prog F.pieces := F.lifted
  refine X64.fn_of_heap ?_
  refine hfn_of_loops (c := (Math64.powf_tie Calls64.asif_m64_powf_tie).heap) l
    (fun args h off vs K => FInv (result asif_m64_powf_tie args) (args.getD 5 0#64) h off vs K)
    (fun args h => FLeft args h) ?_ ?_
  · intro X K args regs ret rom hs hl hp
    have g := f_first (J := FOpen) (fun _ _ _ _ _ _ _ _ _ _ eq few le _ => ⟨eq, few, le, rfl⟩)
      X.toCtx args regs ret rom (congrArg Specs.fn hs) (congrArg Specs.pre hs) hl hp
    exact no_heap (I := fun off vs K' => FInv (result asif_m64_powf_tie args) (args.getD 5 0#64)
      K off vs K') (fun off vs q => q K) g
  · loop_pieces
    all_goals
      intro X h K args regs ret hs hl _ vs hv p
      match args, hl with
      | [xm, xe, i, ym, ye, zm, ze], _ => ?_
    · match vs, hv with
      | [n, a, r], _ => exact f_prog1 hs p
    · match vs, hv with
      | [m, a, r, u, w], _ => exact f_prog2 hs p
    · match vs, hv with
      | [k, r, u, w], _ => exact f_prog3 hs p
    · match vs, hv with
      | [j, d, u, w], _ => exact f_prog4 hs p

end AsIf.X86.Machine64
