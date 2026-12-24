import AsIf.GPU.PTX64.HeapStart
import AsIf.Machine.Math64.LimbLoops

/-!
The three functions of kernels/ptx/math64/memory.ptx keep the contracts of `calloc`, `free` and
`abort` of the CPU proofs. `calloc` and `free` need `System W`: the assumptions about `malloc` and
`free` of the CUDA system calls. PTX has no `calloc`, so `asif_ptx_calloc` clears a block of
`malloc` itself. It returns 0 for limbs of another size than 8 bytes, and for 2^61 limbs or more.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

namespace Calloc

/-- The registers at the loop: the number of limbs to clear, the next one, and the block. -/
def head : Head where
  vars := [(148, .word, 64), (144, .word, 64), (140, .word, 64)]
  regs := [(localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(20, head)]
def cfg : Cfg := Lib.asif_ptx_calloc.hcfg [] [sysMalloc] Lib.asif_ptx_calloc.keep noTable
  heads.cut 10 (Lib.asif_ptx_calloc.hcall HSpecs.asif_ptx_calloc)

machine_literal first := cfg.prog HSpecs.asif_ptx_calloc.args 100
machine_literal body := run cfg 100 20 (head.state cfg)

/-- What `malloc` gives for `m` limbs: a block at `p` with any bytes `b`. -/
def block (h : Heap) (p : Nat) (m : Nat) (b : List W64) : Heap := (h.alloc p (8*m)).fill 1 p b

/-- The limbs of the block after `i` steps. -/
def cleared (h : Heap) (p m : Nat) (b : List W64) : Nat → List W64 :=
  copied ((block h p m b).words 8 p m) (limbs m)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [n, s], [c, q, p] => s = 8#64 ∧ p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 8*n.toNat ≤ 2^64 ∧
      h.Fresh p.toNat (8*n.toNat) ∧ ∃ i b, i < n.toNat ∧ c.toNat = n.toNat - i ∧
        q.toNat = p.toNat + 8*i ∧ b.length = 8*n.toNat ∧
        K = (block h p.toNat n.toNat b).fill 8 p.toNat (cleared h p.toNat n.toNat b i)
  | _, _ => False

/-- The number of limbs to clear. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat := (vs.getD 0 0).toNat

/-- Limbs over all bytes of a block: what was there before does not matter. -/
theorem fill_over {h : Heap} {j k p : Nat} {l l' : List W64} (e : j*l.length = k*l'.length) :
    (h.fill j p l).fill k p l' = h.fill k p l' := by
  refine Heap.ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x && span p (k*l'.length) x) _ (cond (h.wr x && span p (j*l.length) x) _ _) =
    cond _ _ _
  rw [e]
  cases h.wr x && span p (k*l'.length) x <;> rfl

theorem len (h : Heap) (p m : Nat) (b : List W64) : ((block h p m b).words 8 p m).length = m :=
  Heap.words_length

/-- After the last step the block is that of `calloc`. -/
theorem done {h : Heap} {p m : Nat} {b : List W64} (e : b.length = 8*m) :
    (block h p m b).fill 8 p (cleared h p m b m) = h.alloc p (8*m) := by
  have z : cleared h p m b m = limbs m := copy_eq (len h p m b) List.length_replicate
  rw [z, block, fill_over (by rw [e, limbs, List.length_replicate, Nat.one_mul]),
    ← Heap.alloc_words]
  exact Heap.fill_words (Nat.le_refl 8)

theorem fits {n s : W64} (z : (Bi.or.eval (Bi.ult.eval 0x1fffffffffffffff#64 n)
    (Bi.xor.eval (Bi.eq.eval s 8#64) 1#64) == 0#64) = true) : s = 8#64 ∧ n.toNat < 2^61 := by
  have t : ∀ a b : Bool, ((bit64 a ||| (bit64 b ^^^ 1#64)) == 0#64) = (!a && b) := by decide
  have z := (t (BitVec.ult 0x1fffffffffffffff#64 n) (s == 8#64)).symm.trans z
  simp only [Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    beq_iff_eq] at z
  exact ⟨z.2, by have := z.1; simp only [BitVec.toNat_ofNat] at this; omega⟩

/-- `setp.ne` with 0 and a branch. -/
theorem again (x : W64) : (Bi.xor.eval (Bi.eq.eval x 0#64) 1#64 == 0#64) = (x == 0#64) := by
  show (bit64 (x == 0#64) ^^^ 1#64 == 0#64) = _
  cases x == 0#64 <;> decide

theorem down {c : W64} (h : 0 < c.toNat) : (c + 18446744073709551615#64).toNat = c.toNat - 1 := by
  rw [BitVec.toNat_add]
  have := c.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem zero_limb (n i : Nat) : 0#64 = nth (limbs n) i := by
  unfold nth limbs
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- What `malloc` returns. -/
theorem got {K K' : Heap} {n p : W64} (bytes : (n <<< 3).toNat = 8 * n.toNat)
    (h : mallocPost 8 [n <<< 3] K [p] K') : p = 0#64 ∧ K' = K ∨
      p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧ p.toNat + 8*n.toNat ≤ 2^64 ∧ K.Fresh p.toNat (8*n.toNat) ∧
        ∃ b, b.length = 8*n.toNat ∧ K' = block K p.toNat n.toNat b := by
  rcases h with ⟨hp, hk⟩ | ⟨q, b, p0, hp, p8, room, hb, fresh, hk⟩
  · exact .inl ⟨List.singleton_inj.1 hp, hk⟩
  · cases List.singleton_inj.1 hp
    have e : ([n <<< 3].getD 0 0#64).toNat = 8 * n.toNat := bytes
    rw [e] at room hb fresh hk
    exact .inr ⟨p0, p8, room, fresh, b, hb, hk⟩

theorem aligned {q : W64} (h : q.toNat % 8 = 0) : Bi.eq.eval (Bi.and.eval q 7#64) 0#64 ≠ 0#64 := by
  have e : q &&& 7#64 = 0#64 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and]; exact (Nat.and_two_pow_sub_one_eq_mod q.toNat 3).trans h)
  show bit64 (q &&& 7#64 == 0#64) ≠ 0#64
  rw [e]; decide

/-- `calloc` gives this block. -/
theorem new {K : Heap} {n p : W64} (p0 : p ≠ 0#64) (p8 : p.toNat % 8 = 0)
    (room : p.toNat + 8*n.toNat ≤ 2^64) (fresh : K.Fresh p.toNat (8*n.toNat)) :
    HSpecs.asif_ptx_calloc.post [n, 8#64] K [p] (K.alloc p.toNat (8*n.toNat)) := by
  have e : 8*n.toNat = n.toNat * 8 := Nat.mul_comm _ _
  exact ⟨.inr ⟨p, p0, rfl, e ▸ room, e ▸ fresh, by rw [e]; rfl⟩, p8, trivial⟩

theorem right {W : World} (y : System W) :
    HFulfils W Lib.asif_ptx_calloc HSpecs.asif_ptx_calloc := by
  refine hfulfils_cut (align := 1) (calls := []) (hs := [sysMalloc]) (H := heads)
    (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_
    (by decide +kernel) .nil (.malloc y .nil) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ e hl _
    match args, hl with
    | [n, s], _ => ?_
    unfold first
    dsimp only [HSpecs.asif_ptx_calloc, HSpec.block]
    repeat wp_step
    wp_branch
    all_goals rename_i z
    · unfold Prog.wpH
      exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, .inl ⟨rfl, rfl⟩, rfl,
        trivial⟩
    obtain ⟨rfl, small⟩ : s = 8#64 ∧ n.toNat < 2^61 := by
      subst_vars
      exact fits z
    repeat wp_step
    have bytes : (n <<< 3).toNat = 8 * n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine Prog.heap1 e rfl [n <<< 3] ?_ trivial fun p K' po => ?_
    · wp_vals
      rfl
    repeat wp_step
    wp_branch
    all_goals rename_i z
    · unfold Prog.wpH
      have p0 : p = 0#64 := by
        subst_vars
        exact Limb.zero_iff.1 z
      rcases got bytes po with ⟨-, rfl⟩ | ⟨ne, -⟩
      · exact MeetsH.back rfl ⟨[0#64], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, .inl ⟨rfl, rfl⟩, rfl,
          trivial⟩
      · exact absurd p0 ne
    have p1 : 0 < p.toNat := by
      subst_vars
      exact Limb.zero_not.1 z
    rcases got bytes po with ⟨rfl, -⟩ | ⟨p0, p8, room, fresh, b, hb, rfl⟩
    · exact absurd p1 (Nat.lt_irrefl _)
    have fl := copy_fills (a := limbs n.toNat) (len K p.toNat n.toNat b)
    repeat wp_step
    wp_branch
    all_goals
      unfold Prog.wpH
      rename_i z
    · have n0 : n.toNat = 0 := by
        subst_vars
        exact congrArg BitVec.toNat (Limb.zero_iff.1 z)
      refine MeetsH.back rfl ⟨[p], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
      rw [show block K p.toNat n.toNat b = K.alloc p.toNat (8*n.toNat) from
        fl.start.trans (by rw [show (0 : Nat) = n.toNat from n0.symm]; exact done hb)]
      exact new p0 p8 room fresh
    · have n0 : 0 < n.toNat := by
        subst_vars
        exact Limb.zero_not.1 z
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨rfl, p0, p8, room, fresh, 0, b, n0, rfl, rfl, hb, fl.start⟩
  · intro X K₀ K args regs ret _ _ e hl _ d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [n, s], _, [c, q, p], _ => ?_
    obtain ⟨rfl, p0, p8, room, fresh, i, b, lt, hc, hq, hb, rfl⟩ := inv
    have fl := copy_fills (a := limbs n.toNat) (len K₀ p.toNat n.toNat b)
    unfold body
    dsimp only [HSpecs.asif_ptx_calloc, HSpec.block]
    repeat wp_step
    refine ⟨?_, ?_⟩
    · wp_vals
      exact aligned (by omega)
    have own : (block K₀ p.toNat n.toNat b).Array 8 p.toNat n.toNat true :=
      (Heap.alloc_array room true).fill
    refine Prog.put_at (p.toNat + 8*i) 0#64 hq rfl (own.get lt) ?_
    rw [show cleared K₀ p.toNat n.toNat b i = _ from rfl, cleared, fl.store lt (zero_limb _ _)]
    repeat wp_step
    wp_branch
    all_goals
      unfold Prog.wpH
      rename_i z
    · have z : c + 18446744073709551615#64 ≠ 0#64 := by
        subst_vars
        exact fun g => absurd ((again _).symm.trans z) (by rw [g]; decide)
      have dn := down (c := c) (by omega)
      have nz : (c + 18446744073709551615#64).toNat ≠ 0 := fun g => z (BitVec.eq_of_toNat_eq g)
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      refine ⟨⟨rfl, p0, p8, room, fresh, i+1, b, by omega, by omega, ?_, hb, rfl⟩, ?_⟩
      · rw [BitVec.toNat_add]
        simp only [BitVec.toNat_ofNat]
        omega
      · show (c + 18446744073709551615#64).toNat < c.toNat
        omega
    · have z : c + 18446744073709551615#64 = 0#64 := by
        subst_vars
        exact beq_iff_eq.1 ((again _).symm.trans z)
      have dn := down (c := c) (by omega)
      rw [z] at dn
      have last : i + 1 = n.toNat := by
        have : (0#64 : W64).toNat = 0 := rfl
        omega
      refine MeetsH.back rfl ⟨[p], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_⟩
      rw [last]
      exact (done hb).symm ▸ new p0 p8 room fresh

end Calloc

/-- **The PTX text of `asif_ptx_calloc` is right.** It returns 0, or the address of a new block of
zeros that is a multiple of 8. -/
theorem ptxCalloc {W : World} (y : System W) :
    HFulfils W Lib.asif_ptx_calloc HSpecs.asif_ptx_calloc := Calloc.right y

ptx_hlift asif_ptx_free

/-- **The PTX text of `asif_ptx_free` is right.** It calls `free` of the CUDA system calls. -/
theorem ptxFree {W : World} (y : System W) :
    HFulfils W Lib.asif_ptx_free HSpecs.asif_ptx_free := by
  ptx_hstart asif_ptx_free []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [p], _ =>
    unfold Progs.asif_ptx_free.prog
    refine Prog.heap0 e rfl [p] rfl hp fun K' po => ?_
    unfold Prog.wpH
    exact MeetsH.back rfl ⟨[], rfl, trivial, po⟩

ptx_hlift asif_ptx_abort

/-- **The PTX text of `asif_ptx_abort` is right**: `trap; exit;` ends the thread. -/
theorem ptxAbort {W : World} : HFulfils W Lib.asif_ptx_abort HSpecs.asif_ptx_abort := by
  ptx_hstart asif_ptx_abort []
  intro X K args regs ret _ _ e hl hp
  unfold Progs.asif_ptx_abort.prog
  refine ⟨?_, trivial⟩
  show X.pre theEnd []
  rw [show X.pre theEnd = _ from congrFun (congrArg Specs.pre e) theEnd]
  exact trivial

end AsIf.GPU.PTX64.Machine64
