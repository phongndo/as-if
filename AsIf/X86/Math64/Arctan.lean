import AsIf.Machine.Math64.Arctan
import AsIf.X86.Math64.Copy
import AsIf.X86.Math64.DivLimb
import AsIf.X86.Math64.Free
import AsIf.X86.Math64.Limbs
import AsIf.X86.Math64.Sub
import AsIf.X86.Math64.Whole

/-!
The bytes of `asif_m64_arctan` in the x86-64 image keep the contract `Arctan`: the code sums the
series of the source into the array `s`, and gives the heap back otherwise. `right` proves this from
the contracts of the functions that it calls.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.Arctan

namespace Arctan

set_option maxRecDepth 100000

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Whole.callee Calls64.asif_m64_whole, DivLimb.callee Calls64.asif_m64_div_limb,
  Sub.callee Calls64.asif_m64_sub, Copy.callee Calls64.asif_m64_copy,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.Arctan.callee Calls64.asif_m64_arctan

/-- The registers at the loop: the own array in `r13`, the number of terms to do in `r14`, and the
next divisor in `rbp`. -/
def head : Head where
  vars := [(13, .word, 64), (14, .word, 64), (5, .word, 64)]
  regs := [(3, .node 1), (4, .plus 4 (2^64-56)), (15, .node 6), (12, .node 7)]
  saved := [(0, .node 127), (2^64-8, .node 5), (2^64-16, .node 15), (2^64-24, .node 14),
    (2^64-32, .node 13), (2^64-40, .node 12), (2^64-48, .node 3)]

def heads : Heads := [(0x186c, head)]
abbrev cfg : Cfg := X64.hcfg [] callees self.call heads.cut

machine_literal first := cfg.prog self.call.args 100
machine_literal body := run cfg 100 0x186c (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [s, q2, terms, n], [t, c, d] => Going h s q2 terms n t c d K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (e : X.specs = HeapCalls.specs [] callees) (h : Heap)
    (s q2 terms n ret : W64) (regs : Defs) (p : Arctan.pre [s, q2, terms, n] h) :
    first.wpH X (MeetsH cfg heads X.base self.call (Arctan.post [s, q2, terms, n] h)
      (Inv [s, q2, terms, n] h)) h
      (Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)] [s, q2, terms, n]) := by
  obtain ⟨a, n0, q0, lt⟩ := p
  have v := (Blocks.start h).borrow a n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  wp_call1 e (Limbs.on v (n := n) rfl n0) => t ⟨t0, v⟩
  wp_call0 e (Whole.on v 0 (c := 0#64) (n := n) rfl (by simp) n0) => v
  wp_branch
  · rename_i z
    wp_vals
    have z0 := Limb.zero_iff.1 z
    wp_call0 e (Free.on v 1 rfl t0) => v
    subst hQ
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [v.back, result Heap.words_length lt, z0]
    rfl
  · rename_i z
    wp_vals
    have z0 := Limb.zero_ne.1 z
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    exact Going.first z0 ⟨t0, v⟩

theorem body_wp (X : HCtx) (e : X.specs = HeapCalls.specs [] callees) (h K : Heap)
    (s q2 terms n ret t c d : W64) (regs : Defs) (p : Arctan.pre [s, q2, terms, n] h)
    (inv : Inv [s, q2, terms, n] h 0x186c [t, c, d] K) :
    body.wpH X (MeetsH cfg heads X.base self.call (Arctan.post [s, q2, terms, n] h)
      fun off us K' => Inv [s, q2, terms, n] h off us K' ∧
        left [s, q2, terms, n] h off us K' < left [s, q2, terms, n] h 0x186c [t, c, d] K) K
      ((Defs.start regs ret [(7, .word), (6, .word), (2, .word), (1, .word)]
        [s, q2, terms, n]).loop 128 [t, c, d]) := by
  obtain ⟨a, n0, q0, lt⟩ := p
  obtain ⟨k, kt, hc, rfl, t0, v⟩ := inv
  have ⟨l1, l2⟩ := sums_length (l := h.words 8 s.toNat n.toNat) (q2 := q2) (N := terms.toNat)
    Heap.words_length k
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body
  wp_call0 e (Whole.on v 1 (c := 1#64) (n := n) rfl l1 n0) => v
  wp_call1 e (DivLimb.on v 1 (d := BitVec.ofNat 64 (2*(terms.toNat - 1 - k) + 1)) (n := n) rfl
    (by simp [l1]) odd) => u ⟨-, v⟩
  wp_call1 e (DivLimb.on v 0 (d := q2) (n := n) rfl l2 q0) => u ⟨-, v⟩
  wp_call1 e (Sub.on v 1 (n := n) rfl (by simp [l1]) (v.source 0 rfl (by decide) (by simp [l2])))
    => u ⟨-, v⟩
  wp_call0 e (Copy.on v 0 (n := n) rfl (by simp [l2]) (v.source 1 rfl (by decide) (by simp [l1])))
    => v
  have w : Heaps h s q2 terms.toNat n t (k+1) _ := ⟨t0, v⟩
  wp_branch
  · rename_i z
    wp_vals
    rw [less_one] at z
    have r := Going.next kt hc (x86_on.1 z) w
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [less_one, less_two]
    exact r
  · rename_i z
    wp_vals
    rw [less_one] at z
    have r := last kt hc (x86_off.1 z)
    wp_call0 e (Free.on v 1 rfl t0) => v
    subst hQ
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [v.back, result Heap.words_length lt, ← r]
    rfl

/-- **The machine code of `asif_m64_arctan` is right**, if that of its callees is. -/
theorem right {E : Env} {Ab : State → Prop} (hs : ∀ d ∈ callees, X64.HFn E Ab d) :
    X64.HFn E Ab self := by
  refine X64.hfn_cut (l := []) (H := heads) (q := fun _ => body) Nat.lt_wfRel.wf Inv left first.eq
    (by decide +kernel) ?_ rfl (fun _ m => nomatch m) hs ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl p
    match args, hl with
    | [s, q2, terms, n], _ => exact first_wp X e K s q2 terms n ret regs p
  · intro X h K args regs ret _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [s, q2, terms, n], _, [t, c, d], _ =>
      exact body_wp X e h K s q2 terms n ret t c d regs p inv

end Arctan

@[inherit_doc Arctan.right]
theorem arctan {E : Env} {Ab : State → Prop} :
    X64.HFn E Ab (Machine.Arctan.callee Calls64.asif_m64_arctan) :=
  Arctan.right fun d hd => by
    simp only [Arctan.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact whole E Ab
    · exact div_limb
    · exact sub E Ab
    · exact copy E Ab
    · exact free

end AsIf.X86.Machine64
