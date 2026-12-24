import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.HeapLoop
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.DivLimb
import AsIf.GPU.PTX64.Math64.Sub
import AsIf.GPU.PTX64.Math64.Whole
import AsIf.Machine.Math64.Arctan

/-!
The PTX text of `asif_m64_arctan`: it sums the series of the source into the array `s`, and gives
back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- The own array, the next divisor and the number of terms to do.
ptx_heap_lift asif_m64_arctan [(0x15, {
    vars := [(144, .word, 64), (152, .word, 64), (156, .word, 64)]
    regs := [(64, .node 64), (132, .node 0), (136, .node 8), (140, .node 24), (475, .node 65)] })]

namespace Arctan

open Progs.asif_m64_arctan AsIf.Machine.Arctan

abbrev spec : HSpec := HSpecs.asif_m64_arctan
abbrev call : Call := Lib.asif_m64_arctan.hcall spec

/-- What the calls do. -/
abbrev Calls (X : HCtx) : Prop := X.specs = HeapCalls.specs (callees Lib.asif_m64_arctan.keep 0 [])
  (hcallees Lib.asif_m64_arctan.keep 0 [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
    Lib.asif_m64_whole.hcallee HSpecs.asif_m64_whole,
    Lib.asif_m64_div_limb.hcallee HSpecs.asif_m64_div_limb,
    Lib.asif_m64_sub.hcallee HSpecs.asif_m64_sub,
    Lib.asif_m64_copy.hcallee HSpecs.asif_m64_copy,
    Lib.asif_m64_free.hcallee HSpecs.asif_m64_free])

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [s, q2, terms, n], [t, d, c] => t.toNat % 8 = 0 ∧ Going h s q2 terms n t c d K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

theorem first_wp (X : HCtx) (e : Calls X) (h : Heap) (s q2 terms n ret : W64) (regs : Defs)
    (p : spec.pre [s, q2, terms, n] h) :
    first.wpH X (MeetsH cfg heads X.base call (Arctan.post [s, q2, terms, n] h)
      (Inv [s, q2, terms, n] h)) h (Defs.start regs ret spec.args [s, q2, terms, n]) := by
  obtain ⟨⟨a, n0, q0, lt⟩, s8, -⟩ := p
  have v := (Blocks.start h).borrow a n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  repeat wp_step
  heap_call e [⟨t0, t8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Whole.on v 0 (c := 0#64) (n := n) rfl (by simp) n0
  wp_branch
  · rename_i z
    wp_vals
    have z0 : terms = 0#64 := Limb.zero_iff.1 z
    ptx_call e v := Free.on v 1 rfl t0
    subst hQ
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [v.back, result Heap.words_length lt, z0]
    rfl
  · rename_i z
    wp_vals
    have z0 : terms ≠ 0#64 := Limb.zero_ne.1 z
    repeat wp_step
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    rw [less_one]
    exact ⟨t8, Going.first z0 ⟨t0, v⟩⟩

theorem body_wp (X : HCtx) (e : Calls X) (h K : Heap) (s q2 terms n ret t d c : W64) (regs : Defs)
    (p : spec.pre [s, q2, terms, n] h) (inv : Inv [s, q2, terms, n] h 0x15 [t, d, c] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Arctan.post [s, q2, terms, n] h)
      fun off us K' => Inv [s, q2, terms, n] h off us K' ∧
        left [s, q2, terms, n] h off us K' < left [s, q2, terms, n] h 0x15 [t, d, c] K) K
      ((Defs.start regs ret spec.args [s, q2, terms, n]).loop 128 [t, d, c]) := by
  obtain ⟨⟨a, n0, q0, lt⟩, s8, -⟩ := p
  obtain ⟨t8, k, kt, hc, rfl, t0, v⟩ := inv
  have ⟨l1, l2⟩ := sums_length (l := h.words 8 s.toNat n.toNat) (q2 := q2) (N := terms.toNat)
    Heap.words_length k
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body1
  repeat wp_step
  ptx_call e v := Whole.on v 1 (c := 1#64) (n := n) rfl l1 n0
  ptx_call e [⟨-, v⟩] := DivLimb.on v 1 (n := n)
    (d := BitVec.ofNat 64 (2*(terms.toNat - 1 - k) + 1)) rfl (by simp [l1]) odd
  ptx_call e [⟨-, v⟩] := DivLimb.on v 0 (d := q2) (n := n) rfl l2 q0
  ptx_call e [⟨-, v⟩] := Sub.on v 1 (n := n) rfl (by simp [l1])
    (v.source 0 rfl (by decide) (by simp [l2]))
  ptx_call e v := Copy.on v 0 (n := n) rfl (by simp [l2])
    (v.source 1 rfl (by decide) (by simp [l1]))
  have w : Heaps h s q2 terms.toNat n t (k+1) _ := ⟨t0, v⟩
  wp_branch
  all_goals
    rename_i z
    wp_vals
    rw [less_one] at z
  · have r := last kt hc (Limb.zero_iff.1 z)
    ptx_call e v := Free.on v 1 rfl t0
    subst hQ
    unfold Prog.wpH
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [v.back, result Heap.words_length lt, ← r]
    rfl
  · have r := Going.next kt hc (Limb.zero_ne.1 z) w
    subst hQ
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    rw [less_one, less_two]
    exact ⟨⟨t8, r.1⟩, r.2⟩

end Arctan

/-- **The PTX text of `asif_m64_arctan` keeps its contract**, if the functions that it calls do. -/
theorem Arctan.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (div_limb : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb)
    (sub : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_arctan HSpecs.asif_m64_arctan := by
  ptx_heap_start asif_m64_arctan [] Arctan.Inv Arctan.left
  · intro X K args regs ret _ _ e hl p
    match args, hl with
    | [s, q2, terms, n], _ => exact Arctan.first_wp X e K s q2 terms n ret regs p
  · intro X h K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [s, q2, terms, n], _, [t, d, c], _ =>
      exact Arctan.body_wp X e h K s q2 terms n ret t d c regs p inv

@[inherit_doc Arctan.right]
theorem arctan {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_arctan HSpecs.asif_m64_arctan :=
  Arctan.right h limbs whole div_limb sub copy free

end AsIf.GPU.PTX64.Machine64
