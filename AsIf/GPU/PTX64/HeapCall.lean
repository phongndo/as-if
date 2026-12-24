import AsIf.GPU.PTX64.HSpecs
import AsIf.Machine.Math64.LimbBlocks
import AsIf.Machine.Math64.LnSideSearch
import AsIf.Machine.Math64.TanSide

/-!
Calls of functions with a heap in the PTX library.

`HSpec.on` adds to a contract of the CPUs that the addresses among the arguments are aligned.
`ptx_call` is `heap_call` for these contracts, with the same lemmas `NAME.on` of the CPUs. It finds
the alignment among the hypotheses. `limbs_on` is for a call of `asif_m64_limbs`: use `heap_call`
with it, and it gives the alignment of the new array.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

section
variable {X : HCtx} {Q : Post} {l : Callees} {hs : HCallees} {g i : Nat} {a : List Val} {k : Prog}
  {K : Heap} {ρ : Defs} {f : Call} {s : Spec} {c : Call → Machine.HCallee} {ptrs : List Nat}

/-- `Prog.call0` for a contract `HSpec.on s c ptrs`. -/
theorem call0 {S : Heap → Prop} (e : X.specs = HeapCalls.specs l hs)
    (hd : hs.look g = some ⟨f, (HSpec.on s c ptrs).pre, (HSpec.on s c ptrs).post⟩)
    (args : List W64) (ha : a.map (·.eval X.base ρ) = args) (p : Eights args ptrs)
    (t : (c ⟨0, s.args, s.res, 0, [], true, false⟩).pre args K ∧
      ∀ K', (c ⟨0, s.args, s.res, 0, [], true, false⟩).post args K [] K' → S K')
    (h : ∀ K', S K' → k.wpH X Q K' ρ) : (Prog.heap g a i 0 k).wpH X Q K ρ :=
  Prog.call0 e hd args ha ⟨⟨t.1, p⟩, t.2⟩ h

/-- `Prog.call1` in the same way. -/
theorem call1 {S : W64 → Heap → Prop} (e : X.specs = HeapCalls.specs l hs)
    (hd : hs.look g = some ⟨f, (HSpec.on s c ptrs).pre, (HSpec.on s c ptrs).post⟩)
    (args : List W64) (ha : a.map (·.eval X.base ρ) = args) (p : Eights args ptrs)
    (t : (c ⟨0, s.args, s.res, 0, [], true, false⟩).pre args K ∧
      ∀ v K', (c ⟨0, s.args, s.res, 0, [], true, false⟩).post args K [v] K' → S v K')
    (h : ∀ v K', S v K' → k.wpH X Q K' (ρ.set i v)) : (Prog.heap g a i 1 k).wpH X Q K ρ :=
  Prog.call1 e hd args ha ⟨⟨t.1, p⟩, t.2⟩ h

end

/-- The addresses are aligned by hypotheses. -/
macro "eights" : tactic => `(tactic|
  repeat first | exact trivial | assumption | refine And.intro ?_ ?_)

/-- `ptx_call` is `heap_call` for the contracts of `HSpecs`. The addresses among the arguments have
to be aligned by hypotheses. -/
syntax "ptx_call " ident ident " := " term : tactic
syntax "ptx_call " ident " [" rcasesPat "]" " := " term : tactic

macro_rules
  | `(tactic| ptx_call $e $v := $t) => `(tactic| (
      refine call0 (S := ?S) $e rfl ?args ?ha ?hp ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case hp => eights
      case ht => exact $t
      clear $v
      intro K' $v:ident
      blocks_list $v
      repeat wp_step))
  | `(tactic| ptx_call $e [$q] := $t) => `(tactic| (
      refine call1 (S := ?S) $e rfl ?args ?ha ?hp ?ht ?hk
      case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
      case hp => eights
      case ht => exact $t
      intro u K' p
      obtain $q := p
      repeat wp_step))

/-- A new array is aligned. -/
theorem limbs_on {h K : Heap} {bs : List Block} {n : W64} (v : Blocks h bs K) (n0 : 0 < n.toNat) :
    HSpecs.asif_m64_limbs.pre [n] K ∧ ∀ u K', HSpecs.asif_m64_limbs.post [n] K [u] K' →
      u ≠ 0#64 ∧ u.toNat % 8 = 0 ∧ Blocks h (bs ++ [⟨u.toNat, limbs n.toNat, true⟩]) K' :=
  have t := Limbs.on v rfl n0
  ⟨⟨t.1, trivial⟩, fun u K' p => ⟨(t.2 u K' p.1).1, p.2.1, (t.2 u K' p.1).2⟩⟩

/-- `setp.ne` for a result of 32 bits and `bra` if it is not 0. -/
theorem again32 (s : W) : (Bi.xor.eval (Bi.eq.eval ((Un.zext 32).eval (up s)) 0#64) 1#64 == 0#64) =
    (s == 0#32) :=
  (LnSearch.x86_again _).trans (Doubling.arm_again s)

end AsIf.GPU.PTX64.Machine64
