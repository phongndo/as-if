import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Series
import AsIf.X86.Math64.Arctan
import AsIf.X86.Math64.MulLimb

/-!
The bytes of `asif_m64_pi` in the x86-64 image compute `pi` as `16*atan(1/5) - 4*atan(1/239)`, with
the contracts of `asif_m64_arctan` and the functions on limbs.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

namespace Pi

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Arctan.callee Calls64.asif_m64_arctan, MulLimb.callee Calls64.asif_m64_mul_limb,
  DivLimb.callee Calls64.asif_m64_div_limb, Sub.callee Calls64.asif_m64_sub,
  Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.Pi.callee Calls64.asif_m64_pi

machine_literal prog := (X64.hcfg [] callees self.call).prog self.call.args 100

/-- **The machine code of `asif_m64_pi` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, X64.HFn E Ab d) : X64.HFn E Ab self := by
  refine X64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) hs ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [p, n], _ => ?_
  obtain ⟨a, n0, n1⟩ := hp
  have v := (Blocks.start K).borrow a n0 (fun _ m => nomatch m)
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [self, Machine.Pi.callee, Calls64.asif_m64_pi, X64.call]
  wp_call1 e (Limbs.on v (n := n) rfl n0) => u ⟨u0, v⟩
  wp_call0 e (Arctan.on v 0 (q2 := 25#64) (terms := n * 14#64) (n := n) rfl (by simp) n0
    (by decide) (by rw [Pi.terms14 n1]; omega)) => v
  · wp_args
    exact Pi.x86_terms n
  wp_call1 e (MulLimb.on v 0 (c := 16#64) (n := n) rfl (by simp)) => c ⟨-, v⟩
  wp_call1 e (DivLimb.on v 0 (d := 5#64) (n := n) rfl (by simp) (by decide)) => c ⟨-, v⟩
  wp_call0 e (Arctan.on v 1 (q2 := 57121#64) (terms := n * 5#64) (n := n) rfl (by simp) n0
    (by decide) (by rw [Pi.terms5 n1]; omega)) => v
  · wp_args
    exact Pi.lea5 n
  wp_call1 e (MulLimb.on v 1 (c := 4#64) (n := n) rfl (by simp)) => c ⟨-, v⟩
  wp_call1 e (DivLimb.on v 1 (d := 239#64) (n := n) rfl (by simp) (by decide)) => c ⟨-, v⟩
  wp_call1 e (Sub.on v 0 (n := n) rfl (by simp) (v.source 1 rfl (by decide) (by simp))) => c ⟨-, v⟩
  wp_call0 e (Free.on v 1 rfl u0) => v
  subst hQ
  refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
  rw [v.back, Pi.terms14 n1, Pi.terms5 n1]
  rfl

end Pi

@[inherit_doc Pi.right]
theorem pi : X64.HFn E Ab (Machine.Pi.callee Calls64.asif_m64_pi) :=
  Pi.right fun d hd => by
    simp only [Pi.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact arctan
    · exact mul_limb E Ab
    · exact div_limb
    · exact sub E Ab
    · exact free

end AsIf.X86.Machine64
