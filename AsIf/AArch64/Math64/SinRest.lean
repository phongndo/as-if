import AsIf.Machine.Math64.BlockCalls
import AsIf.Machine.Math64.Series
import AsIf.AArch64.Math64.Tail

/-!
The bytes of `asif_m64_sin_rest` in the AArch64 image keep the contract `SinRest`: the code writes the
result of the source function of this name into the array `r`, and gives the heap back otherwise.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

variable {E : Env} {Ab : State → Prop}

namespace SinRest

def callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs, Mul.callee Calls64.asif_m64_mul,
  Part.callee Calls64.asif_m64_part, Tail.callee Calls64.asif_m64_tail,
  DivLimb.callee Calls64.asif_m64_div_limb, Free.callee Calls64.asif_m64_free]

def self : HCallee := Machine.SinRest.callee Calls64.asif_m64_sin_rest

machine_literal prog := (A64.hcfg [] callees self.call).prog self.call.args 100

/-- **The machine code of `asif_m64_sin_rest` is right**, if that of its callees is. -/
theorem right (hs : ∀ d ∈ callees, A64.HFn E Ab d) : A64.HFn E Ab self := by
  refine A64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) hs ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [r, t, n], _ => ?_
  obtain ⟨a, at', ap, n0, n1⟩ := hp
  have w2 := twice n1
  have lw := below n0
  have v := (Blocks.start K).borrow a n0 (fun _ m => nomatch m)
  have kt {bs K' i} (v : Blocks K bs K') (o : ∀ b ∈ bs, b.own = false →
      Apart b.pos b.size t.toNat (8*n.toNat)) := v.kept (i := i) at' n0 o
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [self, Machine.SinRest.callee, Calls64.asif_m64_sin_rest, A64.call]
  wp_call1 e (Limbs.on v (n := n) rfl n0) => q ⟨q0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => w ⟨w0, v⟩
  wp_call1 e (Limbs.on v (n := n) rfl n0) => u ⟨u0, v⟩
  wp_call1 e (Limbs.on v (n := n + n) w2 (by omega)) => d ⟨d0, v⟩
  · wp_args
    exact shl_one n
  wp_call0 e (Mul.on v 4 (n := n) rfl (by simp) (kt v (by simpa [Block.size] using ap))
    (kt v (by simpa [Block.size] using ap))) => v
  wp_call0 e (Part.on v 1 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) lw (by omega)) => v
  wp_call0 e (Tail.on v 2 (e := 3#64) (n := n) rfl (by simp) (v.source 1 rfl (by decide)
    (by simp)) n0 n1 (by decide)) => v
  wp_call0 e (Mul.on v 4 (n := n) rfl (by simp) (kt v (by simpa [Block.size] using ap))
    (v.source 1 rfl (by decide) (by simp))) => v
  wp_call0 e (Part.on v 3 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) lw (by omega)) => v
  wp_call1 e (DivLimb.on v 3 (d := 6#64) (n := n) rfl (by simp) (by decide)) => c ⟨-, v⟩
  wp_call0 e (Mul.on v 4 (n := n) rfl (by simp) (v.source 3 rfl (by decide) (by simp))
    (v.source 2 rfl (by decide) (by simp))) => v
  wp_call0 e (Part.on v 0 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) lw (by omega)) => v
  wp_call0 e (Free.on v 1 rfl q0) => v
  wp_call0 e (Free.on v 1 rfl w0) => v
  wp_call0 e (Free.on v 1 rfl u0) => v
  wp_call0 e (Free.on v 1 rfl d0) => v
  subst hQ
  refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
  rw [v.back]
  rfl

end SinRest

@[inherit_doc SinRest.right]
theorem sin_rest : A64.HFn E Ab (Machine.SinRest.callee Calls64.asif_m64_sin_rest) :=
  SinRest.right fun d hd => by
    simp only [SinRest.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact limbs
    · exact mul
    · exact part E Ab
    · exact tail
    · exact div_limb
    · exact free

end AsIf.AArch64.Machine64
