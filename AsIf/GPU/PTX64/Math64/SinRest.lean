import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.Math64.Tail
import AsIf.Machine.Math64.Series

/-!
The PTX text of `asif_m64_sin_rest`. It writes the result of the source function into the array `r`
of the caller, and gives back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

ptx_hlift asif_m64_sin_rest

/-- The text of `asif_m64_sin_rest` keeps its contract, if the functions that it calls do. -/
theorem SinRest.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (mul : HFulfils W Lib.asif_m64_mul HSpecs.asif_m64_mul)
    (part : HFulfils W Lib.asif_m64_part HSpecs.asif_m64_part)
    (tail : HFulfils W Lib.asif_m64_tail HSpecs.asif_m64_tail)
    (div_limb : HFulfils W Lib.asif_m64_div_limb HSpecs.asif_m64_div_limb)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest := by
  ptx_hstart asif_m64_sin_rest []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [r, t, n], _ => ?_
  obtain ⟨⟨a, at', ap, n0, n1⟩, r8, t8, -⟩ := hp
  have w2 : (Bi.shl.eval n 1#64).toNat = 2*n.toNat := by rw [shl_one, twice n1]
  have v := (Blocks.start K).borrow a n0 (fun _ m => nomatch m)
  have kt {bs K' i} (v : Blocks K bs K') (o : ∀ b ∈ bs, b.own = false →
      Apart b.pos b.size t.toNat (8*n.toNat)) := v.kept (i := i) at' n0 o
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_sin_rest.prog
  dsimp only [HSpecs.asif_m64_sin_rest, HSpec.on, Calls64.asif_m64_sin_rest, Spec.of]
  repeat wp_step
  heap_call e [⟨q0, q8, v⟩] := limbs_on v n0
  heap_call e [⟨w0, w8, v⟩] := limbs_on v n0
  heap_call e [⟨u0, u8, v⟩] := limbs_on v n0
  rename_i m hm
  subst hm
  heap_call e [⟨d0, d8, v⟩] := limbs_on v (by rw [w2]; omega)
  rw [w2] at v
  clear w2
  blocks_list v
  ptx_call e v := Mul.on v 4 (n := n) rfl (by simp) (kt v (by simpa [Block.size] using ap))
    (kt v (by simpa [Block.size] using ap))
  ptx_call e v := Part.on v 1 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) (below n0) (by omega)
  ptx_call e v := Tail.on v 2 (e := 3#64) (n := n) rfl (by simp)
    (v.source 1 rfl (by decide) (by simp)) n0 n1 (by decide)
  ptx_call e v := Mul.on v 4 (n := n) rfl (by simp) (kt v (by simpa [Block.size] using ap))
    (v.source 1 rfl (by decide) (by simp))
  ptx_call e v := Part.on v 3 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) (below n0) (by omega)
  ptx_call e [⟨-, v⟩] := DivLimb.on v 3 (d := 6#64) (n := n) rfl (by simp) (by decide)
  ptx_call e v := Mul.on v 4 (n := n) rfl (by simp) (v.source 3 rfl (by decide) (by simp))
    (v.source 2 rfl (by decide) (by simp))
  ptx_call e v := Part.on v 0 (s := n + 0xffffffffffffffff#64) (n := n) rfl (by simp)
    (v.source 4 rfl (by decide) (by simp; rfl)) (below n0) (by omega)
  ptx_call e v := Free.on v 1 rfl q0
  ptx_call e v := Free.on v 1 rfl w0
  ptx_call e v := Free.on v 1 rfl u0
  ptx_call e v := Free.on v 1 rfl d0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
  rw [v.back]
  rfl

@[inherit_doc SinRest.right]
theorem sin_rest {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest :=
  SinRest.right h limbs mul part (tail h limbs free) div_limb free

end AsIf.GPU.PTX64.Machine64
