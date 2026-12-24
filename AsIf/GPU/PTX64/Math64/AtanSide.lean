import AsIf.GPU.PTX64.HeapCall
import AsIf.Machine.Math64.AtanSide
import AsIf.Machine.Math64.HyperAbove

/-!
The PTX text of `asif_m64_atan2_side` and `asif_m64_atanpi_side`. They give back all memory that
they take.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

/-- `setp.eq.b32` and `selp.b64`: `left` exchanges the two arrays. -/
theorem Atan2Side.pick {i a b c q : W64} (h : q = Tr.sel.eval c a b)
    (e : c = Bi.eq.eval ((Un.zext 32).eval i) 0#64) : q = cond (lo i != 0#32) b a := by
  rw [h, e]
  refine (congrArg (fun x => Tr.sel.eval x a b) (Machine.HyperAbove.eq_flag (lo i) 0#32)).trans ?_
  rw [Machine.HyperAbove.sel_flag, bne]
  cases lo i == 0#32 <;> rfl

/-- Both arrays are aligned. -/
theorem Atan2Side.eight (z : Bool) {a b : W64} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0) :
    (cond z a b).toNat % 8 = 0 := by cases z <;> assumption

ptx_hlift asif_m64_atan2_side

/-- The text of `asif_m64_atan2_side` keeps its contract, if the functions that it calls do. -/
theorem Atan2Side.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (sin_rest : HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest)
    (cos_rest : HFulfils W Lib.asif_m64_cos_rest HSpecs.asif_m64_cos_rest)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_atan2_side HSpecs.asif_m64_atan2_side := by
  ptx_hstart asif_m64_atan2_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [b, kb, a, ka, i, ym, yk, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have n1 := Nat.lt_trans n1 (show 2^56 < 2^57 by decide)
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_atan2_side.prog
  dsimp only [HSpecs.asif_m64_atan2_side, HSpec.on, Calls64.asif_m64_atan2_side, Spec.of]
  repeat wp_step
  heap_call e [⟨t0, t8, v⟩] := limbs_on v n0
  heap_call e [⟨s0, s8, v⟩] := limbs_on v n0
  heap_call e [⟨c0, c8, v⟩] := limbs_on v n0
  heap_call e [⟨o0, o8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Whole.on v 0 rfl (by limbs_len) n0
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e v := SinRest.on v 1 rfl (by limbs_len)
    (v.source 0 rfl (by decide) (by limbs_len)) n0 n1
  ptx_call e v := CosRest.on v 2 rfl (by limbs_len)
    (v.source 0 rfl (by decide) (by limbs_len)) n0 n1
  ptx_call e v := Whole.on v 3 rfl (by limbs_len) n0
  ptx_call e v := Shr.on v 3 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
  ptx_call e v := Shr.on v 2 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 1 rfl (by limbs_len)
  ptx_call e v := Shr.on v 1 rfl (by limbs_len)
  repeat wp_step
  rename_i d hd p hp q hq
  have t : d = Bi.eq.eval ((Un.zext 32).eval i) 0#64 := by
    clear v
    wp_inline
    rfl
  have hp := Atan2Side.pick hp t
  have hq := Atan2Side.pick hq t
  clear t
  subst hp hq
  have p8 := Atan2Side.eight (lo i != 0#32) t8 s8
  have q8 := Atan2Side.eight (lo i != 0#32) s8 t8
  ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by limbs_len)
    (v.source_if (lo i != 0#32) 0 1 rfl rfl (by decide) (by decide) (by limbs_len) (by limbs_len))
  ptx_call e [⟨-, v⟩] := Add.on v 2 rfl (by limbs_len)
    (v.source_if (lo i != 0#32) 1 0 rfl rfl (by decide) (by decide) (by limbs_len) (by limbs_len))
  blocks_list v
  ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 3 rfl (by decide) (by limbs_len))
    (v.source (i := 0) 2 rfl (by decide) (by limbs_len)) n0
  ptx_call e v := Free.on v 0 rfl t0
  ptx_call e v := Free.on v 0 rfl s0
  ptx_call e v := Free.on v 0 rfl c0
  ptx_call e v := Free.on v 0 rfl o0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    simp only [TanSide.lo_clear, TanSide.clear_up]
    unfold asif_m64_atan2_side
    cases lo i != 0#32 <;> rfl

ptx_hlift asif_m64_atanpi_side

/-- The text of `asif_m64_atanpi_side` keeps its contract, if the functions that it calls do. -/
theorem AtanpiSide.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (pi : HFulfils W Lib.asif_m64_pi HSpecs.asif_m64_pi)
    (whole : HFulfils W Lib.asif_m64_whole HSpecs.asif_m64_whole)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (sin_rest : HFulfils W Lib.asif_m64_sin_rest HSpecs.asif_m64_sin_rest)
    (cos_rest : HFulfils W Lib.asif_m64_cos_rest HSpecs.asif_m64_cos_rest)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (order : HFulfils W Lib.asif_m64_order HSpecs.asif_m64_order)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_atanpi_side HSpecs.asif_m64_atanpi_side := by
  ptx_hstart asif_m64_atanpi_side []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [b, kb, a, ka, ym, yk, n], _ => ?_
  obtain ⟨⟨n0, n1⟩, -⟩ := hp
  have n1 := Nat.lt_trans n1 (show 2^56 < 2^57 by decide)
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_atanpi_side.prog
  dsimp only [HSpecs.asif_m64_atanpi_side, HSpec.on, Calls64.asif_m64_atanpi_side, Spec.of]
  repeat wp_step
  heap_call e [⟨t0, t8, v⟩] := limbs_on v n0
  heap_call e [⟨s0, s8, v⟩] := limbs_on v n0
  heap_call e [⟨c0, c8, v⟩] := limbs_on v n0
  heap_call e [⟨o0, o8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Pi.on v 0 rfl (by limbs_len) n0 n1
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e v := SinRest.on v 1 rfl (by limbs_len)
    (v.source 0 rfl (by decide) (by limbs_len)) n0 n1
  ptx_call e v := CosRest.on v 2 rfl (by limbs_len)
    (v.source 0 rfl (by decide) (by limbs_len)) n0 n1
  ptx_call e v := Whole.on v 3 rfl (by limbs_len) n0
  ptx_call e v := Shr.on v 3 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 2 rfl (by limbs_len)
  ptx_call e v := Shr.on v 2 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by limbs_len)
  ptx_call e v := Shr.on v 0 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 1 rfl (by limbs_len)
  ptx_call e v := Shr.on v 1 rfl (by limbs_len)
  ptx_call e [⟨-, v⟩] := Add.on v 3 rfl (by limbs_len)
    (v.source 1 rfl (by decide) (by limbs_len))
  ptx_call e [⟨-, v⟩] := Add.on v 2 rfl (by limbs_len)
    (v.source 0 rfl (by decide) (by limbs_len))
  blocks_list v
  ptx_call e [⟨r, rfl⟩] := Order.on (v.source (i := 0) 3 rfl (by decide) (by limbs_len))
    (v.source (i := 0) 2 rfl (by decide) (by limbs_len)) n0
  ptx_call e v := Free.on v 0 rfl t0
  ptx_call e v := Free.on v 0 rfl s0
  ptx_call e v := Free.on v 0 rfl c0
  ptx_call e v := Free.on v 0 rfl o0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    rw [TanSide.clear_up]
    exact Sym.up_lt _
  · wp_vals
    simp only [TanSide.lo_clear, TanSide.clear_up]
    unfold asif_m64_atanpi_side
    rfl

end AsIf.GPU.PTX64.Machine64
