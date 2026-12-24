import AsIf.Machine.Math64.AtanSide
import AsIf.Machine.Math64.LimbSteps
import AsIf.AArch64.Calls64

/-!
The bytes of `atan2_side`, `atanpi_side`, `atan2_above` and `atanpi_above` in the image for Apple
silicon.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

namespace AtanSide

set_option maxRecDepth 100000

/-- What both comparisons call. -/
abbrev callees : HCallees := [
  Limbs.callee Calls64.asif_m64_limbs, Whole.callee Calls64.asif_m64_whole,
  Shr.callee Calls64.asif_m64_shr, SinRest.callee Calls64.asif_m64_sin_rest,
  CosRest.callee Calls64.asif_m64_cos_rest, MulLimb.callee Calls64.asif_m64_mul_limb,
  Add.callee Calls64.asif_m64_add, Order.callee Calls64.asif_m64_order,
  Free.callee Calls64.asif_m64_free]

abbrev atan2 : HCallee := Atan2Side.callee Calls64.asif_m64_atan2_side
abbrev atanpi : HCallee := AtanpiSide.callee Calls64.asif_m64_atanpi_side

machine_literal prog2 := (A64.hcfg [] callees atan2.call).prog atan2.call.args 300
machine_literal progPi := (A64.hcfg [] (Pi.callee Calls64.asif_m64_pi :: callees) atanpi.call).prog
  atanpi.call.args 300

theorem _root_.AsIf.AArch64.Machine64.atan2_side {E : Env} {Ab : State → Prop}
    (calls : ∀ d ∈ AtanSide.callees, A64.HFn E Ab d) :
    A64.HFn E Ab (Atan2Side.callee Calls64.asif_m64_atan2_side) := by
  refine A64.hfn_line prog2.eq (by decide +kernel) rfl (fun _ m => nomatch m) calls ?_
  intro X h args regs ret rom e hl hp
  match args, hl with
  | [b, kb, a, ka, i, ym, yk, n], _ => ?_
  obtain ⟨n0, hn⟩ : 0 < n.toNat ∧ n.toNat < 2^56 := hp
  have hn : n.toNat < 2^57 := by omega
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog2
  dsimp only [atan2, Atan2Side.callee, Calls64.asif_m64_atan2_side, A64.call]
  have v := Blocks.start h
  limb_new e v t t0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v s s0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v c c0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v o o0 [n] := Limbs.on (n := n) v rfl n0
  limb_call e v [t, ym, n] := Whole.on (n := n) (c := ym) v 0 rfl (by limb_len) n0
  limb_call e v [t, n, up (lo yk)] := Shr.on (n := n) (s := up (lo yk)) v 0 rfl (by limb_len)
  limb_call e v [s, t, n] := SinRest.on (n := n) v 1 rfl (by limb_len)
    (v.source 0 rfl (by decide) (by limb_len)) n0 hn
  limb_call e v [c, t, n] := CosRest.on (n := n) v 2 rfl (by limb_len)
    (v.source 0 rfl (by decide) (by limb_len)) n0 hn
  limb_call e v [o, b, n] := Whole.on (n := n) (c := b) v 3 rfl (by limb_len) n0
  limb_call e v [o, n, up (lo kb)] := Shr.on (n := n) (s := up (lo kb)) v 3 rfl (by limb_len)
  limb_call1 e v [c, n, b] := MulLimb.on (n := n) (c := b) v 2 rfl (by limb_len)
  limb_call e v [c, n, up (lo kb)] := Shr.on (n := n) (s := up (lo kb)) v 2 rfl (by limb_len)
  limb_call1 e v [t, n, a] := MulLimb.on (n := n) (c := a) v 0 rfl (by limb_len)
  limb_call e v [t, n, up (lo ka)] := Shr.on (n := n) (s := up (lo ka)) v 0 rfl (by limb_len)
  limb_call1 e v [s, n, a] := MulLimb.on (n := n) (c := a) v 1 rfl (by limb_len)
  limb_call e v [s, n, up (lo ka)] := Shr.on (n := n) (s := up (lo ka)) v 1 rfl (by limb_len)
  limb_call1 e v [o, cond (lo i != 0#32) t s, n] := Add.on (n := n) v 3 rfl (by limb_len)
    (v.source_if (lo i != 0#32) 0 1 rfl rfl (by decide) (by decide) (by limb_len) (by limb_len))
  limb_call1 e v [c, cond (lo i != 0#32) s t, n] := Add.on (n := n) v 2 rfl (by limb_len)
    (v.source_if (lo i != 0#32) 1 0 rfl rfl (by decide) (by decide) (by limb_len) (by limb_len))
  repeat wp_step
  have q := Order.on (a := o) (b := c) (n := n) (v.source (i := 0) 3 rfl (by decide) (by limb_len))
    (v.source (i := 0) 2 rfl (by decide) (by limb_len)) n0
  refine Prog.heap1 e rfl [o, c, n] ?_ q.1 fun r K p => ?_
  · limb_args
  obtain ⟨hr, hk⟩ := q.2 _ _ p
  subst hk
  clear q p
  limb_call e v [t] := Free.on v 0 rfl t0
  limb_call e v [s] := Free.on v 0 rfl s0
  limb_call e v [c] := Free.on v 0 rfl c0
  limb_call e v [o] := Free.on v 0 rfl o0
  repeat wp_step
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[r], rfl, ⟨⟨?_, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    exact AsIf.Machine.lo_up (lo _)
  · rw [hr]
    exact AsIf.Machine.up_lt _
  · rw [hr]
    unfold asif_m64_atan2_side
    cases lo i != 0#32 <;> rfl

theorem _root_.AsIf.AArch64.Machine64.atanpi_side {E : Env} {Ab : State → Prop}
    (calls : ∀ d ∈ Pi.callee Calls64.asif_m64_pi :: AtanSide.callees, A64.HFn E Ab d) :
    A64.HFn E Ab (AtanpiSide.callee Calls64.asif_m64_atanpi_side) := by
  refine A64.hfn_line progPi.eq (by decide +kernel) rfl (fun _ m => nomatch m) calls ?_
  intro X h args regs ret rom e hl hp
  match args, hl with
  | [b, kb, a, ka, ym, yk, n], _ => ?_
  obtain ⟨n0, hn⟩ : 0 < n.toNat ∧ n.toNat < 2^56 := hp
  have hn : n.toNat < 2^57 := by omega
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold progPi
  dsimp only [atanpi, AtanpiSide.callee, Calls64.asif_m64_atanpi_side, A64.call]
  have v := Blocks.start h
  limb_new e v t t0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v s s0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v c c0 [n] := Limbs.on (n := n) v rfl n0
  limb_new e v o o0 [n] := Limbs.on (n := n) v rfl n0
  limb_call e v [t, n] := Pi.on (n := n) v 0 rfl (by limb_len) n0 hn
  limb_call1 e v [t, n, ym] := MulLimb.on (n := n) (c := ym) v 0 rfl (by limb_len)
  limb_call e v [t, n, up (lo yk)] := Shr.on (n := n) (s := up (lo yk)) v 0 rfl (by limb_len)
  limb_call e v [s, t, n] := SinRest.on (n := n) v 1 rfl (by limb_len)
    (v.source 0 rfl (by decide) (by limb_len)) n0 hn
  limb_call e v [c, t, n] := CosRest.on (n := n) v 2 rfl (by limb_len)
    (v.source 0 rfl (by decide) (by limb_len)) n0 hn
  limb_call e v [o, b, n] := Whole.on (n := n) (c := b) v 3 rfl (by limb_len) n0
  limb_call e v [o, n, up (lo kb)] := Shr.on (n := n) (s := up (lo kb)) v 3 rfl (by limb_len)
  limb_call1 e v [c, n, b] := MulLimb.on (n := n) (c := b) v 2 rfl (by limb_len)
  limb_call e v [c, n, up (lo kb)] := Shr.on (n := n) (s := up (lo kb)) v 2 rfl (by limb_len)
  limb_call1 e v [t, n, a] := MulLimb.on (n := n) (c := a) v 0 rfl (by limb_len)
  limb_call e v [t, n, up (lo ka)] := Shr.on (n := n) (s := up (lo ka)) v 0 rfl (by limb_len)
  limb_call1 e v [s, n, a] := MulLimb.on (n := n) (c := a) v 1 rfl (by limb_len)
  limb_call e v [s, n, up (lo ka)] := Shr.on (n := n) (s := up (lo ka)) v 1 rfl (by limb_len)
  limb_call1 e v [o, s, n] := Add.on (n := n) v 3 rfl (by limb_len)
    (v.source 1 rfl (by decide) (by limb_len))
  limb_call1 e v [c, t, n] := Add.on (n := n) v 2 rfl (by limb_len)
    (v.source 0 rfl (by decide) (by limb_len))
  repeat wp_step
  have q := Order.on (a := o) (b := c) (n := n) (v.source (i := 0) 3 rfl (by decide) (by limb_len))
    (v.source (i := 0) 2 rfl (by decide) (by limb_len)) n0
  refine Prog.heap1 e rfl [o, c, n] ?_ q.1 fun r K p => ?_
  · limb_args
  obtain ⟨hr, hk⟩ := q.2 _ _ p
  subst hk
  clear q p
  limb_call e v [t] := Free.on v 0 rfl t0
  limb_call e v [s] := Free.on v 0 rfl s0
  limb_call e v [c] := Free.on v 0 rfl c0
  limb_call e v [o] := Free.on v 0 rfl o0
  repeat wp_step
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[r], rfl, ⟨⟨?_, ?_⟩, trivial⟩, ?_, v.nil⟩
  · wp_vals
    exact AsIf.Machine.lo_up (lo _)
  · rw [hr]
    exact AsIf.Machine.up_lt _
  · rw [hr]
    rfl

end AtanSide

end AsIf.AArch64.Machine64
