import AsIf.Machine.Math64.ExpLimbs
import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.Copy
import AsIf.AArch64.Math64.DivLimb
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Part
import AsIf.AArch64.Math64.Sub
import AsIf.AArch64.Math64.Whole

/-!
The bytes of `asif_m64_ln_two_sum`, `asif_m64_ln_two` and `asif_m64_ln_split` in the AArch64 image do
what the functions of `AsIf.Math64` with these names do, for every size that C defines them for.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls

set_option maxRecDepth 100000

namespace LnTwoSum

open AsIf.Machine.LnTwoSum

abbrev spec : HCallee := LnTwoSum.callee Calls64.asif_m64_ln_two_sum

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Whole.callee Calls64.asif_m64_whole,
  DivLimb.callee Calls64.asif_m64_div_limb, MulLimb.callee Calls64.asif_m64_mul_limb,
  Add.callee Calls64.asif_m64_add]

/-- The registers at the loop: the own array in `x20`, the number of terms to do in `x23`, and the
divisor in `x22`. -/
def head : Head where
  vars := [(20, .word, 64), (23, .word, 64), (22, .word, 64)]
  regs := [(19, .node 1), (21, .node 0), (31, .plus 31 (2^64-64))] ++
    [24, 25, 26, 27, 28, 29, 48, 50, 52, 54, 56, 58, 60, 62].map fun r => (r, .node r)
  saved := [(2^64-64, .node 24), (2^64-56, .node 23), (2^64-48, .node 22), (2^64-40, .node 21),
    (2^64-32, .node 20), (2^64-24, .node 19), (2^64-16, .node 29), (2^64-8, .node 30)]

def heads : Heads := [(0x32e0, head)]

machine_literal first := (A64.hcfg [] callees spec.call heads.cut).prog spec.call.args 100
machine_literal body := run (A64.hcfg [] callees spec.call heads.cut) 100 0x32e0
  (head.state (A64.hcfg [] callees spec.call heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [p, n], [t, c, d] => Going h p n t c d K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 1 0).toNat

theorem first_wp (X : HCtx) (h : Heap) (p n ret : W64) (regs : Defs)
    (e : X.specs = specs [] callees) (hp : spec.pre [p, n] h) :
    first.wpH X (MeetsH (A64.hcfg [] callees spec.call heads.cut) heads X.base spec.call
      (spec.post [p, n] h) (Inv [p, n] h)) h (Defs.start regs ret spec.call.args [p, n]) := by
  obtain ⟨pa, hn⟩ : LnTwoSum.pre [p, n] h := hp
  have v := (Blocks.start h).borrow pa hn.1 fun _ m => nomatch m
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, LnTwoSum.callee, Calls64.asif_m64_ln_two_sum, A64.call]
  repeat wp_step
  heap_call e [⟨t0, v⟩] := Limbs.on v rfl hn.1
  blocks_list v
  heap_call e v := Whole.on v 0 rfl (by simp) hn.1
  wp_branch
  all_goals rename_i z
  · have z : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    exact absurd hn.1 (z ▸ Nat.lt_irrefl 0)
  · repeat wp_step
    unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact Going.first hn ⟨t0, v⟩ rfl (DivLimb.pred _)

theorem body_wp (X : HCtx) (h K : Heap) (p n ret t c d : W64) (regs : Defs)
    (e : X.specs = specs [] callees) (hp : spec.pre [p, n] h) (g : Going h p n t c d K) :
    body.wpH X (MeetsH (A64.hcfg [] callees spec.call heads.cut) heads X.base spec.call
      (spec.post [p, n] h) fun off us K' => Inv [p, n] h off us K' ∧
        left [p, n] h off us K' < left [p, n] h 0x32e0 [t, c, d] K) K
      ((Defs.start regs ret spec.call.args [p, n]).loop 128 [t, c, d]) := by
  obtain ⟨-, hn⟩ : LnTwoSum.pre [p, n] h := hp
  obtain ⟨k, a, b, lt, hc, hd, d0, t0, len, s, v⟩ := g.found hn
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body
  dsimp only [spec, LnTwoSum.callee, Calls64.asif_m64_ln_two_sum, A64.call]
  repeat wp_step
  heap_call e v := Whole.on v 1 rfl (by own_len len) hn.1
  carry_call e v := DivLimb.on v 1 rfl (by own_len len) d0
  carry_call e v := DivLimb.on v 0 rfl (by own_len len) (d := 9#64) (by decide)
  carry_call e v := Add.on v 0 rfl (by own_len len) (v.source 1 rfl (by decide)
    (by own_len len))
  wp_branch
  all_goals rename_i z
  · subst hQ hd
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    rw [DivLimb.pred] at z ⊢
    have z : c - 1#64 ≠ 0#64 := fun g => by rw [g] at z; cases z
    rw [pred_two]
    exact ⟨(next hn lt hc).2 z (.succ s t0 v), less fun g => by rw [g] at hc; simp at hc; omega⟩
  · have z : c - 1#64 = 0#64 := by
      wp_vals
      rw [DivLimb.pred] at z
      exact eq_of_beq z
    have z := (next (h := h) (K := K) (p := p) (t := t) hn lt hc).1 z
    carry_call e v := MulLimb.on v 0 rfl (by own_len len)
    carry_call e v := DivLimb.on v 0 rfl (by own_len len) (d := 3#64) (by decide)
    heap_call e v := Free.on v 1 rfl t0
    unfold Prog.wpH
    subst hQ
    subst hd
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Heaps.done hn z
      (congrArg (fun s => (step n.toNat k s).2) s) v⟩

/-- The theorem of Add.lean as one about a call. -/
theorem add {E : Env} {Ab : State → Prop} : A64.HFn E Ab (Add.callee Calls64.asif_m64_add) :=
  A64.HFn₀.fn (d := Add.callee Calls64.asif_m64_add) (Add.transforms E Ab)

end LnTwoSum

/-- **The machine code of `asif_m64_ln_two_sum` is right.** -/
theorem ln_two_sum {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (LnTwoSum.callee Calls64.asif_m64_ln_two_sum) := by
  refine A64.hfn_cut (l := []) (hs := LnTwoSum.callees) (H := LnTwoSum.heads)
    (c := LnTwoSum.spec) (fuel := 100) (p := LnTwoSum.first) (q := fun _ => LnTwoSum.body)
    Nat.lt_wfRel.wf LnTwoSum.Inv LnTwoSum.left LnTwoSum.first.eq (by decide +kernel) ?_ rfl
    (fun _ m => nomatch m) (List.forall_mem_cons.2 ⟨limbs, List.forall_mem_cons.2 ⟨free,
      List.forall_mem_cons.2 ⟨whole E Ab, List.forall_mem_cons.2 ⟨div_limb,
      List.forall_mem_cons.2 ⟨mul_limb E Ab, List.forall_mem_cons.2 ⟨LnTwoSum.add,
        fun _ m => nomatch m⟩⟩⟩⟩⟩⟩) ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨LnTwoSum.body.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl hp
    match args, hl with
    | [p, n], _ => exact LnTwoSum.first_wp X K p n ret regs e hp
  · intro X h K args regs ret _ e hl hp d hd vs hv i
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [p, n], _, [t, c, d], _ => exact LnTwoSum.body_wp X h K p n ret t c d regs e hp i

namespace LnTwo

abbrev spec : HCallee := LnTwo.callee Calls64.asif_m64_ln_two

/-- The code of `part` is not among them, so the executor enters it. -/
abbrev callees : HCallees := [LnTwoSum.callee Calls64.asif_m64_ln_two_sum]

-- For 8 limbs the code takes 8 steps of the loop. The branch after them is never taken.
machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 50

/-- The test after limb `k`: either it was the last one, and the array is the result, or there is
another one. The two terms say what the test means. -/
macro "ln_test " k:num n:ident v:ident hQ:ident le:ident lt:ident last:term:max more:term:max :
  tactic => `(tactic| (
  wp_branch
  rotate_left
  · rename_i z
    have z : BitVec.toNat $n = $k + 1 := by
      wp_vals
      exact $last z
    repeat wp_step
    unfold Prog.wpH
    subst $hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, LnTwo.done $le z $v⟩
  rename_i z
  replace $lt : $k + 1 < BitVec.toNat $n := by
    wp_vals
    exact $more $lt z
  clear z
  wp_prune
  repeat wp_step))

end LnTwo

/-- **The machine code of `asif_m64_ln_two` is right.** -/
theorem ln_two {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (LnTwo.callee Calls64.asif_m64_ln_two) := by
  refine A64.hfn_line (hs := LnTwo.callees) LnTwo.prog.eq (by decide +kernel) rfl
    (fun _ m => nomatch m) (List.forall_mem_cons.2 ⟨ln_two_sum, fun _ m => nomatch m⟩) ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [p, n], _ => ?_
  obtain ⟨pa, n0, n1⟩ : LnTwoSum.pre [p, n] K := hp
  have room : p.toNat + 8*n.toNat ≤ 2^64 := pa.room
  have v := (Blocks.start K).borrow pa n0 fun _ m => nomatch m
  have table := A64.ln2Table
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold LnTwo.prog
  dsimp only [LnTwo.spec, LnTwo.callee, Calls64.asif_m64_ln_two, A64.call]
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · have gt : 8 < n.toNat := by
      wp_vals
      exact Nat.lt_of_not_le fun g => by rw [LnTwo.arm_le.2 g] at z; cases z
    heap_call e v := LnTwoSum.on v 0 rfl (Heap.words_length ..) n0 n1
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [LnTwo.long gt]
    exact v.back
  · have le : n.toNat ≤ 8 := by
      wp_vals
      exact LnTwo.arm_le.1 z
    clear z
    repeat wp_step
    wp_branch
    all_goals rename_i z
    · have z : n = 0#64 := by
        wp_vals
        exact Limb.zero_iff.1 z
      exact absurd n0 (z ▸ Nat.lt_irrefl 0)
    · clear z
      repeat wp_step
      replace v : Blocks K [⟨p.toNat, LnTwo.filled (K.words 8 p.toNat n.toNat) n.toNat 0, false⟩]
        K := v
      have lt : 0 < n.toNat := n0
      ln_limb 0 table K p n v rom room le lt
      ln_test 0 n v hQ le lt LnTwo.arm_last0 LnTwo.arm_more0
      ln_limb 1 table K p n v rom room le lt
      ln_test 1 n v hQ le lt (LnTwo.arm_last (k := 1) (by decide) (by decide))
        (LnTwo.arm_more (k := 1) (by decide) (by decide))
      ln_limb 2 table K p n v rom room le lt
      ln_test 2 n v hQ le lt (LnTwo.arm_last (k := 2) (by decide) (by decide))
        (LnTwo.arm_more (k := 2) (by decide) (by decide))
      ln_limb 3 table K p n v rom room le lt
      ln_test 3 n v hQ le lt (LnTwo.arm_last (k := 3) (by decide) (by decide))
        (LnTwo.arm_more (k := 3) (by decide) (by decide))
      ln_limb 4 table K p n v rom room le lt
      ln_test 4 n v hQ le lt (LnTwo.arm_last (k := 4) (by decide) (by decide))
        (LnTwo.arm_more (k := 4) (by decide) (by decide))
      ln_limb 5 table K p n v rom room le lt
      ln_test 5 n v hQ le lt (LnTwo.arm_last (k := 5) (by decide) (by decide))
        (LnTwo.arm_more (k := 5) (by decide) (by decide))
      ln_limb 6 table K p n v rom room le lt
      ln_test 6 n v hQ le lt (LnTwo.arm_last (k := 6) (by decide) (by decide))
        (LnTwo.arm_more (k := 6) (by decide) (by decide))
      ln_limb 7 table K p n v rom room le lt
      ln_test 7 n v hQ le lt (LnTwo.arm_last (k := 7) (by decide) (by decide))
        (LnTwo.arm_more (k := 7) (by decide) (by decide))
      omega

namespace LnSplit

abbrev spec : HCallee := LnSplit.callee Calls64.asif_m64_ln_split

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Copy.callee Calls64.asif_m64_copy,
  MulLimb.callee Calls64.asif_m64_mul_limb, LnTwo.callee Calls64.asif_m64_ln_two,
  Sub.callee Calls64.asif_m64_sub]

machine_literal prog := (A64.hcfg [] callees spec.call).prog spec.call.args 100

end LnSplit

/-- **The machine code of `asif_m64_ln_split` is right.** -/
theorem ln_split {E : Env} {Ab : State → Prop} :
    A64.HFn E Ab (LnSplit.callee Calls64.asif_m64_ln_split) := by
  refine A64.hfn_line (hs := LnSplit.callees) LnSplit.prog.eq (by decide +kernel) rfl
    (fun _ m => nomatch m) (List.forall_mem_cons.2 ⟨limbs, List.forall_mem_cons.2 ⟨free,
      List.forall_mem_cons.2 ⟨copy E Ab, List.forall_mem_cons.2 ⟨mul_limb E Ab,
      List.forall_mem_cons.2 ⟨ln_two, List.forall_mem_cons.2 ⟨sub E Ab,
      fun _ m => nomatch m⟩⟩⟩⟩⟩⟩) ?_
  intro X K args regs ret _ e hl hp
  match args, hl with
  | [r, n], _ => ?_
  obtain ⟨ra, n0, n1⟩ : LnTwoSum.pre [r, n] K := hp
  have v := (Blocks.start K).borrow ra n0 fun _ m => nomatch m
  have len : (K.words 8 r.toNat n.toNat).length = n.toNat := Heap.words_length ..
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold LnSplit.prog
  dsimp only [LnSplit.spec, LnSplit.callee, Calls64.asif_m64_ln_split, A64.call]
  repeat wp_step
  heap_call e [⟨t0, v⟩] := Limbs.on v rfl n0
  blocks_list v
  heap_call e v := Copy.on v 1 rfl (by own_len len) (v.source 0 rfl (by decide) len)
  carry_call e v := MulLimb.on v 1 rfl (by own_len len)
  have rd := v.read (j := n.toNat - 1) 1 rfl (by
    rw [Defined.mul_limb_length, Defined.copy_length, Blocks.limbs_len]; omega)
  have room := (v.array _ (.tail _ (.head _))).room
  rw [Defined.mul_limb_length, Defined.copy_length, Blocks.limbs_len] at room
  refine Prog.peek_at (_ + 8*(n.toNat - 1)) ?_ rd.1 fun x hx => ?_
  · wp_vals
    exact LnSplit.last_at room n0
  replace hx := hx.trans rd.2
  repeat wp_step
  heap_call e v := LnTwo.on v 1 rfl (by own_len len) n0 n1
  carry_call e v := MulLimb.on v 1 rfl (by own_len len)
  carry_call e v := Sub.on v 0 rfl len (v.source 1 rfl (by decide) (by own_len len))
  heap_call e v := Free.on v 1 rfl t0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_⟩
  · wp_vals
    rw [LnSplit.arm_bits]
    exact Nat.lt_trans (LnSplit.bits_lt _) (by decide)
  · wp_vals
    rw [LnSplit.arm_bits] at v ⊢
    exact ⟨congrArg (fun q => [q]) (LnSplit.up_bits _).symm, v.back⟩

end AsIf.AArch64.Machine64
