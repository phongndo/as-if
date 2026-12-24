import AsIf.Machine.Math64.LnSideAtanh
import AsIf.Machine.Math64.LnSideTry
import AsIf.X86.Calls64

/-!
The bytes of `asif_m64_ln_try` in the x86-64 image. The loop starts at `0x5034`.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

namespace LnTry

open AsIf.Machine.LnTry

abbrev spec : HCallee := LnTry.callee Calls64.asif_m64_ln_try

abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Sub.callee Calls64.asif_m64_sub,
  LnRatio.callee Calls64.asif_m64_ln_ratio, LnMantissa.callee Calls64.asif_m64_ln_mantissa,
  LnTerm.callee Calls64.asif_m64_ln_term]

/-- The next limb: its index, what the limbs before had, the copies of the sign, the borrow, and
the own arrays. -/
def head : Head where
  vars := [(1, .word, 64), (2, .word, 64), (0, .word, 64), (3, .word, 64), (7, .word, 64),
    (15, .word, 64), (12, .word, 64), (13, .word, 64)]
  slots := [(2^64-16, .word, 64)]
  regs := [(4, .plus 4 (2^64-88)), (5, .node 1)]
  saved := [(2^64-8, .node 5), (0, .node 127)]

def heads : Heads := [(0x5034, head)]
def cfg : Cfg := X64.hcfg [] callees spec.call heads.cut

machine_literal first := cfg.prog spec.call.args 400
machine_literal limb := run cfg 400 0x5034 (head.state cfg)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [minus, y, s, mb, eb, mz, ez, n] =>
    match vs with
    | [i, high, same, below, pos, neg, two, b, z] =>
      Loop h (asif_m64_ln_try (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat) n
        pos neg two b z i high same below K
    | _ => False
  | _ => False

/-- The limbs that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 7 0).toNat - (vs.getD 0 0).toNat

/-- `neg` and `cmovs`. For `-2^31` both numbers are the same. -/
theorem abs (e : W64) : Tr.sel.eval (Bi.shr.eval ((Un.zext 32).eval (Bi.sub.eval 0#64
      ((Un.zext 32).eval e))) 31#64) ((Un.zext 32).eval e)
      ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval e))) = asif_m64_ln_abs (lo e) := by
  rw [sign_bit]
  have l : lo (Bi.sub.eval 0#64 ((Un.zext 32).eval e)) = 0#32 - lo e := by
    rw [← LnSide.lo_zext (Bi.sub.eval _ _), neg_low, Machine.lo_up]
  rw [l, neg_low]
  unfold asif_m64_ln_abs
  dsimp only
  rw [slt_zero, slt_zero]
  have t : (0#32 - lo e).toNat = (2^32 - (lo e).toNat) % 2^32 := by
    rw [BitVec.toNat_sub]
    rfl
  have := (lo e).isLt
  by_cases p : 2^31 ≤ (lo e).toNat
  · by_cases q : 2^31 ≤ (0#32 - lo e).toNat
    · have : 0#32 - lo e = lo e := BitVec.eq_of_toNat_eq (by omega)
      rw [decide_eq_true p, decide_eq_true q, this]
      rfl
    · rw [decide_eq_true p, decide_eq_false q]
      rfl
  · by_cases q : 2^31 ≤ (0#32 - lo e).toNat
    · rw [decide_eq_false p, decide_eq_true q]
      rfl
    · have : 0#32 - lo e = lo e := BitVec.eq_of_toNat_eq (by omega)
      rw [decide_eq_false p, decide_eq_false q, this]
      rfl

/-- `test` and `cmovns`. -/
theorem based_sign (m e : W64) : Tr.sel.eval (Bi.xor.eval (Bi.shr.eval ((Un.zext 32).eval e) 31#64)
      1#64) ((Un.zext 32).eval m) (Bi.eq.eval ((Un.zext 32).eval m) 0#64) =
    up (cond (BitVec.slt (lo e) 0#32) (cond (lo m == 0#32) 1#32 0#32) (lo m)) := by
  rw [sign_bit, is_zero]
  cases BitVec.slt (lo e) 0#32 <;> rfl

/-- `sete` writes the lowest byte of a register, `test` reads it, and `cmove` chooses the answer. -/
theorem chosen (r below high : W64) : Tr.sel.eval (Bi.eq.eval (Bi.and.eval
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval r 0xffffffffffffff00#64) (Bi.eq.eval high 0#64)))
      ((Un.zext 8).eval (Bi.or.eval (Bi.and.eval r 0xffffffffffffff00#64) (Bi.eq.eval high 0#64))))
      0#64) (below + 1#64) 0#64 = answer below high := by
  have byte (b : W64) : (Un.zext 8).eval (Bi.or.eval (Bi.and.eval r 0xffffffffffffff00#64) b) =
      (b.setWidth 8).setWidth 64 := by
    show ((r &&& 0xffffffffffffff00#64 ||| b).setWidth 8).setWidth 64 = _
    rw [BitVec.setWidth_or, BitVec.setWidth_and,
      show (0xffffffffffffff00#64 : W64).setWidth 8 = 0#8 from by decide, BitVec.and_zero,
      BitVec.zero_or]
  rw [byte]
  unfold answer
  rw [BitVec.add_comm 1#64]
  show cond (Bi.eq.eval (Bi.and.eval
    (((cond (high == 0#64) 1#64 0#64 : W64).setWidth 8).setWidth 64)
    (((cond (high == 0#64) 1#64 0#64 : W64).setWidth 8).setWidth 64)) 0#64 == 0#64)
      0#64 (below + 1#64) = _
  cases high == 0#64 <;> rfl

/-- From the subtraction to the start of the loop, for the size `n`, the equation `hQ` of the goal,
`n0 : 0 < n` and the arrays `v`. -/
macro "to_loop " n:ident hQ:ident n0:ident v:ident ", " o:term ", " e:term ", " l:term : tactic =>
    `(tactic| (
  wp_branch
  all_goals rename_i cz
  · exfalso
    wp_vals
    have cz := congrArg BitVec.toNat (LnSide.eq_iff.1 cz)
    change BitVec.toNat $n = 0 at cz
    omega
  · repeat wp_step
    unfold Prog.wpH
    subst $hQ
    refine MeetsH.head rfl rfl ?_
    unfold head
    slot_ends
    wp_prune
    wp_inline
    exact Loop.start $o $e $l $n0 (third $n) $v))

theorem first_wp (X : HCtx) (K : Heap) (minus y s mb eb mz ez n ret : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs [] callees)
    (pre : LnTry.pre [minus, y, s, mb, eb, mz, ez, n] K) : first.wpH X (MeetsH cfg heads X.base
      spec.call (LnTry.post [minus, y, s, mb, eb, mz, ez, n] K)
      (Inv [minus, y, s, mb, eb, mz, ez, n] K)) K
      (Defs.start regs ret spec.call.args [minus, y, s, mb, eb, mz, ez, n]) := by
  obtain ⟨n7, lt, hb, hz⟩ := pre
  have n0 : 0 < n.toNat := by omega
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, LnTry.callee, Calls64.asif_m64_ln_try, X64.call]
  repeat wp_step
  ln_call e v pos p0 := Limbs.on v rfl n0
  ln_call e v neg n0' := Limbs.on v rfl n0
  ln_call e v two t0 := Limbs.on v rfl n0
  ln_call e v b b0 := Limbs.on v rfl n0
  ln_call e v z z0 := Limbs.on v rfl n0
  ln_call e v := LnRatio.on (c := 64#64) v 2 rfl (by ln_len) n7 lt (by decide) (by decide)
  ln_call e v := LnMantissa.on v 4 rfl (by ln_len) n7 lt hz
  ln_call e v := LnTerm.on v 0 1 0 rfl rfl (by decide) (by ln_len) (by ln_len)
    (v.source 4 rfl (by decide) (by ln_len)) n0
  ln_args e v [pos, neg, two, asif_m64_ln_abs (lo ez), 1#64, 0#64,
      up (cond (BitVec.sle 0#32 (lo ez)) 1#32 0#32), n] :=
    LnTerm.on v 0 1 0 rfl rfl (by decide) (by ln_len) (by ln_len)
      (v.source 2 rfl (by decide) (by ln_len)) n0
  · wp_vals
    rw [abs, natural_sign]
  rw [Machine.lo_up] at v
  have v : Blocks K (arrays pos neg two b z (common mz (lo ez) n.toNat).1
    (common mz (lo ez) n.toNat).2 (asif_m64_ln_ratio (limbs n.toNat) 64#64 n.toNat)
    (limbs n.toNat) (asif_m64_ln_mantissa (limbs n.toNat) mz n.toNat)) _ := v
  dsimp only [arrays] at v
  wp_branch
  all_goals rename_i c
  · wp_vals
    have c := LnSide.eq_iff.1 c
    subst c
    have rb := (v.array _ (List.mem_of_getElem? (i := 3) rfl)).room
    dsimp only at rb
    rw [Blocks.limbs_len] at rb
    have ⟨al, v'⟩ := v.store 3 rfl (j := n.toNat-2) (by
      show _ < List.length _
      rw [Blocks.limbs_len]; omega) 1#64
    clear v
    repeat wp_step
    refine Prog.put_at (b.toNat + 8*(n.toNat-2)) 1#64 ?_ rfl al ?_
    · wp_vals
      exact LnSide.second_at (by omega) rb
    ln_list v'
    repeat wp_step
    ln_call e v' := LnTerm.on v' 0 1 0 rfl rfl (by decide) common_length.1 common_length.2
      (v'.source 3 rfl (by decide) (by ln_len)) n0
    rw [LnSide.lo_zext, LnSide.lo_zext] at v'
    have v : Blocks K (arrays pos neg two b z (natural (lo minus) y (lo s) mz (lo ez) n.toNat).1
      (natural (lo minus) y (lo s) mz (lo ez) n.toNat).2 _ _ _) _ := v'
    clear v'
    dsimp only [arrays] at v
    ln_call e v below hbelow := Sub.on v 0 rfl natural_length.1
      (v.source 1 rfl (by decide) natural_length.2)
    subst hbelow
    to_loop n hQ n0 v, ⟨p0, n0', t0, b0, z0⟩, try_natural, natural_length.1
  · wp_vals
    have c := LnSide.ne_iff.1 c
    have hb := hb.resolve_left c
    repeat wp_step
    ln_call e v := LnMantissa.on v 3 rfl (by ln_len) n7 lt hb
    ln_call e v := LnTerm.on v 0 1 0 rfl rfl (by decide) common_length.1 common_length.2
      (v.source 3 rfl (by decide) (by ln_len)) n0
    rw [LnSide.lo_zext, LnSide.lo_zext] at v
    ln_args e v [pos, neg, two, asif_m64_ln_abs (lo eb), y, up (lo s),
        up (cond (BitVec.slt (lo eb) 0#32) (cond (lo minus == 0#32) 1#32 0#32) (lo minus)), n] :=
      LnTerm.on v 0 1 0 rfl rfl (by decide) ((Defined.ln_term_length ..).trans common_length.1)
        ((Defined.ln_term_length_2 ..).trans common_length.2)
        (v.source 2 rfl (by decide) (by ln_len)) n0
    · wp_vals
      rw [abs, based_sign]
      rfl
    rw [Machine.lo_up, Machine.lo_up] at v
    have v : Blocks K (arrays pos neg two b z
      (based (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat).1
      (based (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat).2 _ _ _) _ := v
    dsimp only [arrays] at v
    ln_call e v below hbelow := Sub.on v 0 rfl based_length.1
      (v.source 1 rfl (by decide) based_length.2)
    subst hbelow
    to_loop n hQ n0 v, ⟨p0, n0', t0, b0, z0⟩, try_based c, based_length.1

theorem limb_wp (X : HCtx) (h K : Heap) (minus y s mb eb mz ez n ret : W64) (regs : Defs)
    (vs : List W64) (e : X.specs = HeapCalls.specs [] callees) (hl : vs.length = head.size)
    (inv : Inv [minus, y, s, mb, eb, mz, ez, n] h 0x5034 vs K) :
    limb.wpH X (MeetsH cfg heads X.base spec.call (LnTry.post [minus, y, s, mb, eb, mz, ez, n] h)
      fun off us K' => Inv [minus, y, s, mb, eb, mz, ez, n] h off us K' ∧
        left [minus, y, s, mb, eb, mz, ez, n] h off us K' <
          left [minus, y, s, mb, eb, mz, ez, n] h 0x5034 vs K) K
      ((Defs.start regs ret spec.call.args [minus, y, s, mb, eb, mz, ez, n]).loop 128 vs) := by
  match vs, hl with
  | [i, high, same, below, pos, neg, two, b, z], _ => ?_
  have g := inv
  unfold Inv at g
  dsimp only at g
  have ⟨x, rd, room, more, last⟩ := g.step
  obtain ⟨⟨p0, n0, t0, b0, z0⟩, _, lt, _, _, _, _, _, _, N, T, B, Z, v⟩ := g
  have s' : (i + 1#64).toNat = i.toNat + 1 := Limb.succ lt
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold limb
  dsimp only [spec, LnTry.callee, Calls64.asif_m64_ln_try, X64.call]
  repeat wp_step
  refine Prog.peek_at (pos.toNat + 8*i.toNat) ?_ rd.1 fun x' hx => ?_
  · wp_vals
    exact Limb.shl_at room
  have hx := hx.trans rd.2
  subst hx
  repeat wp_step
  wp_branch
  all_goals rename_i c
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    unfold head
    slot_ends
    wp_prune
    wp_inline
    have c := Limb.lt_iff.1 c
    rw [s'] at c
    refine ⟨more c, ?_⟩
    show n.toNat - (i + 1#64).toNat < n.toNat - i.toNat
    omega
  · wp_vals
    have c := Limb.le_iff.1 c
    rw [s'] at c
    have last := last c
    dsimp only [arrays] at v
    repeat wp_step
    unfold Prog.wpH
    intro r _
    repeat wp_step
    ln_call e v := Free.on v 0 rfl p0
    ln_call e v := Free.on v 0 rfl n0
    ln_call e v := Free.on v 0 rfl t0
    ln_call e v := Free.on v 0 rfl b0
    ln_call e v := Free.on v 0 rfl z0
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_, v.nil⟩
    wp_vals
    rw [last]
    exact congrArg (fun x => [x]) (chosen ..)

end LnTry

/-- The machine code of `asif_m64_ln_try` is right, if the functions that it calls are. -/
theorem LnTry.right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ LnTry.callees, X64.HFn E Ab d) :
    X64.HFn E Ab LnTry.spec := by
  refine X64.hfn_cut (l := []) (H := LnTry.heads) (q := fun _ => LnTry.limb) Nat.lt_wfRel.wf
    LnTry.Inv LnTry.left LnTry.first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) h ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨LnTry.limb.eq, by decide +kernel⟩
  · intro X K args regs ret _ e hl P
    match args, hl with
    | [minus, y, s, mb, eb, mz, ez, n], _ =>
      exact LnTry.first_wp X K minus y s mb eb mz ez n ret regs e P
  · intro X h K args regs ret _ e hl P d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl with
    | [minus, y, s, mb, eb, mz, ez, n], _ =>
      exact LnTry.limb_wp X h K minus y s mb eb mz ez n ret regs vs e hv inv

end AsIf.X86.Machine64
