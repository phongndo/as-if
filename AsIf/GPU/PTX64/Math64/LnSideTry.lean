import AsIf.GPU.PTX64.Math64.LnSide
import AsIf.Machine.Math64.LnSideAtanh
import AsIf.Machine.Math64.LnSideTry

/-!
The PTX text of `asif_m64_ln_try` keeps the contract of the CPU functions, if the functions that it
calls do. The loop starts at the statement 178.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

/-- The next limb: its index and address, what the limbs before had, the copies of the sign, the
borrow, and the own arrays. -/
abbrev LnTry.head : Head where
  vars := [(220, .word, 64), (216, .word, 64), (224, .word, 64), (132, .word, 64),
    (188, .word, 64), (148, .word, 64), (152, .word, 64), (156, .word, 64), (160, .word, 64),
    (164, .word, 64)]
  regs := [(64, .node 64), (144, .node 56), (475, .node 65)]

ptx_heap_lift asif_m64_ln_try [(178, LnTry.head)]

namespace LnTry

open Progs.asif_m64_ln_try AsIf.Machine.LnTry

abbrev spec : HSpec := HSpecs.asif_m64_ln_try
abbrev call : Call := Lib.asif_m64_ln_try.hcall spec

/-- What `ln_try` calls, in the order of the text. -/
abbrev cfgCallees : List HCallee := [Lib.asif_m64_limbs.hcallee HSpecs.asif_m64_limbs,
  Lib.asif_m64_ln_ratio.hcallee HSpecs.asif_m64_ln_ratio,
  Lib.asif_m64_ln_mantissa.hcallee HSpecs.asif_m64_ln_mantissa,
  Lib.asif_m64_ln_term.hcallee HSpecs.asif_m64_ln_term,
  Lib.asif_m64_sub.hcallee HSpecs.asif_m64_sub, Lib.asif_m64_free.hcallee HSpecs.asif_m64_free]

/-- The own arrays are aligned. -/
def Own (pos neg two b z : W64) : Prop := pos.toNat % 8 = 0 ∧ neg.toNat % 8 = 0 ∧
  two.toNat % 8 = 0 ∧ b.toNat % 8 = 0 ∧ z.toNat % 8 = 0

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args with
  | [minus, y, s, mb, eb, mz, ez, n] =>
    match vs with
    | [i, x, high, same, below, pos, neg, two, b, z] => Own pos neg two b z ∧ x = pos + 8#64*i ∧
      Loop h (asif_m64_ln_try (lo minus) y (lo s) mb (lo eb) mz (lo ez) n.toNat) n
        pos neg two b z i high same below K
    | _ => False
  | _ => False

/-- The limbs that are left. -/
def left (args : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (args.getD 7 0).toNat - (vs.getD 0 0).toNat

/-- `ptx_call` with the arguments in the given form. The first goal is that the text has them. -/
macro "ptx_args " e:ident v:ident a:term:max " := " t:term : tactic => `(tactic| (
  refine call0 (S := ?S) $e rfl $a ?ha ?hp ?ht ?hk
  case ht => exact $t
  case hp => eights
  rotate_left
  clear $v
  intro K' $v:ident
  ln_list $v
  repeat wp_step
  rotate_right
  simp only [List.map_cons, List.map_nil]))

theorem sext_lt (x y : W) : BitVec.slt (x.signExtend 64) (y.signExtend 64) = BitVec.slt x y := by
  unfold BitVec.slt
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_signExtend_of_le (by decide)]

theorem slt_ext (a b : W64) :
    Bi.slt.eval ((Un.sext 32).eval a) ((Un.sext 32).eval b) = bit64 (BitVec.slt (lo a) (lo b)) :=
  congrArg bit64 (sext_lt (lo a) (lo b))

/-- `max.s32 e (-e)` -/
theorem slt_neg (e : W) : cond (BitVec.slt e (0#32 - e)) (0#32 - e) e =
    cond (BitVec.slt e 0#32) (0#32 - e) e := by
  by_cases z : e = 0x80000000#32
  · subst z
    decide
  · have ne : e.toNat ≠ 2^31 := fun h => z (BitVec.eq_of_toNat_eq h)
    have lt := e.isLt
    have n : (0#32 - e).toNat = (2^32 - e.toNat) % 2^32 := by
      rw [BitVec.toNat_sub]
      rfl
    have t : BitVec.slt e (0#32 - e) = BitVec.slt e 0#32 := by
      unfold BitVec.slt
      rw [decide_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond, n,
        show (0#32 : W).toInt = 0 from rfl]
      split <;> split <;> omega
    rw [t]

theorem sel_bit (p : Bool) (a b : W64) : Tr.sel.eval (bit64 p) a b = cond p a b := by
  cases p <;> rfl

theorem abs (e : W64) : Tr.sel.eval (Bi.slt.eval ((Un.sext 32).eval ((Un.zext 32).eval e))
      ((Un.sext 32).eval ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval e)))))
      ((Un.zext 32).eval (Bi.sub.eval 0#64 ((Un.zext 32).eval e))) ((Un.zext 32).eval e) =
    asif_m64_ln_abs (lo e) := by
  rw [slt_ext, sel_bit, neg_low, LnSide.lo_zext, Machine.lo_up]
  have t := slt_neg (lo e)
  unfold asif_m64_ln_abs
  show cond _ (up _) (up (lo e)) = _
  rw [up_cond, t]
  rfl

/-- `setp` and two `selp`. -/
theorem based_sign (m e : W64) : Tr.sel.eval (Bi.slt.eval ((Un.sext 32).eval ((Un.zext 32).eval e))
      ((Un.sext 32).eval 0#64)) (Tr.sel.eval (Bi.eq.eval ((Un.zext 32).eval m) 0#64) 1#64 0#64)
      ((Un.zext 32).eval m) =
    up (cond (BitVec.slt (lo e) 0#32) (cond (lo m == 0#32) 1#32 0#32) (lo m)) := by
  rw [slt_ext, sel_bit, is_zero, LnSide.lo_zext]
  show cond (BitVec.slt (lo e) 0#32) _ _ = _
  cases BitVec.slt (lo e) 0#32 <;> cases lo m == 0#32 <;> rfl

/-- `shl.b64` by 3. -/
theorem eight (i : W64) : Bi.shl.eval i 3#64 = 8#64 * i := by
  apply BitVec.eq_of_toNat_eq
  show (i <<< (3 % 64)).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mul_comm]
  rfl

/-- `setp` and `selp`. -/
theorem chosen (below high : W64) :
    Tr.sel.eval (Bi.eq.eval high 0#64) 0#64 (below + 1#64) = answer below high := by
  unfold answer
  rw [BitVec.add_comm 1#64]
  exact sel_bit ..

/-- From the subtraction to the start of the loop, for the size `n`, the equation `hQ` of the goal,
`n0 : 0 < n`, the arrays `v` and their alignment `al`. -/
macro "to_loop " n:ident hQ:ident n0:ident v:ident al:ident ", " o:term ", " e:term ", " l:term :
    tactic => `(tactic| (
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
    wp_ends
    wp_prune
    wp_inline
    exact ⟨$al, congrArg _ (eight _), Loop.start $o $e $l $n0 (third $n) $v⟩))

theorem first_wp (X : HCtx) (K : Heap) (minus y s mb eb mz ez n ret : W64) (regs : Defs)
    (e : X.specs = HeapCalls.specs (callees Lib.asif_m64_ln_try.keep 0 [])
      (hcallees Lib.asif_m64_ln_try.keep 0 cfgCallees))
    (pre : LnTry.pre [minus, y, s, mb, eb, mz, ez, n] K) : first.wpH X (MeetsH cfg heads X.base
      call (LnTry.post [minus, y, s, mb, eb, mz, ez, n] K)
      (Inv [minus, y, s, mb, eb, mz, ez, n] K)) K
      (Defs.start regs ret spec.args [minus, y, s, mb, eb, mz, ez, n]) := by
  obtain ⟨n7, lt, hb, hz⟩ := pre
  have n0 : 0 < n.toNat := by omega
  have v := Blocks.start K
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold first
  dsimp only [spec, HSpecs.asif_m64_ln_try, HSpec.on, Calls64.asif_m64_ln_try, Spec.of]
  repeat wp_step
  ptx_new e v pos p0 p8 := limbs_on v n0
  ptx_new e v neg n0' n8 := limbs_on v n0
  ptx_new e v two t0 t8 := limbs_on v n0
  ptx_new e v b b0 b8 := limbs_on v n0
  ptx_new e v z z0 z8 := limbs_on v n0
  have own : Own pos neg two b z := ⟨p8, n8, t8, b8, z8⟩
  ptx_call e v := LnRatio.on (c := 64#64) v 2 rfl (by ln_len) n7 lt (by decide) (by decide)
  ptx_call e v := LnMantissa.on v 4 rfl (by ln_len) n7 lt hz
  ptx_call e v := LnTerm.on v 0 1 0 rfl rfl (by decide) (by ln_len) (by ln_len)
    (v.source 4 rfl (by decide) (by ln_len)) n0
  ptx_args e v [pos, neg, two, asif_m64_ln_abs (lo ez), 1#64, 0#64,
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
    have c := LnSide.other.1 c
    have hb := hb.resolve_left c
    repeat wp_step
    ptx_call e v := LnMantissa.on v 3 rfl (by ln_len) n7 lt hb
    ptx_call e v := LnTerm.on v 0 1 0 rfl rfl (by decide) common_length.1 common_length.2
      (v.source 3 rfl (by decide) (by ln_len)) n0
    rw [LnSide.lo_zext, LnSide.lo_zext] at v
    ptx_args e v [pos, neg, two, asif_m64_ln_abs (lo eb), y, up (lo s),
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
    ptx_call e [⟨rfl, w⟩] := Sub.on v 0 rfl based_length.1
      (v.source 1 rfl (by decide) based_length.2)
    clear v
    to_loop n hQ n0 w own, ⟨p0, n0', t0, b0, z0⟩, try_based c, based_length.1
  · wp_vals
    have c := LnSide.same.1 c
    subst c
    have rb := (v.array _ (List.mem_of_getElem? (i := 3) rfl)).room
    dsimp only at rb
    rw [Blocks.limbs_len] at rb
    have ⟨al, v'⟩ := v.store 3 rfl (j := n.toNat-2) (by
      show _ < List.length _
      rw [Blocks.limbs_len]; omega) 1#64
    clear v
    have at_ : (Bi.add.eval b (Bi.shl.eval n 3#64) + 0xfffffffffffffff0#64).toNat =
      b.toNat + 8*(n.toNat-2) := LnSide.second_at (by omega) rb
    -- They come last, so that `eights` finds them first.
    obtain ⟨p8, n8, -, b8, -⟩ := id own
    ptx_gate (by rw [at_]; omega)
    refine Prog.put_at (b.toNat + 8*(n.toNat-2)) 1#64 ?_ rfl al ?_
    · wp_vals
      exact at_
    ln_list v'
    repeat wp_step
    ptx_call e v' := LnTerm.on v' 0 1 0 rfl rfl (by decide) common_length.1 common_length.2
      (v'.source 3 rfl (by decide) (by ln_len)) n0
    rw [LnSide.lo_zext, LnSide.lo_zext] at v'
    have v : Blocks K (arrays pos neg two b z (natural (lo minus) y (lo s) mz (lo ez) n.toNat).1
      (natural (lo minus) y (lo s) mz (lo ez) n.toNat).2 _ _ _) _ := v'
    clear v'
    dsimp only [arrays] at v
    ptx_call e [⟨rfl, w⟩] := Sub.on v 0 rfl natural_length.1
      (v.source 1 rfl (by decide) natural_length.2)
    clear v
    to_loop n hQ n0 w own, ⟨p0, n0', t0, b0, z0⟩, try_natural, natural_length.1

theorem limb_wp (X : HCtx) (h K : Heap) (minus y s mb eb mz ez n ret : W64) (regs : Defs)
    (vs : List W64) (e : X.specs = HeapCalls.specs (callees Lib.asif_m64_ln_try.keep 0 [])
      (hcallees Lib.asif_m64_ln_try.keep 0 cfgCallees)) (hl : vs.length = LnTry.head.size)
    (inv : Inv [minus, y, s, mb, eb, mz, ez, n] h 178 vs K) :
    body1.wpH X (MeetsH cfg heads X.base call (LnTry.post [minus, y, s, mb, eb, mz, ez, n] h)
      fun off us K' => Inv [minus, y, s, mb, eb, mz, ez, n] h off us K' ∧
        left [minus, y, s, mb, eb, mz, ez, n] h off us K' <
          left [minus, y, s, mb, eb, mz, ez, n] h 178 vs K) K
      ((Defs.start regs ret spec.args [minus, y, s, mb, eb, mz, ez, n]).loop 128 vs) := by
  match vs, hl with
  | [i, ptr, high, same, below, pos, neg, two, b, z], _ => ?_
  obtain ⟨⟨p8, n8, t8, b8, z8⟩, rfl, g⟩ := inv
  have ⟨x, rd, room, more, last⟩ := g.step
  rw [BitVec.or_comm] at more last
  obtain ⟨⟨p0, n0, t0, b0, z0⟩, _, lt, _, _, _, _, _, _, N, T, B, Z, v⟩ := g
  have s' : (i + 1#64).toNat = i.toNat + 1 := Limb.succ lt
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold body1
  dsimp only [spec, HSpecs.asif_m64_ln_try, HSpec.on, Calls64.asif_m64_ln_try, Spec.of]
  ptx_gate (at_limb p8 i)
  refine Prog.peek_at (pos.toNat + 8*i.toNat) ?_ rd.1 fun x' hx => ?_
  · wp_vals
    exact Limb.mul_at room
  have hx := hx.trans rd.2
  subst hx
  repeat wp_step
  wp_branch
  all_goals rename_i c
  · unfold Prog.wpH
    subst hQ
    refine MeetsH.head rfl rfl ?_
    wp_ends
    wp_prune
    wp_inline
    have c := Limb.lt_iff.1 c
    rw [s'] at c
    refine ⟨⟨⟨p8, n8, t8, b8, z8⟩, Limb.mul_next .., more c⟩, ?_⟩
    show n.toNat - (i + 1#64).toNat < n.toNat - i.toNat
    omega
  · wp_vals
    have c := Limb.le_iff.1 c
    rw [s'] at c
    have last := last c
    dsimp only [arrays] at v
    repeat wp_step
    ptx_call e v := Free.on v 0 rfl p0
    ptx_call e v := Free.on v 0 rfl n0
    ptx_call e v := Free.on v 0 rfl t0
    ptx_call e v := Free.on v 0 rfl b0
    ptx_call e v := Free.on v 0 rfl z0
    subst hQ
    refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, BitVec.isLt _⟩, trivial⟩, ?_, v.nil⟩
    wp_vals
    rw [last]
    exact congrArg (fun x => [x]) (chosen ..)

/-- The text of `asif_m64_ln_try` keeps its contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (ln_ratio : HFulfils W Lib.asif_m64_ln_ratio HSpecs.asif_m64_ln_ratio)
    (ln_mantissa : HFulfils W Lib.asif_m64_ln_mantissa HSpecs.asif_m64_ln_mantissa)
    (ln_term : HFulfils W Lib.asif_m64_ln_term HSpecs.asif_m64_ln_term)
    (sub : HFulfils W Lib.asif_m64_sub HSpecs.asif_m64_sub)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_ln_try HSpecs.asif_m64_ln_try := by
  ptx_heap_start asif_m64_ln_try [] Inv left
  · intro X K args regs ret _ _ e hl p
    match args, hl with
    | [minus, y, s, mb, eb, mz, ez, n], _ =>
      exact first_wp X K minus y s mb eb mz ez n ret regs e p.1
  · intro X h K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl with
    | [minus, y, s, mb, eb, mz, ez, n], _ =>
      exact limb_wp X h K minus y s mb eb mz ez n ret regs vs e hv inv

end LnTry

end AsIf.GPU.PTX64.Machine64
