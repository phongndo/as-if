import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.LnSide
import AsIf.X86.Calls64

/-!
The bytes of the functions of `kernels/math64/ln_side.h` in the x86-64 image.
-/

namespace AsIf.X86.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

abbrev twoAtanh : HCallee := TwoAtanh.callee Calls64.asif_m64_two_atanh
abbrev lnRatio : HCallee := LnRatio.callee Calls64.asif_m64_ln_ratio
abbrev lnMantissa : HCallee := LnMantissa.callee Calls64.asif_m64_ln_mantissa
abbrev lnTerm : HCallee := LnTerm.callee Calls64.asif_m64_ln_term

namespace LnRatio

machine_literal prog := (X64.hcfg [] [twoAtanh] lnRatio.call).prog lnRatio.call.args 100

/-- The table in the image, at the offset that the code computes. -/
theorem rows : ∀ k < 33, ∀ i < 5,
    let a := Bi.shl.eval (Bi.add.eval (BitVec.ofNat 64 (32+k))
      (Bi.shl.eval (BitVec.ofNat 64 (32+k)) 2#64)) 3#64
    (X64.rodata.off ≤ (BitVec.ofNat 64 (48432+8*i) + a).toNat ∧
      (BitVec.ofNat 64 (48432+8*i) + a).toNat + 8 ≤ X64.rodata.off + X64.rodata.size) ∧
    X64.rodata.get 8 (BitVec.ofNat 64 (48432+8*i) + a) =
      nth (get ASIF_M64_LN (BitVec.ofNat 64 (32+k) - 32#64)) i := by decide +kernel

theorem right {E : Env} {Ab : State → Prop} (h : X64.HFn E Ab twoAtanh) : X64.HFn E Ab lnRatio := by
  refine X64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m)
    (fun d m => by cases List.mem_singleton.1 m; exact h) ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [r, c, n], _ => ?_
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [lnRatio, LnRatio.callee, Calls64.asif_m64_ln_ratio, X64.call]
  repeat wp_step
  wp_branch
  all_goals
    rename_i z
    repeat wp_step
  · have ne : n ≠ 7#64 := by
      wp_vals
      exact Limb.x86_more.1 z
    refine Prog.heap0 e rfl [r, c - 32#64, c + 32#64, n*21#64 - 42#64, n] ?_
      (LnRatio.wide (vs := []) (h' := K) hp ne).1 fun K' post => ?_
    · simp only [List.map]
      wp_vals
      rw [LnRatio.below, LnRatio.lea, LnRatio.minus]
    · repeat wp_step
      subst hQ
      exact MeetsH.back rfl ⟨[], rfl, trivial, (LnRatio.wide hp ne).2 post⟩
  · have eq : n = 7#64 := by
      wp_vals
      exact Limb.x86_last.1 z
    subst eq
    obtain ⟨k, hk, rfl⟩ : ∃ k < 33, c = BitVec.ofNat 64 (32+k) :=
      ⟨c.toNat - 32, by have := hp.2.2.2; omega, BitVec.eq_of_toNat_eq (by
        have := hp.2.2.2
        rw [BitVec.toNat_ofNat]; omega)⟩
    clear z
    have room := hp.1.room
    have at_ (i : Nat) (lt : i < 7) : (r + BitVec.ofNat 64 (8*i)).toNat = r.toNat + 8*i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (7#64 : W64).toNat = 7 := rfl
      omega
    have v := (Blocks.start K).borrow hp.1 (by decide) fun _ m => nomatch m
    have t := rows k hk
    refine LnRatio.entry rom v 0 (by simp) _ _ (by wp_vals; rfl) (t 0 (by decide))
      rfl fun K' v => ?_
    refine LnRatio.entry rom v 1 (by simp) _ _ (by wp_vals; rfl) (t 1 (by decide))
      (at_ 1 (by decide)) fun K' v => ?_
    refine LnRatio.entry rom v 2 (by simp) _ _ (by wp_vals; rfl) (t 2 (by decide))
      (at_ 2 (by decide)) fun K' v => ?_
    refine LnRatio.entry rom v 3 (by simp) _ _ (by wp_vals; rfl) (t 3 (by decide))
      (at_ 3 (by decide)) fun K' v => ?_
    refine LnRatio.entry rom v 4 (by simp) _ _ (by wp_vals; rfl) (t 4 (by decide))
      (at_ 4 (by decide)) fun K' v => ?_
    subst hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, LnRatio.small v rfl⟩

end LnRatio

namespace LnMantissa

machine_literal prog := (X64.hcfg [] [lnRatio, twoAtanh] lnMantissa.call).prog
  lnMantissa.call.args 100

theorem right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ [lnRatio, twoAtanh], X64.HFn E Ab d) :
    X64.HFn E Ab lnMantissa := by
  refine X64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [r, m, n], _ => ?_
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [lnMantissa, LnMantissa.callee, Calls64.asif_m64_ln_mantissa, X64.call]
  have ⟨p1, st⟩ := LnMantissa.steps hp
  repeat wp_step
  refine Prog.heap0 e rfl [r, m >>> 52, n] ?_ p1 fun K' post => ?_
  · simp only [List.map]
    wp_vals
    rfl
  have ⟨p2, st⟩ := st K' post
  repeat wp_step
  refine Prog.heap0 e rfl [r, m <<< 5 - (m >>> 52) <<< 57, m <<< 5 + (m >>> 52) <<< 57,
    LnMantissa.terms n, n] ?_ p2 fun K' post => ?_
  · simp only [List.map]
    wp_vals
    rw [LnMantissa.third hp.2.1 hp.2.2.1]
    rw [show Bi.add.eval (Bi.shl.eval (Bi.shr.eval m 52#64) 57#64) (Bi.shl.eval m 5#64) =
      m <<< 5 + (m >>> 52) <<< 57 from BitVec.add_comm ..]
    rfl
  have post := st K' post
  repeat wp_step
  subst hQ
  exact MeetsH.back rfl ⟨[], rfl, trivial, post⟩

end LnMantissa

namespace LnTerm

/-- What `ln_term` calls. -/
abbrev callees : HCallees := [Limbs.callee Calls64.asif_m64_limbs,
  Free.callee Calls64.asif_m64_free, Copy.callee Calls64.asif_m64_copy,
  MulLimb.callee Calls64.asif_m64_mul_limb, Shr.callee Calls64.asif_m64_shr,
  Add.callee Calls64.asif_m64_add]

machine_literal prog := (X64.hcfg [] callees lnTerm.call).prog lnTerm.call.args 200

/-- `cmovne` after the test of `minus`. -/
theorem pick (m a b : W64) :
    Tr.sel.eval (Bi.xor.eval (Bi.eq.eval ((Un.zext 32).eval m) 0#64) 1#64) a b =
      cond (lo m != 0#32) a b := by
  have e : ((Un.zext 32).eval m == 0#64) = (lo m == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by rw [← LnSide.lo_zext, h]; rfl, fun h => by
      show up (lo m) = _
      rw [h]; rfl⟩
  show (cond ((cond ((Un.zext 32).eval m == 0#64) 1#64 0#64 : W64) ^^^ 1#64 == 0#64) b a : W64) = _
  unfold bne
  rw [e]
  cases lo m == 0#32 <;> rfl

theorem right {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.HFn E Ab d) :
    X64.HFn E Ab lnTerm := by
  refine X64.hfn_line prog.eq (by decide +kernel) rfl (fun _ m => nomatch m) h ?_
  intro X K args regs ret rom e hl hp
  match args, hl with
  | [pos, neg, a, c, d, s, minus, n], _ => ?_
  obtain ⟨ap, an, aa, off, n0⟩ : LnTerm.pre [pos, neg, a, c, d, s, minus, n] K := hp
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold prog
  dsimp only [lnTerm, LnTerm.callee, Calls64.asif_m64_ln_term, X64.call]
  have v := Blocks.start K
  repeat wp_step
  ln_call e v u u0 := Limbs.on v rfl n0
  ln_call e v := Copy.on v 0 rfl (by ln_len) (v.kept aa n0 (by simp))
  ln_call e v _r _q := MulLimb.on v 0 rfl (by ln_len)
  ln_call e v _r _q := MulLimb.on v 0 rfl (by ln_len)
  ln_call e v := Shr.on v 0 rfl (by ln_len)
  have v := v.lend an n0 (by simp)
  have v := v.lend ap n0 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl) o
    · unfold Block.size
      rw [Heap.words_length]
      exact off.symm
    · cases o)
  by_cases z : lo minus = 0#32
  · refine LnSide.call1 e rfl [pos, u, n] ?_ (Add.on v 0 rfl (by ln_len)
      (v.source 2 rfl (by decide) (by ln_len))) fun _ K' p => ?_
    · simp only [List.map_cons, List.map_nil]
      wp_vals
      rw [pick, z]
      rfl
    obtain ⟨-, v⟩ := p
    ln_list v
    ln_call e v := Free.on v 2 rfl u0
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, LnTerm.done v ?_⟩
    rw [LnTerm.totals_pos z]
    wp_vals
    rw [LnSide.lo_zext]
  · refine LnSide.call1 e rfl [neg, u, n] ?_ (Add.on v 1 rfl (by ln_len)
      (v.source 2 rfl (by decide) (by ln_len))) fun _ K' p => ?_
    · simp only [List.map_cons, List.map_nil]
      wp_vals
      rw [pick, bne_iff_ne.2 z]
      rfl
    obtain ⟨-, v⟩ := p
    ln_list v
    ln_call e v := Free.on v 2 rfl u0
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, LnTerm.done v ?_⟩
    rw [LnTerm.totals_neg z]
    wp_vals
    rw [LnSide.lo_zext]

end LnTerm

end AsIf.X86.Machine64
