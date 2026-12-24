import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LnSide

/-!
The PTX text of `asif_m64_ln_ratio`, `asif_m64_ln_mantissa` and `asif_m64_ln_term` keeps the
contracts of the CPU functions, if the functions that it calls do.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

/-- `ptx_new e v u u0 u8 := limbs_on v n0` is `heap_call` for `asif_m64_limbs`. The new array is at
`u`, `u0 : u ≠ 0` and `u8` says that it is aligned. -/
macro "ptx_new " e:ident v:ident u:ident u0:ident u8:ident " := " t:term : tactic => `(tactic| (
  refine Prog.call1 (S := ?S) $e rfl ?args ?ha ?ht ?hk
  case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
  case ht => exact $t
  clear $v
  intro $u:ident K' p
  obtain ⟨$u0, $u8, $v⟩ := p
  ln_list $v
  repeat wp_step))

/-- `setp.ne` and `bra`. -/
theorem LnSide.same {a b : W64} : (Bi.xor.eval (Bi.eq.eval a b) 1#64 == 0#64) = true ↔ a = b := by
  show ((cond (a == b) 1#64 0#64 ^^^ 1#64 : W64) == 0#64) = true ↔ _
  rw [← beq_iff_eq (a := a)]
  cases a == b <;> simp

theorem LnSide.other {a b : W64} :
    (Bi.xor.eval (Bi.eq.eval a b) 1#64 == 0#64) = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, LnSide.same]

ptx_hlift asif_m64_ln_ratio

namespace LnRatio

/-- `st.b64` in the only array. -/
theorem stored {X : HCtx} {Q : Post} {h K : Heap} {ρ : Defs} {j : Nat} {a : Val} {k : Prog}
    {q : Nat} {l : List W64} {o : Bool} (v : Blocks h [⟨q, l, o⟩] K) (m : Nat) (lt : m < l.length) (x : W64)
    (hx : ρ j = x) (ha : (a.eval X.base ρ).toNat = q + 8*m)
    (w : ∀ K', Blocks h [⟨q, setNth l m x, o⟩] K' → k.wpH X Q K' ρ) :
    (Prog.put 8 a (.node j) k).wpH X Q K ρ := by
  have ⟨al, v⟩ := v.store 0 rfl lt x
  exact Prog.put_at _ x ha hx al (w _ v)

/-- One entry of the row: `ld.b64` from the table and `st.b64`. -/
macro "ptx_row " v:ident hb:ident rom:ident t:term:max g:term:max i:num a:term:max : tactic =>
  `(tactic| (
    ptx_gate (aligned_add (k := 3) (aligned_add (k := 3) $hb rfl) (aligned_mul (k := 3) rfl))
    refine Prog.rom_atH $rom _ _ (by wp_vals; rfl) ($t $i (by decide)).1 ($t $i (by decide)).2 ?_
    ptx_gate $g
    refine stored $v $i (by simp) _ rfl (by wp_vals; exact $a) ?_
    clear $v
    intro K' $v:ident))

/-- The row of the table for `c`, at the offset that the code computes. -/
theorem rows : ∀ k < 33, ∀ i < 5,
    let a := Bi.mul.eval (BitVec.ofNat 64 (32+k)) 40#64
    ((Lib.ASIF_M64_LN.chunk.off ≤ (BitVec.ofNat 64 (2^64-1280+8*i) + a).toNat ∧
      (BitVec.ofNat 64 (2^64-1280+8*i) + a).toNat + 8 ≤
        Lib.ASIF_M64_LN.chunk.off + Lib.ASIF_M64_LN.chunk.size) ∧
    Lib.ASIF_M64_LN.chunk.get 8 (BitVec.ofNat 64 (2^64-1280+8*i) + a) =
      nth (get ASIF_M64_LN (BitVec.ofNat 64 (32+k) - 32#64)) i) := by decide +kernel

/-- `asif_m64_ln_ratio` -/
theorem right {W : World} (h : HasMath64 W)
    (two_atanh : HFulfils W Lib.asif_m64_two_atanh HSpecs.asif_m64_two_atanh) :
    HFulfils W Lib.asif_m64_ln_ratio HSpecs.asif_m64_ln_ratio := by
  ptx_hstart asif_m64_ln_ratio []
  intro X K args regs ret hb rom e hl hp
  match args, hl with
  | [r, c, n], _ => ?_
  obtain ⟨hp, r8, -⟩ := hp
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ln_ratio.prog
  dsimp only [HSpecs.asif_m64_ln_ratio, HSpec.on, Calls64.asif_m64_ln_ratio, Spec.of]
  repeat wp_step
  wp_branch
  all_goals
    rename_i z
    repeat wp_step
  · have ne : n ≠ 7#64 := by
      wp_vals
      exact LnSide.other.1 z
    refine call0 e rfl [r, c - 32#64, c + 32#64, n*21#64 - 42#64, n] ?_ (by eights)
      ⟨(LnRatio.wide (vs := []) (h' := K) hp ne).1, fun K' post => post⟩ fun K' post => ?_
    · simp only [List.map]
      wp_vals
      rw [LnRatio.below, LnRatio.minus]
      rfl
    · repeat wp_step
      subst hQ
      exact MeetsH.back rfl ⟨[], rfl, trivial, (LnRatio.wide hp ne).2 post⟩
  · have eq : n = 7#64 := by
      wp_vals
      exact LnSide.same.1 z
    subst eq
    obtain ⟨k, hk, rfl⟩ : ∃ k < 33, c = BitVec.ofNat 64 (32+k) :=
      ⟨c.toNat - 32, by have := hp.2.2.2; omega, BitVec.eq_of_toNat_eq (by
        have := hp.2.2.2
        rw [BitVec.toNat_ofNat]; omega)⟩
    clear z
    have v := (Blocks.start K).borrow hp.1 (by decide) fun _ m => nomatch m
    have t := rows k hk
    have room := hp.1.room
    have at_ (i : Nat) (lt : i < 7) : (r + BitVec.ofNat 64 (8*i)).toNat = r.toNat + 8*i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (7#64 : W64).toNat = 7 := rfl
      omega
    ptx_row v hb rom t r8 0 rfl
    ptx_row v hb rom t (aligned_add (k := 3) r8 rfl) 1 (at_ 1 (by decide))
    ptx_row v hb rom t (aligned_add (k := 3) r8 rfl) 2 (at_ 2 (by decide))
    ptx_row v hb rom t (aligned_add (k := 3) r8 rfl) 3 (at_ 3 (by decide))
    ptx_row v hb rom t (aligned_add (k := 3) r8 rfl) 4 (at_ 4 (by decide))
    subst hQ
    exact MeetsH.back rfl ⟨[], rfl, trivial, LnRatio.small v rfl⟩

end LnRatio

ptx_hlift asif_m64_ln_mantissa

/-- `asif_m64_ln_mantissa` -/
theorem LnMantissa.right {W : World} (h : HasMath64 W)
    (ln_ratio : HFulfils W Lib.asif_m64_ln_ratio HSpecs.asif_m64_ln_ratio)
    (two_atanh : HFulfils W Lib.asif_m64_two_atanh HSpecs.asif_m64_two_atanh) :
    HFulfils W Lib.asif_m64_ln_mantissa HSpecs.asif_m64_ln_mantissa := by
  ptx_hstart asif_m64_ln_mantissa []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [r, m, n], _ => ?_
  obtain ⟨hp, r8, -⟩ := hp
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ln_mantissa.prog
  dsimp only [HSpecs.asif_m64_ln_mantissa, HSpec.on, Calls64.asif_m64_ln_mantissa, Spec.of]
  have ⟨p1, st⟩ := LnMantissa.steps hp
  repeat wp_step
  refine call0 e rfl [r, m >>> 52, n] ?_ (by eights) ⟨p1, fun K' post => post⟩ fun K' post => ?_
  · simp only [List.map]
    wp_vals
    rfl
  have ⟨p2, st⟩ := st K' post
  repeat wp_step
  refine call0 e rfl [r, m <<< 5 - (m >>> 52) <<< 57, m <<< 5 + (m >>> 52) <<< 57,
    LnMantissa.terms n, n] ?_ (by eights) ⟨p2, fun K' post => post⟩ fun K' post => ?_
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

namespace LnTerm

theorem eq_self (a : W64) : Bi.eq.eval a a = 1#64 := by
  show (cond (a == a) 1#64 0#64 : W64) = _
  rw [beq_self_eq_true]
  rfl

theorem eq_other {a b : W64} (h : a ≠ b) : Bi.eq.eval a b = 0#64 := by
  show (cond (a == b) 1#64 0#64 : W64) = _
  rw [beq_false_of_ne h]
  rfl

/-- The text puts `pos` and `neg` on the stack, at the addresses `p` and `q`, and reads one of
them. -/
theorem slots {p q : W64} (ne : q ≠ p) (t pos neg : W64) :
    Bi.or.eval (Bi.eq.eval (Tr.sel.eval t p q) p) (Bi.eq.eval (Tr.sel.eval t p q) q) ≠ 0#64 ∧
      Tr.sel.eval (Bi.eq.eval (Tr.sel.eval t p q) p) pos
        (Tr.sel.eval (Bi.eq.eval (Tr.sel.eval t p q) q) neg 0#64) = cond (t == 0#64) neg pos := by
  have e : Tr.sel.eval t p q = cond (t == 0#64) q p := rfl
  rw [e]
  cases t == 0#64
  · rw [show cond false q p = p from rfl, eq_self, eq_other ne.symm]
    exact ⟨by decide, rfl⟩
  · rw [show cond true q p = q from rfl, eq_self, eq_other ne]
    exact ⟨by decide, rfl⟩

theorem apart (b : W64) : b + 0xfffffffffffffff8#64 ≠ b + 0xfffffffffffffff0#64 := fun e =>
  absurd ((BitVec.add_right_inj b).1 e) (by decide)

/-- `setp.eq.b32` with 0. -/
theorem positive (m : W64) :
    (Bi.eq.eval ((Un.zext 32).eval m) 0#64 == 0#64) = !(lo m == 0#32) := by
  have e : ((Un.zext 32).eval m == 0#64) = (lo m == 0#32) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => by rw [← LnSide.lo_zext, h]; rfl, fun h => by
      show up (lo m) = _
      rw [h]; rfl⟩
  show ((cond ((Un.zext 32).eval m == 0#64) 1#64 0#64 : W64) == 0#64) = _
  rw [e]
  cases lo m == 0#32 <;> rfl

end LnTerm

ptx_hlift asif_m64_ln_term

/-- `asif_m64_ln_term` -/
theorem LnTerm.right {W : World} (h : HasMath64 W)
    (limbs : HFulfils W Lib.asif_m64_limbs HSpecs.asif_m64_limbs)
    (copy : HFulfils W Lib.asif_m64_copy HSpecs.asif_m64_copy)
    (mul_limb : HFulfils W Lib.asif_m64_mul_limb HSpecs.asif_m64_mul_limb)
    (shr : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr)
    (add : HFulfils W Lib.asif_m64_add HSpecs.asif_m64_add)
    (free : HFulfils W Lib.asif_m64_free HSpecs.asif_m64_free) :
    HFulfils W Lib.asif_m64_ln_term HSpecs.asif_m64_ln_term := by
  ptx_hstart asif_m64_ln_term []
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [pos, neg, a, c, d, s, minus, n], _ => ?_
  obtain ⟨hp, p8, m8, a8, -⟩ := hp
  obtain ⟨ap, an, aa, off, n0⟩ : LnTerm.pre [pos, neg, a, c, d, s, minus, n] K := hp
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ln_term.prog
  dsimp only [HSpecs.asif_m64_ln_term, HSpec.on, Calls64.asif_m64_ln_term, Spec.of]
  have v := Blocks.start K
  repeat wp_step
  ptx_new e v u u0 u8 := limbs_on v n0
  ptx_call e v := Copy.on v 0 rfl (by ln_len) (v.kept aa n0 (by simp))
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by ln_len)
  ptx_call e [⟨-, v⟩] := MulLimb.on v 0 rfl (by ln_len)
  ptx_call e v := Shr.on v 0 rfl (by ln_len)
  have v := v.lend an n0 (by simp)
  have v := v.lend ap n0 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl) o
    · unfold Block.size
      rw [Heap.words_length]
      exact off.symm
    · cases o)
  refine Prog.need_holds ?_ ?_
  · unfold Need.holds
    wp_vals
    exact (LnTerm.slots (LnTerm.apart _) _ 0#64 0#64).1
  repeat wp_step
  by_cases z : lo minus = 0#32
  · refine call1 e rfl [pos, u, n] ?_ (by eights) (Add.on v 0 rfl (by ln_len)
      (v.source 2 rfl (by decide) (by ln_len))) fun _ K' p => ?_
    · simp only [List.map_cons, List.map_nil]
      wp_vals
      rw [(LnTerm.slots (LnTerm.apart _) ..).2, LnTerm.positive, z]
      rfl
    obtain ⟨-, v⟩ := p
    ln_list v
    ptx_call e v := Free.on v 2 rfl u0
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, LnTerm.done v ?_⟩
    rw [LnTerm.totals_pos z]
    wp_vals
    rw [LnSide.lo_zext]
  · refine call1 e rfl [neg, u, n] ?_ (by eights) (Add.on v 1 rfl (by ln_len)
      (v.source 2 rfl (by decide) (by ln_len))) fun _ K' p => ?_
    · simp only [List.map_cons, List.map_nil]
      wp_vals
      rw [(LnTerm.slots (LnTerm.apart _) ..).2, LnTerm.positive, beq_false_of_ne z]
      rfl
    obtain ⟨-, v⟩ := p
    ln_list v
    ptx_call e v := Free.on v 2 rfl u0
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, LnTerm.done v ?_⟩
    rw [LnTerm.totals_neg z]
    wp_vals
    rw [LnSide.lo_zext]

end AsIf.GPU.PTX64.Machine64
