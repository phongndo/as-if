import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.LnTwo
import AsIf.GPU.PTX64.Math64.Mul
import AsIf.GPU.PTX64.Math64.Shr

/-!
The PTX text of `asif_m64_exp_limbs`: a loop that adds the terms of the series and a loop for the
eight squares. It gives back all memory that it takes.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym

set_option maxRecDepth 100000

-- At the first loop: whether `minus` is 0, the own arrays, and the number of steps to do. At the
-- second loop: the own arrays and the number of squares to do.
ptx_heap_lift asif_m64_exp_limbs [(0x3d, {
    vars := [(138, .word, 1), (144, .word, 64), (152, .word, 64), (160, .word, 64),
      (164, .word, 64)]
    regs := [(64, .node 64), (132, .plus 24 (2^64 - 1)), (136, .node 0), (140, .node 24),
      (475, .node 65)] }),
  (0x6b, {
    vars := [(144, .word, 64), (152, .word, 64), (160, .word, 64), (168, .word, 64)]
    regs := [(64, .node 64), (132, .plus 24 (2^64 - 1)), (136, .node 0), (140, .node 24),
      (475, .node 65)] })]

namespace ExpLimbs

open Progs.asif_m64_exp_limbs Machine.ExpLimbs

def Inv (args : List W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [w, r, minus, n], [z, x, t, v, c] => off = 0x3d ∧
    z = Bi.eq.eval ((Un.zext 32).eval minus) 0#64 ∧
    (x.toNat % 8 = 0 ∧ t.toNat % 8 = 0 ∧ v.toNat % 8 = 0) ∧ Adding h w r minus n x t v c K
  | [w, r, minus, n], [x, t, v, c] => off = 0x6b ∧
    (x.toNat % 8 = 0 ∧ t.toNat % 8 = 0 ∧ v.toNat % 8 = 0) ∧ Squaring h w r minus n x t v c K
  | _, _ => False

/-- The number of steps to do: all squares come after the first loop. -/
def left (_ : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  cond (Nat.beq off 0x3d) ((vs.getD 4 0).toNat + 9) (vs.getD 3 0).toNat

/-- `6 n` as the text computes it. -/
theorem steps {n : W64} (hn : HyperSize n) : (Bi.mul.eval n 6#64).toNat = 6*n.toNat := by
  have := hn.2
  show (n * 6#64).toNat = _
  rw [BitVec.toNat_mul, show (6#64 : W64).toNat = 6 from rfl]
  omega

/-- `2 n` as the text computes it. -/
theorem twice {n : W64} (hn : HyperSize n) : (Bi.shl.eval n 1#64).toNat = 2*n.toNat := by
  have := hn.2
  rw [Limb.shl_one, BitVec.toNat_add]
  omega

/-- The array for a product. It is aligned too. -/
theorem limbs_twice {h K : Heap} {bs : List Block} {n q : W64} (v : Blocks h bs K)
    (e : q.toNat = 2*n.toNat) (n0 : 0 < n.toNat) :
    HSpecs.asif_m64_limbs.pre [q] K ∧ ∀ u K', HSpecs.asif_m64_limbs.post [q] K [u] K' →
      u ≠ 0#64 ∧ u.toNat % 8 = 0 ∧
        Blocks h (bs ++ [⟨u.toNat, Math64.limbs (2*n.toNat), true⟩]) K' :=
  e ▸ limbs_on v (e ▸ Nat.mul_pos (by decide) n0)

end ExpLimbs

/-- **The PTX text of `asif_m64_exp_limbs` is right.** -/
theorem exp_limbs {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_exp_limbs HSpecs.asif_m64_exp_limbs := by
  ptx_heap_start asif_m64_exp_limbs [limbs h y, free h y, copy, shr, whole, mul, part, div_limb,
    add, sub] ExpLimbs.Inv ExpLimbs.left
  · intro X K args regs ret _ _ e hl hp
    match args, hl with
    | [w, r, minus, n], _ => ?_
    obtain ⟨⟨wa, ra, o, hn⟩, w8, r8, -⟩ := hp
    replace w8 : w.toNat % 8 = 0 := w8
    replace r8 : r.toNat % 8 = 0 := r8
    have len : (K.words 8 w.toNat n.toNat).length = n.toNat := Heap.words_length ..
    have v := (Blocks.start K).borrow wa hn.1 fun _ m => nomatch m
    generalize hQ : MeetsH _ _ _ _ _ _ = Q
    unfold Progs.asif_m64_exp_limbs.first
    dsimp only [HSpecs.asif_m64_exp_limbs, HSpec.on, Calls64.asif_m64_exp_limbs, Spec.of]
    repeat wp_step
    heap_call e [⟨x0, x8, v⟩] := limbs_on v hn.1
    blocks_list v
    heap_call e [⟨t0, t8, v⟩] := limbs_on v hn.1
    blocks_list v
    rename_i q hq
    heap_call e [⟨v0, v8, v⟩] := ExpLimbs.limbs_twice v (hq ▸ ExpLimbs.twice hn) hn.1
    blocks_list v
    ptx_call e v := Copy.on v 1 rfl (by own_len len)
      (Machine.ExpLimbs.kept v rfl ra hn.1 (by rw [len]; exact o))
    ptx_call e v := Shr.on (s := 8#64) v 1 rfl (by own_len len)
    ptx_call e v := Whole.on v 0 rfl len hn.1
    wp_branch
    all_goals rename_i z
    · repeat wp_step
      unfold Prog.wpH
      subst hQ
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact ⟨rfl, rfl, ⟨x8, t8, v8⟩, .start hn ⟨x0, t0, v0⟩ (ExpLimbs.steps hn) v⟩
    · have z : (0#64 : W64).toNat = 6*n.toNat := by
        wp_vals
        rw [← ExpLimbs.steps hn, Limb.x86_last.1 z]
      exact absurd z (by have := hn.1; rw [show (0#64 : W64).toNat = 0 from rfl]; omega)
  · intro X h K args regs ret _ _ e hl hp d hd vs hv inv
    rcases List.mem_cons.1 hd with rfl | hd
    · match args, hl, vs, hv with
      | [w, r, minus, n], _, [z, x, t, v, c], _ => ?_
      obtain ⟨⟨-, -, -, hn⟩, w8, -, -⟩ := hp
      replace w8 : w.toNat % 8 = 0 := w8
      obtain ⟨-, rfl, ⟨x8, t8, v8⟩, g⟩ := inv
      obtain ⟨k, a, b, d, lt, rfl, c0, ne, len, s, v⟩ := g.found hn
      generalize hQ : MeetsH _ _ _ _ _ _ = Q
      show Progs.asif_m64_exp_limbs.body1.wpH _ _ _ _
      unfold Progs.asif_m64_exp_limbs.body1
      dsimp only [HSpecs.asif_m64_exp_limbs, HSpec.on, Calls64.asif_m64_exp_limbs, Spec.of]
      repeat wp_step
      ptx_call e v := Mul.on v 3 rfl (by own_len len) (v.source 0 rfl (by decide) (by own_len len))
        (v.source 1 rfl (by decide) (by own_len len))
      ptx_call e v := Part.on (lw := n.toNat - 1) v 2 rfl (by own_len len)
        (v.source 3 rfl (by decide) (Defined.mul_length .. |>.trans len.2.1))
        (Machine.ExpLimbs.low hn.1) (by have := hn.1; omega)
      ptx_carry e v := DivLimb.on v 2 rfl (by own_len len) c0
      ptx_call e v := Whole.on v 0 rfl (by own_len len) hn.1
      wp_branch
      all_goals rename_i f
      · have f' : lo minus = 0#32 := by
          wp_vals
          exact Machine.ExpLimbs.zext_zero.1 (Limb.zero_iff.1 f)
        replace s := Machine.ExpLimbs.series_succ s (Machine.ExpLimbs.term_add f')
        clear f
        ptx_carry e v := Add.on v 0 rfl (by own_len len) (v.source 2 rfl (by decide)
          (by own_len len))
        wp_branch
        all_goals rename_i q
        all_goals
          unfold Prog.wpH
          subst hQ
          refine MeetsH.head rfl rfl ?_
          wp_ends
          wp_prune
          wp_inline
          rw [DivLimb.pred] at q
        · exact ⟨⟨rfl, ⟨x8, t8, v8⟩, Machine.ExpLimbs.Adding.last ne v hn lt (Limb.zero_iff.1 q) s⟩,
            Machine.ExpLimbs.less_last _⟩
        · rw [DivLimb.pred]
          exact ⟨⟨rfl, rfl, ⟨x8, t8, v8⟩, Machine.ExpLimbs.Adding.next ne v hn lt
              (Limb.zero_ne.1 q) s⟩,
            Machine.ExpLimbs.less_count lt (by have := hn.2; omega) 9⟩
      · have f' : lo minus ≠ 0#32 := by
          wp_vals
          exact fun g => Limb.zero_ne.1 f (Machine.ExpLimbs.zext_zero.2 g)
        replace s := Machine.ExpLimbs.series_succ s (Machine.ExpLimbs.term_sub f')
        clear f
        ptx_carry e v := Sub.on v 0 rfl (by own_len len) (v.source 2 rfl (by decide)
          (by own_len len))
        wp_branch
        all_goals rename_i q
        all_goals
          unfold Prog.wpH
          subst hQ
          refine MeetsH.head rfl rfl ?_
          wp_ends
          wp_prune
          wp_inline
          rw [DivLimb.pred] at q
        · exact ⟨⟨rfl, ⟨x8, t8, v8⟩, Machine.ExpLimbs.Adding.last ne v hn lt (Limb.zero_iff.1 q) s⟩,
            Machine.ExpLimbs.less_last _⟩
        · rw [DivLimb.pred]
          exact ⟨⟨rfl, rfl, ⟨x8, t8, v8⟩, Machine.ExpLimbs.Adding.next ne v hn lt
              (Limb.zero_ne.1 q) s⟩,
            Machine.ExpLimbs.less_count lt (by have := hn.2; omega) 9⟩
    · cases List.mem_singleton.1 hd
      match args, hl, vs, hv with
      | [w, r, minus, n], _, [x, t, v, c], _ => ?_
      obtain ⟨⟨-, -, -, hn⟩, w8, -, -⟩ := hp
      replace w8 : w.toNat % 8 = 0 := w8
      obtain ⟨-, ⟨x8, t8, v8⟩, g⟩ := inv
      obtain ⟨k, a, b, d, lt, rfl, ne, len, s, v⟩ := g.found hn
      replace s := Machine.ExpLimbs.powers_succ s rfl
      generalize hQ : MeetsH _ _ _ _ _ _ = Q
      show Progs.asif_m64_exp_limbs.body2.wpH _ _ _ _
      unfold Progs.asif_m64_exp_limbs.body2
      dsimp only [HSpecs.asif_m64_exp_limbs, HSpec.on, Calls64.asif_m64_exp_limbs, Spec.of]
      repeat wp_step
      ptx_call e v := Copy.on v 2 rfl (by own_len len)
        (v.source 0 rfl (by decide) (by own_len len))
      ptx_call e v := Mul.on v 3 rfl (by own_len len) (v.source 2 rfl (by decide) (by own_len len))
        (v.source 2 rfl (by decide) (by own_len len))
      ptx_call e v := Part.on (lw := n.toNat - 1) v 0 rfl (by own_len len)
        (v.source 3 rfl (by decide) (Defined.mul_length .. |>.trans len.2.1))
        (Machine.ExpLimbs.low hn.1) (by have := hn.1; omega)
      wp_branch
      all_goals rename_i y'
      · have y' : BitVec.ofNat 64 (8 - k) - 1#64 = 0#64 := by
          wp_vals
          rw [DivLimb.pred] at y'
          exact Limb.zero_iff.1 y'
        ptx_call e v := Free.on v 1 rfl ne.1
        ptx_call e v := Free.on v 1 rfl ne.2.1
        ptx_call e v := Free.on v 1 rfl ne.2.2
        unfold Prog.wpH
        subst hQ
        exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Machine.ExpLimbs.Squaring.done hn lt y' s v⟩
      · unfold Prog.wpH
        subst hQ
        refine MeetsH.head rfl rfl ?_
        wp_ends
        wp_prune
        wp_inline
        rw [DivLimb.pred] at y' ⊢
        have y' := Limb.zero_ne.1 y'
        exact ⟨⟨rfl, ⟨x8, t8, v8⟩, Machine.ExpLimbs.Squaring.next ne v lt y' s⟩,
          Machine.ExpLimbs.less_count lt (by decide) 0⟩

end AsIf.GPU.PTX64.Machine64
