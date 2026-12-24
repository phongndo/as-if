import AsIf.GPU.PTX64.HeapLoop
import AsIf.Machine.Math64.LimbLoops

/-!
**The PTX text of `asif_m64_shr` keeps the contract `Shr`**: it shifts the number of an array to the
right, by any amount, and changes nothing else.

The code reads the two limbs of a step at the end of the step before it, so they belong to the
invariant.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.LimbLoops

set_option maxRecDepth 100000

-- Eight times the number of limbs that the shift skips, the amounts for the lower and for the upper
-- limb, the number of the upper limb, the address, the number of steps to do and the two limbs.
ptx_heap_lift asif_m64_shr [(0x10, {
    vars := [(136, .word, 64), (145, .word, 6), (153, .word, 6), (164, .word, 64),
      (168, .word, 64), (172, .word, 64), (176, .word, 64), (180, .word, 64)]
    regs := [(64, .node 64), (144, .node 8), (475, .node 65)] })]

namespace Shr

open Progs.asif_m64_shr

abbrev spec : HSpec := HSpecs.asif_m64_shr
abbrev call : Call := Lib.asif_m64_shr.hcall spec

/-- The amount for the lower limb. -/
def low6 (s : W64) : W64 := Bi.and.eval (Un.eval (.zext 32) s) 63#64

/-- The amount for the upper limb, after a shift by one. -/
def high6 (s : W64) : W64 :=
  Bi.and.eval (Bi.xor.eval (Un.eval (.zext 32) s) 4294967295#64) 63#64

/-- The limb that is `k` limbs after limb `i` in the skipped array. -/
def next (h : Heap) (r n s : W64) (i k : Nat) : W64 :=
  limb (h.words 8 r.toNat n.toNat) n.toNat (i + (udiv (lo s) 64#32).toNat + k)

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [r, n, s], [q, c, w, t, d, m, x, y] => ∃ i : W64, i.toNat < n.toNat ∧
      q = Bi.shl.eval (skipped s) 3#64 ∧ c = low6 s ∧ w = high6 s ∧ t = skipped s + i + 1#64 ∧
      d = r + 8#64 * i ∧ m = n - i ∧ x = next h r n s i.toNat 0 ∧ y = next h r n s i.toNat 1 ∧
      K = h.fill 8 r.toNat (shifted (h.words 8 r.toNat n.toNat) n.toNat (lo s) i.toNat)
  | _, _ => False

/-- The number of steps to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 5 0).toNat

theorem and63 (w : W64) : (w &&& 63#64).toNat = w.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `shr.u64` and `shl.b64` give 0 for an amount above 63. The code has none. -/
theorem in_range (w a b : W64) :
    Tr.sel.eval (Bi.ult.eval (Bi.and.eval w 63#64) 64#64) a b = a := by
  have e : BitVec.ult (w &&& 63#64) 64#64 = true := by
    rw [BitVec.ult, and63, show (64#64 : W64).toNat = 64 from rfl]
    exact decide_eq_true (Nat.mod_lt _ (by decide))
  show Tr.sel.eval (bit64 (BitVec.ult (w &&& 63#64) 64#64)) a b = a
  rw [e]; rfl

/-- `shr`, `shl` twice and `or`. -/
theorem joins {s x y low high : W64} (hx : x = low) (hy : y = high) :
    Bi.or.eval
      (Tr.sel.eval (Bi.ult.eval (high6 s) 64#64) (Bi.shl.eval (Bi.shl.eval y 1#64) (high6 s)) 0#64)
      (Tr.sel.eval (Bi.ult.eval (low6 s) 64#64) (Bi.shr.eval x (low6 s)) 0#64) =
      joined low high (urem (lo s) 64#32) := by
  rw [← arm_joined hx hy]
  unfold high6 low6
  rw [in_range, in_range]
  show y <<< (1 % 64) <<< (BitVec.toNat (_ &&& _) % 64) ||| x >>> (BitVec.toNat (_ &&& _) % 64) = _
  rw [and63, and63, Nat.mod_mod, Nat.mod_mod]
  rfl

/-- The loads for a step: each limb, or 0 after the end of the array. The terms are the number of
the lower limb, the address and the length of the array, the array, its alignment, the numbers of
the two limbs as words, their addresses, the loads, and what is left to show. -/
local macro "shr_loads " j:term:max r:term:max n:term:max pr:term:max
    r8:term:max t0:term:max t1:term:max a0:term:max a1:term:max ld:term:max
    fin:term:max : tactic => `(tactic| (
  repeat wp_step
  wp_branch
  · rename_i z
    have out : ¬ $j < BitVec.toNat $n := by
      wp_vals
      exact fun g => x86_above.1 z (Nat.lt_of_le_of_lt (Nat.le_of_eq $t0) g)
    repeat wp_step
    wp_branch
    · rename_i z'
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact $fin (limb_out out).symm (limb_out fun g => out (Nat.lt_of_succ_lt g)).symm
    · rename_i z'
      wp_vals
      exact absurd (Nat.lt_of_succ_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq (Eq.symm $t1))
        (x86_below.1 z'))) out
  · rename_i z
    have in0 : $j < BitVec.toNat $n := by
      wp_vals
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Eq.symm $t0)) (x86_below.1 z)
    ptx_gate (at8 $r8 ($a0 in0))
    refine Prog.peek_at (BitVec.toNat $r + 8*$j) ?_ (Heap.Array.get (Heap.Array.read $pr) in0)
      fun x hx => ?_
    · wp_vals
      exact $a0 in0
    rw [$ld _ (Nat.le_add_right _ _) in0, ← limb_in in0] at hx
    repeat wp_step
    wp_branch
    · rename_i z'
      have out : ¬ $j + 1 < BitVec.toNat $n := by
        wp_vals
        exact fun g => x86_above.1 z' (Nat.lt_of_le_of_lt (Nat.le_of_eq $t1) g)
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact $fin rfl (limb_out out).symm
    · rename_i z'
      have in1 : $j + 1 < BitVec.toNat $n := by
        wp_vals
        exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Eq.symm $t1)) (x86_below.1 z')
      ptx_gate (at8 $r8 ($a1 in1))
      refine Prog.peek_at (BitVec.toNat $r + 8*($j + 1)) ?_
        (Heap.Array.get (Heap.Array.read $pr) in1) fun y hy => ?_
      · wp_vals
        exact $a1 in1
      rw [$ld _ (Nat.le_succ_of_le (Nat.le_add_right _ _)) in1, ← limb_in in1] at hy
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      exact $fin rfl rfl))

theorem first_wp (X : HCtx) (h : Heap) (r n s ret : W64) (regs : Defs)
    (p : spec.pre [r, n, s] h) :
    first.wpH X (MeetsH cfg heads X.base call (Shr.post [r, n, s] h) (Inv [r, n, s] h)) h
      (Defs.start regs ret spec.args [r, n, s]) := by
  obtain ⟨p, r8, -⟩ := p
  have pr : h.Array 8 r.toNat n.toNat true := p
  have f := shr_fills (s := lo s)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold first
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i z
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    have e : n = 0#64 := by
      wp_vals
      exact Limb.zero_iff.1 z
    subst e
    exact f.start
  · rename_i z
    have lt : (0#64 : W64).toNat < n.toNat := by
      wp_vals
      exact Limb.zero_not.1 z
    have ⟨t0, t1⟩ := skip_nat (s := s) pr.room lt
    have a0 := skip_at (s := s) (i := 0#64) pr.room
    have a1 := skip_next (s := s) (i := 0#64) pr.room
    rw [BitVec.add_zero] at t0 t1
    rw [BitVec.mul_zero, BitVec.add_zero] at a0 a1
    have ld : ∀ j, (0#64 : W64).toNat ≤ j → j < n.toNat →
        BitVec.ofNat 64 (h.mem.read (r.toNat + 8*j) 8) = nth (h.words 8 r.toNat n.toNat) j := by
      intro j _ lt
      have e := f.load (i := 0) pr (Nat.zero_le j) lt
      rwa [← f.start] at e
    have fin : ∀ {x y : W64}, x = next h r n s (0#64 : W64).toNat 0 →
        y = next h r n s (0#64 : W64).toNat 1 → Inv [r, n, s] h 0x10
          [Bi.shl.eval (skipped s) 3#64, low6 s, high6 s, skipped s + 1#64, r, n, x, y] h :=
      fun hx hy => ⟨0#64, lt, rfl, rfl, rfl, by rw [BitVec.add_zero], (BitVec.add_zero r).symm,
        (BitVec.sub_zero n).symm, hx, hy, f.start⟩
    shr_loads ((0#64 : W64).toNat + (udiv (lo s) 64#32).toNat) r n pr r8 t0 t1 a0 a1 ld fin

theorem body_wp (X : HCtx) (h K : Heap) (r n s ret q c w t d m x y : W64) (regs : Defs)
    (p : spec.pre [r, n, s] h) (inv : Inv [r, n, s] h 0x10 [q, c, w, t, d, m, x, y] K) :
    body1.wpH X (MeetsH cfg heads X.base call (Shr.post [r, n, s] h) fun off us K' =>
        Inv [r, n, s] h off us K' ∧
          left [r, n, s] h off us K' < left [r, n, s] h 0x10 [q, c, w, t, d, m, x, y] K) K
      ((Defs.start regs ret spec.args [r, n, s]).loop 128 [q, c, w, t, d, m, x, y]) := by
  obtain ⟨i, lt, rfl, rfl, rfl, rfl, rfl, rfl, hx, hy, rfl⟩ := inv
  obtain ⟨p, r8, -⟩ := p
  have pr : h.Array 8 r.toNat n.toNat true := p
  have f := shr_fills (s := lo s)
    (Heap.words_length (h := h) (k := 8) (p := r.toNat) (n := n.toNat))
  unfold body1
  ptx_gate (at_limb r8 i)
  refine Prog.put_at (r.toNat + 8*i.toNat)
    (shrWord (h.words 8 r.toNat n.toNat) n.toNat (lo s) i.toNat) ?_ ?_ (pr.get lt) ?_
  · wp_vals
    exact Limb.mul_at (Limb.limit pr lt)
  · wp_vals
    exact joins rfl rfl
  rw [f.store lt rfl, ← Limb.succ (n := n) lt]
  repeat wp_step
  wp_branch
  · unfold Prog.wpH
    rename_i u
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    wp_vals
    rw [shr_run, last lt (x86_end.1 u), Limb.succ (n := n) lt]
  · rename_i u
    have lt' : (i + 1#64).toNat < n.toNat := by
      wp_vals
      exact more lt (x86_on.1 u)
    have ⟨t0, t1⟩ := skip_nat (s := s) pr.room lt'
    have a0 := skip_at (s := s) pr.room (i := i + 1#64)
    have a1 := skip_next (s := s) pr.room (i := i + 1#64)
    rw [← BitVec.add_assoc] at t0 t1
    rw [← Limb.mul_next] at a0 a1
    have ld := fun j (le : (i + 1#64).toNat ≤ j) (lt : j < n.toNat) => f.load pr le lt
    have fin : ∀ {x' y' : W64}, x' = next h r n s (i + 1#64).toNat 0 →
        y' = next h r n s (i + 1#64).toNat 1 →
        Inv [r, n, s] h 0x10 [Bi.shl.eval (skipped s) 3#64, low6 s, high6 s,
          skipped s + i + 1#64 + 1#64, r + 8#64 * i + 8#64, n - i + 18446744073709551615#64, x', y']
          (h.fill 8 r.toNat
            (shifted (h.words 8 r.toNat n.toNat) n.toNat (lo s) (i + 1#64).toNat)) ∧
        (n - i + 18446744073709551615#64).toNat < (n - i).toNat :=
      fun hx hy => ⟨⟨i + 1#64, lt', rfl, rfl, rfl, by rw [BitVec.add_assoc (skipped s)],
        Limb.mul_next r i, Limb.sub_next n i, hx, hy, rfl⟩, left_down lt⟩
    shr_loads ((i + 1#64).toNat + (udiv (lo s) 64#32).toNat) r n pr r8 t0 t1 a0 a1 ld fin

end Shr

/-- **The PTX text of `asif_m64_shr` is right.** -/
theorem shr {W : World} : HFulfils W Lib.asif_m64_shr HSpecs.asif_m64_shr := by
  ptx_heap_start asif_m64_shr [] Shr.Inv Shr.left
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [r, n, s], _ => exact Shr.first_wp X K r n s ret regs p
  · intro X h K args regs ret _ _ _ hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [r, n, s], _, [q, c, w, t, d, m, x, y], _ =>
      exact Shr.body_wp X h K r n s ret q c w t d m x y regs p inv

end AsIf.GPU.PTX64.Machine64
