import AsIf.Machine.Lines.ContiguousUniform

/-!
Interface to the machine proof of `_uniform_filter_groups`. Its callee contract requires
the first six 64-bit fields per descriptor on full groups. Assume those descriptors,
the stated widths, live allocations and permissions in the caller's heap.
`Ready.prepare` materializes the copy and `Ready.pre` supplies the helper precondition.
`Ready.post_at` uses its postcondition for the complete groups and the exact recurrence
model for the scalar tail. The image pointers and visit cursors in the rest of the
descriptors remain caller inputs. The wrapper is not a machine-code theorem here.
-/

namespace AsIf.Machine.Lines.Contiguous.Shape

open AsIf.Math64 (W64)
open AsIf.Optimizations.LineBatch (Steps)
open UniformGroups (data width)

/-- The full buffers, including their unfilled suffixes. The input must stay apart from
the helper's output *also* on the tail that the caller reads after the helper returns. -/
structure Ready (d : Shape) (h : Heap) (ib ob count length size : W64) : Prop where
  eligible : d.Eligible size.toNat
  axis : length.toNat = d.length
  count_le : count.toNat ≤ d.capacity size.toNat
  si : h.Array 8 ib.toNat 6 false
  so : h.Array 8 ob.toNat 6 false
  wi : width h ib = d.pitch size.toNat
  wo : width h ob = d.length
  ai : h.Array 8 (data h ib).toNat (d.capacity size.toNat * d.pitch size.toNat) false
  ao : h.Array 8 (data h ob).toNat (d.capacity size.toNat * d.length) true
  ap : Apart (data h ib).toNat (8 * (d.capacity size.toNat * d.pitch size.toNat))
    (data h ob).toNat (8 * (d.capacity size.toNat * d.length))
  ti : Apart ib.toNat 48 (data h ob).toNat (8 * (d.capacity size.toNat * d.length))
  to : Apart ob.toNat 48 (data h ob).toNat (8 * (d.capacity size.toNat * d.length))

private theorem prefix_array {h : Heap} {p n m : Nat} {write : Bool} (a : h.Array 8 p n write)
    (hsize : m ≤ n) : h.Array 8 p m write := by
  have := a.room
  refine ⟨by omega, fun b hb => a.ok b ?_⟩
  rw [span_iff] at hb ⊢; omega

variable {d : Shape} {h K : Heap} {ib ob count length size : W64} {vs : List W64}

private theorem descriptor {p : Nat} {l : List W64} {b : W64}
    (ap : Apart b.toNat 48 p (8 * l.length)) :
    data (h.fill 8 p l) b = data h b ∧ width (h.fill 8 p l) b = width h b := by
  have same (j : Nat) (hj : j < 6) :
      UniformGroups.field (h.fill 8 p l) b j = UniformGroups.field h b j := by
    have e := congrArg (fun v : List W64 => v.getD j 0#64)
      (Heap.words_fill_apart (h := h) (k := 8) (n := 6) ap)
    rw [Heap.words_getD hj, Heap.words_getD hj] at e
    exact e
  refine ⟨same 0 (by decide), ?_⟩
  rw [width, same 2 (by decide), same 4 (by decide), same 5 (by decide)]
  rfl

/-- Materialize the copy in a writable scratch allocation. Only the used part is
filled. Assume its writes cannot change either descriptor. The conclusion supplies
both readiness and the input premise of `Ready.post_at` for this heap. -/
theorem Ready.prepare (r : d.Ready h ib ob count length size)
    (write : h.Array 8 (data h ib).toNat (count.toNat * d.pitch size.toNat) true)
    (ai : Apart ib.toNat 48 (data h ib).toNat (8 * (count.toNat * d.pitch size.toNat)))
    (ao : Apart ob.toNat 48 (data h ib).toNat (8 * (count.toNat * d.pitch size.toNat)))
    (next : Nat) (image : Nat → W64) (m : Buffer W64) :
    let n := count.toNat * d.pitch size.toNat
    let packed := d.pack (size.toNat / 2) next count.toNat image m
    let K := h.fill 8 (data h ib).toNat ((List.range n).map fun a : Nat => packed a)
    d.Ready K ib ob count length size ∧
      ∀ a : Nat, a < n → view K (data K ib).toNat a = packed a := by
  intro n packed
  let l := (List.range n).map fun a : Nat => packed a
  have len : l.length = n := by simp [l]
  have ⟨ip, iw⟩ := descriptor (h := h) (l := l) (b := ib) (p := (data h ib).toNat)
    (by rw [len]; exact ai)
  have ⟨op, ow⟩ := descriptor (h := h) (l := l) (b := ob) (p := (data h ib).toNat)
    (by rw [len]; exact ao)
  refine ⟨⟨r.eligible, r.axis, r.count_le, r.si.fill, r.so.fill, iw.trans r.wi,
    ow.trans r.wo, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_⟩
  · rw [ip]; exact r.ai.fill
  · rw [op]; exact r.ao.fill
  · rw [ip, op]; exact r.ap
  · rw [op]; exact r.ti
  · rw [op]; exact r.to
  · have aok : h.Array 8 (data h ib).toNat l.length true := by rw [len]; exact write
    rw [ip, ← view_at (x := (data h ib).toNat + 8 * a) (by omega),
      ← Heap.words_getD (n := l.length) (by omega), Heap.words_fill_limbs aok]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range ha]
    rfl

private theorem Ready.room (r : d.Ready h ib ob count length size) (w : Nat) :
    16 * (count.toNat / 16 * w) ≤ d.capacity size.toNat * w := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right w (by have := r.count_le; omega)

theorem Ready.pre (r : d.Ready h ib ob count length size) :
    UniformGroups.pre [ib, ob, count, length, size] h := by
  have hi := r.room (d.pitch size.toNat)
  have ho := r.room d.length
  have ap := r.ap
  have ti := r.ti
  have to := r.to
  have small := r.eligible.allocation.1
  have count_le := r.count_le
  refine ⟨by omega, fun _ => ⟨r.axis.symm ▸ d.length_pos, r.si, r.so, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [r.wi, r.eligible.pitch_eq, r.axis]; omega
  · rw [r.wo, r.axis]; exact Nat.le_refl _
  · rw [r.wi]; exact prefix_array r.ai hi
  · rw [r.wo]; exact prefix_array r.ao ho
  · rw [r.wi, r.wo]; unfold Apart at ap ⊢; omega
  · rw [r.wo]; unfold Apart at ti ⊢; omega
  · rw [r.wo]; unfold Apart at to ⊢; omega

/-- The signed return value is the cursor at the start of the scalar loop. This
also covers short visits with zero complete groups. -/
theorem Ready.completed (r : d.Ready h ib ob count length size)
    (p : UniformGroups.post [ib, ob, count, length, size] h vs K) :
    ∃ k : W64, vs = [k] ∧ k.toNat < 2^63 ∧ k.toNat + count.toNat % 16 = count.toNat ∧
      ∀ u, row count.toNat (count.toNat / 16 + u) = k.toNat + u := by
  have := r.count_le
  have := r.eligible.allocation.1
  refine ⟨_, p.1, ?_⟩
  rw [BitVec.toNat_ofNat]
  exact ⟨by omega, by omega, fun u => by rw [row_tail]; omega⟩

/-- The grouped stores leave both pointers, both line widths and all used input
doubles intact. The scalar tail therefore still addresses the same lines. -/
theorem Ready.frame (r : d.Ready h ib ob count length size)
    (p : UniformGroups.post [ib, ob, count, length, size] h vs K) :
    data K ib = data h ib ∧ data K ob = data h ob ∧
    width K ib = d.pitch size.toNat ∧ width K ob = d.length ∧
    ∀ a : Nat, a < count.toNat * d.pitch size.toNat →
      view K (data K ib).toNat a = view h (data h ib).toNat a := by
  have o := p.2 _ steps_doubles
  rw [r.wo] at o
  have ho := r.room d.length
  obtain ⟨l, len, rfl⟩ := o.rest
  have keep (b : W64) (a : Apart b.toNat 48 (data h ob).toNat
      (8 * (d.capacity size.toNat * d.length))) :=
    descriptor (h := h) (b := b) (l := l) (p := (data h ob).toNat)
      (by unfold Apart at a ⊢; omega)
  obtain ⟨ip, iw⟩ := keep ib r.ti
  obtain ⟨op, ow⟩ := keep ob r.to
  refine ⟨ip, op, iw.trans r.wi, ow.trans r.wo, fun a ha => ?_⟩
  have := Nat.mul_le_mul_right (d.pitch size.toNat) r.count_le
  have ap := r.ap
  rw [ip]
  exact o.keep (by unfold Apart at ap ⊢; omega)

/-- Every output word after the helper and modeled tail is the scalar result on a
reflected image line, up to NaN payloads. Only the used input doubles need to agree
with the result of the modeled copy. The initial contents of both buffers are arbitrary. -/
theorem Ready.post_at (r : d.Ready h ib ob count length size)
    (p : UniformGroups.post [ib, ob, count, length, size] h vs K)
    {A : Steps W64} (double : Doubles A) (next : Nat) (image : Nat → W64) (m : Buffer W64)
    (copied : ∀ a : Nat, a < count.toNat * d.pitch size.toNat →
      view h (data h ib).toNat a = d.pack (size.toNat / 2) next count.toNat image m a)
    {t k i : Nat} (ht : t < steps count.toNat) (hk : k < lanes count.toNat t) (hi : i < d.length) :
    Like (d.finish A size.toNat count.toNat (view K (data K ib).toNat) (view K (data K ob).toNat)
      (slot d.length count.toNat t i k))
      (d.result A size.toNat (next + row count.toNat t + k) image i) := by
  have packed := (loaded_pack r.eligible next count.toNat image m).congr copied
  obtain ⟨_, out, _, _, same⟩ := r.frame p
  by_cases hg : t < count.toNat / 16
  · have hk' := hk
    rw [lanes_eq, ite_eq_left hg] at hk'
    have hp := UniformGroups.post_line p (by rw [r.axis]; exact d.length_pos)
      (by rw [r.wo, r.axis]; exact Nat.le_refl _) double hg hk'
      (show i < length.toNat by rw [r.axis]; exact hi)
    rw [r.wo, r.wi, r.axis, packed.group r.eligible A _ hg hk hi] at hp
    rw [finish_group _ _ _ _ hg hk hi, out, slot_group hg]
    exact hp
  · exact .inl ((packed.congr same).finish_tail r.eligible A _ (by omega) ht hk hi)

/-! ## Joint witness for copy and helper entry

A 3-by-17 image filtered on the first axis, including a complete group and a scalar
tail. The descriptors name two writable regions in the heap. The input words themselves
are arbitrary. No execution assumption is needed to reach this precondition.
-/

private def exampleHeap : Heap where
  mem a := if span 0x1000 0x20000 a then
    if a = 0x1002 ∨ a = 0x1020 ∨ a = 0x1028 then 1#8
    else if a = 0x2002 then 2#8
    else if a = 0x1008 ∨ a = 0x2008 then 17#8
    else if a = 0x1010 ∨ a = 0x2010 then 3#8
    else if a = 0x1018 ∨ a = 0x2018 then 68#8
    else 0#8
    else 0#8
  rd := span 0x1000 0x20000
  wr := span 0x1000 0x20000
  live _ := none
  out _ e := by rw [e]; rfl
  sub _ e := e

private theorem example_array {p n : Nat} {write : Bool} (lo : 0x1000 ≤ p)
    (hi : p + 8 * n ≤ 0x21000) : exampleHeap.Array 8 p n write := by
  refine ⟨by omega, fun a ha => ?_⟩
  rw [span_iff] at ha
  have : span 0x1000 0x20000 a = true := span_iff.2 (by omega)
  cases write <;> exact this

example (image : Nat → W64) (m : Buffer W64) :
    let d : Shape := ⟨1, 3, 17, by decide, by decide, by decide⟩
    ∃ h : Heap, UniformGroups.pre [0x1000#64, 0x2000#64, 17#64, 3#64, 3#64] h ∧
      ∀ a : Nat, a < 85 →
        view h (data h 0x1000#64).toNat a = d.pack 1 0 17 image m a := by
  intro d
  have ip : (data exampleHeap 0x1000#64).toNat = 0x10000 := by decide +kernel
  have op : (data exampleHeap 0x2000#64).toNat = 0x20000 := by decide +kernel
  have ready : d.Ready exampleHeap 0x1000#64 0x2000#64 17#64 3#64 3#64 := {
    eligible := ⟨by decide, by decide, by decide, by decide⟩
    axis := rfl
    count_le := by decide
    si := example_array (by decide) (by decide)
    so := example_array (by decide) (by decide)
    wi := by decide +kernel
    wo := by decide +kernel
    ai := by rw [ip]; exact example_array (by decide) (by decide)
    ao := by rw [op]; exact example_array (by decide) (by decide)
    ap := by rw [ip, op]; exact .inl (by decide)
    ti := by rw [op]; exact .inl (by decide)
    to := by rw [op]; exact .inl (by decide) }
  obtain ⟨r, copied⟩ := ready.prepare (by rw [ip]; exact example_array (by decide) (by decide))
    (by rw [ip]; exact .inl (by decide)) (by rw [ip]; exact .inl (by decide)) 0 image m
  exact ⟨_, r.pre, copied⟩

end AsIf.Machine.Lines.Contiguous.Shape
