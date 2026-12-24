import AsIf.Machine.Lines.Uniform

/-!
The contract of `_uniform_filter_groups`, the loop over groups of 16 lines in the patch
`benchmarks/scipy_ndimage/lines.patch` for SciPy: the output buffer holds what `groups` makes, which
is `LineBatch.uniformGroup` for one group after the other.

`Buffers` says what the caller has to give: two structs `NI_LineBuffer`, of which the function reads
the pointer and three of the lengths, and the two buffers. `At` is the state at the start of a
group, and `At.step` goes from one group to the next one. `groups_line` says what a line of the
output is.
-/

namespace AsIf.Machine.Lines

open AsIf.Math64 AsIf.Optimizations Sym

/-! ## A part of an array -/

/-- A write of an array covers a write to a part of it. -/
theorem fill_inside {h : Heap} {p q : Nat} {l l' : List W64} (lo : p ≤ q)
    (hi : q + 8*l.length ≤ p + 8*l'.length) :
    (h.fill 8 q l).fill 8 p l' = h.fill 8 p l' := by
  refine Heap.ext (fun x => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  show cond (h.wr x && span p (8*l'.length) x) _ (cond (h.wr x && span q (8*l.length) x) _ _) =
    cond (h.wr x && span p (8*l'.length) x) _ _
  cases s : span p (8*l'.length) x with
  | true => cases h.wr x <;> rfl
  | false =>
    have t : span q (8*l.length) x = false := by rw [span_not] at s ⊢; omega
    rw [t]
    cases h.wr x <;> rfl

/-- The places of a part of an array. -/
theorem view_shift {h : Heap} {p c : Nat} {i : Int} : view h (p + 8*c) i = view h p (c + i) := by
  unfold view
  exact congrArg (fun a => BitVec.ofNat 64 (h.mem.read a 8)) (by omega)

/-- A double behind the start of an array that did not change. -/
theorem Out.keep {G K : Heap} {q M : Nat} {m : LineBatch.Mem W64} (o : Out G q M m K) {p n : Nat}
    (a : Apart (p + 8*n) 8 q (8*M)) : view K p n = view G p n := by
  rw [← view_at (h := K) (x := p + 8*n) (by omega), ← view_at (h := G) (x := p + 8*n) (by omega)]
  exact congrArg _ (Mem.read_congr fun j lt => o.mem (a.not (span_iff.2 (by omega))))

/-- New numbers in a part of the array. -/
theorem Out.part {h G K : Heap} {p N c M : Nat} {m m' : LineBatch.Mem W64} (o : Out h p N m G)
    (i : Out G (p + 8*c) M m' K) (le : c + M ≤ N) :
    Out h p N (fun e => if (c : Int) ≤ e ∧ e < (c + M : Nat) then m' (e - c) else m e) K := by
  obtain ⟨l, hl, el⟩ := o.rest
  obtain ⟨l', hl', el'⟩ := i.rest
  refine ⟨⟨K.words 8 p N, Heap.words_length, ?_⟩, fun n lt => ?_⟩
  · have e : K.fill 8 p (K.words 8 p N) = K := Heap.fill_words (Nat.le_refl 8)
    have len : (K.words 8 p N).length = N := Heap.words_length
    generalize K.words 8 p N = w at e len
    rw [← e, el', fill_inside (by omega) (by rw [hl', len]; omega), el,
      Heap.fill_fill (hl.trans len.symm)]
  · by_cases g : (c : Int) ≤ n ∧ (n : Int) < (c + M : Nat)
    · rw [ite_eq_left g]
      have t := i.like (n - c) (by omega)
      rw [view_shift, show (c : Int) + (n - c : Nat) = n by omega,
        show ((n - c : Nat) : Int) = (n : Int) - c by omega] at t
      exact t
    · rw [ite_eq_right g, i.keep (p := p) (n := n) (by unfold Apart; omega)]
      exact o.like n lt

/-! ## One group -/

/-- A number of a group is the one of its line. -/
theorem group_at (A : LineBatch.Steps W64) (size length : Nat) (v o : LineBatch.Mem W64) (e : Int) :
    LineBatch.uniformGroup A 16 size length v o e = LineBatch.uniformLine A size length
      (LineBatch.lane 16 v (e % 16).toNat) (LineBatch.lane 16 o (e % 16).toNat) (e / 16) := by
  have k : (e % 16).toNat < 16 := by omega
  rw [← LineBatch.uniform_lane A k size length v o]
  unfold LineBatch.lane
  exact congrArg _ (by omega)

/-- Only the first `length` places of a line are written. -/
theorem line_other (A : LineBatch.Steps W64) {size length : Nat} (v o : LineBatch.Mem W64) {i : Int}
    (l0 : 0 < length) (c : i < 0 ∨ (length : Int) ≤ i) :
    LineBatch.uniformLine A size length v o i = o i := by
  unfold LineBatch.uniformLine
  dsimp only
  refine (LineBatch.loop_miss (fun r : W64 × LineBatch.Mem W64 => r.2 i)
    (fun j lt r => ?_) _).trans ?_
  · exact LineBatch.set_other (by omega) _ _
  · exact LineBatch.set_other (by omega) _ _

/-- The arithmetic does not depend on the other fields of `Steps`. -/
theorem group_steps {A : LineBatch.Steps W64} (D : Doubles A) (W size length : Nat)
    (v o : LineBatch.Mem W64) : LineBatch.uniformGroup A W size length v o =
      LineBatch.uniformGroup steps W size length v o := by
  unfold LineBatch.uniformGroup
  rw [D.add, D.slide, D.mean, D.zero]
  rfl

namespace UniformGroups

/-! ## The loop over the groups -/

/-- One turn of the loop: the pointers go to group `g`, `16*(g*wi)` numbers behind the start of the
input and `16*(g*wo)` numbers behind the start of the output. -/
def turn (A : LineBatch.Steps W64) (size length wi wo : Nat) (v : LineBatch.Mem W64) (g : Nat)
    (o : LineBatch.Mem W64) : LineBatch.Mem W64 := fun e =>
  LineBatch.uniformGroup A 16 size length (fun j => v ((16*(g*wi) : Nat) + j))
    (fun j => o ((16*(g*wo) : Nat) + j)) (e - (16*(g*wo) : Nat))

/-- `_uniform_filter_groups` for `G` groups. A line of the input has `wi` places in the buffer, and
one of the output has `wo`. -/
def groups (A : LineBatch.Steps W64) (size length wi wo G : Nat) (v o : LineBatch.Mem W64) :
    LineBatch.Mem W64 := LineBatch.loop (turn A size length wi wo v) G o

theorem groups_succ (A : LineBatch.Steps W64) (size length wi wo g : Nat)
    (v o : LineBatch.Mem W64) :
    groups A size length wi wo (g+1) v o =
      turn A size length wi wo v g (groups A size length wi wo g v o) := rfl

theorem groups_steps {A : LineBatch.Steps W64} (D : Doubles A) (size length wi wo G : Nat)
    (v o : LineBatch.Mem W64) :
    groups A size length wi wo G v o = groups steps size length wi wo G v o :=
  LineBatch.loop_congr
    (fun _ _ _ => funext fun _ => congrFun (group_steps D 16 size length _ _) _) o

/-- A turn writes only to its group. -/
theorem turn_other (A : LineBatch.Steps W64) {size length wi wo g : Nat} (v o : LineBatch.Mem W64)
    {e : Int} (l0 : 0 < length)
    (c : e < (16*(g*wo) : Nat) ∨ ((16*(g*wo) + 16*length : Nat) : Int) ≤ e) :
    turn A size length wi wo v g o e = o e := by
  unfold turn
  generalize 16*(g*wo) = b at c ⊢
  rw [group_at, line_other _ _ _ l0 (by omega)]
  unfold LineBatch.lane
  show o _ = o _
  exact congrArg o (by omega)

/-- What a turn writes depends only on the numbers of its group in the input. -/
theorem turn_at (A : LineBatch.Steps W64) {size length wi wo g : Nat} (v o : LineBatch.Mem W64)
    (v' o' : LineBatch.Mem W64) {e : Int} (l0 : 0 < length)
    (same : ∀ j : Nat, j < 16*(size + length - 1) → v ((16*(g*wi) : Nat) + (j : Int)) = v' j)
    (lo : ((16*(g*wo) : Nat) : Int) ≤ e) (hi : e < (16*(g*wo) + 16*length : Nat)) :
    turn A size length wi wo v g o e =
      LineBatch.uniformGroup A 16 size length v' o' (e - (16*(g*wo) : Nat)) := by
  unfold turn
  generalize 16*(g*wo) = b at lo hi ⊢
  rw [group_at, group_at A size length v' o']
  refine LineBatch.uniformLine_congr A l0 _ _ (fun i i0 i1 => ?_) (by omega) (by omega)
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le i0
  have hk : ((e - b) % 16).toNat < 16 := by omega
  generalize ((e - b) % 16).toNat = k at hk ⊢
  have s := same (i*16 + k) (by omega)
  unfold LineBatch.lane
  show v (_ + ((i : Int) * (16 : Nat) + k)) = v' ((i : Int) * (16 : Nat) + k)
  rw [show ((i : Int) * (16 : Nat) + k) = ((i*16 + k : Nat) : Int) by omega]
  exact s

/-- **The result `n` of line `k` in group `g`** is what `LineBatch.uniformLine`, the loop of SciPy
for one line, makes of this line of the input buffer. -/
theorem groups_line (A : LineBatch.Steps W64) {size length wi wo : Nat} (v o : LineBatch.Mem W64)
    (l0 : 0 < length) (w : length ≤ wo) {g k n : Nat} (hk : k < 16) (hn : n < length) :
    ∀ G, g < G → groups A size length wi wo G v o (16*(g*wo) + (16*n + k) : Nat) =
      LineBatch.uniformLine A size length (fun i => v ((16*(g*wi) : Nat) + (i*16 + k))) o n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | G+1, h => by
    rw [groups_succ]
    by_cases e : g = G
    · subst e
      rw [turn_at A v _ (fun j => v ((16*(g*wi) : Nat) + j)) o l0 (fun _ _ => rfl) (by omega)
        (by omega), group_at]
      generalize 16*(g*wo) = b
      have ek : (((b + (16*n + k) : Nat) : Int) - b) % 16 = k := by omega
      have en : (((b + (16*n + k) : Nat) : Int) - b) / 16 = n := by omega
      rw [ek, en, Int.toNat_natCast]
      exact LineBatch.uniformLine_congr A l0 _ _ (fun _ _ _ => rfl) (by omega) (by omega)
    · have t : g*wo + wo ≤ G*wo := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      rw [turn_other A v _ l0 (by omega)]
      exact groups_line A v o l0 w hk hn G (by omega)

/-- The places behind the results of a line keep what was there. -/
theorem groups_other (A : LineBatch.Steps W64) {size length wi wo : Nat} (v o : LineBatch.Mem W64)
    (l0 : 0 < length) {e : Int} : ∀ G,
    (∀ g < G, e < (16*(g*wo) : Nat) ∨ ((16*(g*wo) + 16*length : Nat) : Int) ≤ e) →
    groups A size length wi wo G v o e = o e
  | 0, _ => rfl
  | G+1, h => by
    rw [groups_succ, turn_other A v _ l0 (h G (by omega))]
    exact groups_other A v o l0 G fun g lt => h g (by omega)

/-! ## The contract -/

/-- Field `k` of a struct with fields of 8 bytes. -/
def field (h : Heap) (b : W64) (k : Nat) : W64 := BitVec.ofNat 64 (h.mem.read (b.toNat + 8*k) 8)

/-- `buffer_data` of an `NI_LineBuffer` -/
abbrev data (h : Heap) (b : W64) : W64 := field h b 0

/-- `line_length + size1 + size2`: the numbers from one line of a buffer to the next one -/
def width (h : Heap) (b : W64) : Nat :=
  (field h b 2).toNat + (field h b 4).toNat + (field h b 5).toNat

/-- What the caller gives for `G` groups: the first six fields of the structs `ib` and `ob`, a line
of the input with `size + length - 1` numbers or more and one of the output with `length` or more,
and both buffers. The output buffer meets neither the input buffer nor the structs. -/
structure Buffers (h : Heap) (ib ob length size : W64) (G : Nat) : Prop where
  l0 : 0 < length.toNat
  si : h.Array 8 ib.toNat 6 false
  so : h.Array 8 ob.toNat 6 false
  wi : size.toNat + length.toNat - 1 ≤ width h ib
  wo : length.toNat ≤ width h ob
  ai : h.Array 8 (data h ib).toNat (16*(G*width h ib)) false
  ao : h.Array 8 (data h ob).toNat (16*(G*width h ob)) true
  ap : Apart (data h ib).toNat (8*(16*(G*width h ib))) (data h ob).toNat (8*(16*(G*width h ob)))
  ti : Apart ib.toNat 48 (data h ob).toNat (8*(16*(G*width h ob)))
  to : Apart ob.toNat 48 (data h ob).toNat (8*(16*(G*width h ob)))

/-- `lines` is not negative. Fewer than 16 lines are no group, and then nothing is read. -/
def pre : List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h => lines.toNat < 2^63 ∧
      (16 ≤ lines.toNat → Buffers h ib ob length size (lines.toNat/16))
  | _, _ => False

/-- The function returns the number of lines in the groups, and has made these. Nothing outside of
the output buffer has changed. -/
def post : List W64 → Heap → List W64 → Heap → Prop
  | [ib, ob, lines, length, size], h, vs, K => vs = [BitVec.ofNat 64 (16*(lines.toNat/16))] ∧
      ∀ A, Doubles A → Out h (data h ob).toNat (16*(lines.toNat/16*width h ob))
        (groups A size.toNat length.toNat (width h ib) (width h ob) (lines.toNat/16)
          (view h (data h ib).toNat) (view h (data h ob).toNat)) K
  | _, _, _, _ => False

def callee (c : Call) : HCallee := ⟨{ c with heap := true }, pre, post⟩

/-- **What `post` says about one line.** The result `n` of line `k` in group `g` is what
`LineBatch.uniformLine` makes of this line of the input buffer, or both are NaN. -/
theorem post_line {h K : Heap} {ib ob lines length size : W64} {vs : List W64}
    (p : post [ib, ob, lines, length, size] h vs K) (l0 : 0 < length.toNat)
    (w : length.toNat ≤ width h ob) {A : LineBatch.Steps W64} (D : Doubles A) {g k n : Nat}
    (hg : g < lines.toNat/16) (hk : k < 16) (hn : n < length.toNat) :
    Like (view K (data h ob).toNat (16*(g*width h ob) + (16*n + k) : Nat))
      (LineBatch.uniformLine A size.toNat length.toNat
        (fun i => view h (data h ib).toNat ((16*(g*width h ib) : Nat) + (i*16 + k)))
        (view h (data h ob).toNat) n) := by
  have t : g*width h ob + width h ob ≤ lines.toNat/16*width h ob := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hg
  have o := (p.2 A D).like (16*(g*width h ob) + (16*n + k)) (by omega)
  rw [groups_line A _ _ l0 w hk hn _ hg] at o
  exact o

/-! The hypotheses can be met: the structs at `0x1000` and `0x2000` name the buffers at `0x10000`
and `0x20000`, and there are 16 lines with one number each. -/

/-- `buffer_data` and `line_length` of both structs. All other bytes are 0. -/
def exampleHeap : Heap where
  mem a := if a = 0x1002 ∨ a = 0x1010 ∨ a = 0x2010 then 1#8 else if a = 0x2002 then 2#8 else 0#8
  rd _ := true
  wr _ := true
  live _ := none
  out _ e := absurd e (by decide)
  sub _ _ := rfl

example : pre [0x1000#64, 0x2000#64, 16#64, 1#64, 1#64] exampleHeap := by
  have wi : width exampleHeap 0x1000#64 = 1 := by decide +kernel
  have wo : width exampleHeap 0x2000#64 = 1 := by decide +kernel
  have di : (data exampleHeap 0x1000#64).toNat = 0x10000 := by decide +kernel
  have dq : (data exampleHeap 0x2000#64).toNat = 0x20000 := by decide +kernel
  refine ⟨by decide, fun _ => ?_⟩
  exact {
    l0 := by decide
    si := ⟨by decide, fun _ _ => rfl⟩
    so := ⟨by decide, fun _ _ => rfl⟩
    wi := by rw [wi]; decide
    wo := by rw [wo]; decide
    ai := ⟨by rw [di, wi]; decide, fun _ _ => rfl⟩
    ao := ⟨by rw [dq, wo]; decide, fun _ _ => rfl⟩
    ap := .inl (by rw [di, dq, wi]; decide)
    ti := .inl (by rw [dq]; decide)
    to := .inl (by rw [dq]; decide) }

/-! ## From group to group -/

variable {h K : Heap} {ib ob lines length size a b : W64} {G g : Nat}

/-- `g` groups are done, and the next one starts at `a` in the input and at `b` in the output. -/
structure At (h : Heap) (ib ob length size : W64) (G g : Nat) (a b : W64) (K : Heap) : Prop where
  lt : g < G
  ha : a.toNat = (data h ib).toNat + 8*(16*(g*width h ib))
  hb : b.toNat = (data h ob).toNat + 8*(16*(g*width h ob))
  out : Out h (data h ob).toNat (16*(G*width h ob)) (groups steps size.toNat length.toNat
    (width h ib) (width h ob) g (view h (data h ib).toNat) (view h (data h ob).toNat)) K

theorem next_le {g G w : Nat} (lt : g < G) : g*w + w ≤ G*w := by
  rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt

/-- The buffers of this group are what the code for one group needs. -/
theorem At.pre (t : At h ib ob length size G g a b K) (B : Buffers h ib ob length size G) :
    UniformGroup.pre [a, b, length, size] K := by
  have ea := t.ha
  have eb := t.hb
  have ri := B.ai.room
  have ro := B.ao.room
  have li := next_le (w := width h ib) t.lt
  have lo := next_le (w := width h ob) t.lt
  have wi := B.wi
  have wo := B.wo
  have ap := B.ap
  refine ⟨B.l0, ⟨by omega, fun x s => ?_⟩, ⟨by omega, fun x s => ?_⟩, ?_⟩
  · rw [span_iff] at s
    show K.rd x = true
    rw [t.out.rd]
    exact B.ai.rd (span_iff.2 (by omega))
  · rw [span_iff] at s
    show K.wr x = true
    rw [t.out.wr]
    exact B.ao.ok x (span_iff.2 (by omega))
  · unfold Apart at ap ⊢
    omega

/-- The code for one group has done group `g`. -/
theorem At.step {K' : Heap} (t : At h ib ob length size G g a b K)
    (B : Buffers h ib ob length size G) (p : UniformGroup.post [a, b, length, size] K [] K') :
    Out h (data h ob).toNat (16*(G*width h ob)) (groups steps size.toNat length.toNat (width h ib)
      (width h ob) (g+1) (view h (data h ib).toNat) (view h (data h ob).toNat)) K' := by
  have ea := t.ha
  have eb := t.hb
  have li := next_le (w := width h ib) t.lt
  have lo := next_le (w := width h ob) t.lt
  have wi := B.wi
  have wo := B.wo
  have ap := B.ap
  have i := p.2 _ steps_doubles
  rw [eb] at i
  refine (t.out.part i (by omega)).congr fun n lt => ?_
  rw [groups_succ]
  split
  · rename_i c
    refine (turn_at steps _ _ _ _ B.l0 (fun j lj => ?_) c.1 c.2).symm
    rw [ea, view_shift]
    have e := t.out.keep (p := (data h ib).toNat) (n := 16*(g*width h ib) + j)
      (by unfold Apart at ap ⊢; omega)
    rw [Int.natCast_add] at e
    exact e.symm
  · rename_i c
    exact (turn_other steps _ _ B.l0 (by omega)).symm

/-- The end: this was the last group. -/
theorem At.done {K' : Heap} {r : W64} (t : At h ib ob length size (lines.toNat/16) g a b K)
    (B : Buffers h ib ob length size (lines.toNat/16))
    (p : UniformGroup.post [a, b, length, size] K [] K') (e : g + 1 = lines.toNat/16)
    (hr : r.toNat = 16*(g+1)) : post [ib, ob, lines, length, size] h [r] K' := by
  have s := t.step B p
  refine ⟨?_, fun A D => ?_⟩
  · rw [← e, ← hr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [groups_steps D, ← e]
    rw [← e] at s
    exact s

/-- Fewer than 16 lines. -/
theorem none_done (lt : lines.toNat < 16) : post [ib, ob, lines, length, size] h [0#64] h := by
  have e : lines.toNat/16 = 0 := by omega
  refine ⟨by rw [e], fun A _ => ?_⟩
  rw [e, Nat.zero_mul]
  exact Out.start.congr fun i lt => absurd lt (Nat.not_lt_zero i)

/-! ## Addresses -/

theorem add_swap (x y z : W64) : x + y + z = x + z + y := by
  rw [BitVec.add_assoc, BitVec.add_comm y z, ← BitVec.add_assoc]

/-- The distances from group to group fit in a register, since a part of the memory belongs to the
structs and to the other buffer. -/
theorem Buffers.small (B : Buffers h ib ob length size G) (g0 : 0 < G) :
    128*width h ib < 2^64 ∧ 128*width h ob < 2^64 := by
  have ri := B.ai.room
  have ro := B.ao.room
  have li := next_le (w := width h ib) g0
  have lo := next_le (w := width h ob) g0
  have ap := B.ap
  have si := B.ti
  have wo := B.wo
  have l0 := B.l0
  have rs := B.si.room
  unfold Apart at ap si
  omega

/-- The sum of the three lengths, in the order `x`, `y`, `z` of the additions. -/
theorem sum3 {x y z : W64} {w : Nat} (e : x.toNat + y.toNat + z.toNat = w) (lt : w < 2^64) :
    (x + y + z).toNat = w := by
  rw [BitVec.toNat_add, BitVec.toNat_add]; omega

/-- `shl 7` -/
theorem by128 {x : W64} {w : Nat} (e : x.toNat = w) (lt : 128*w < 2^64) :
    (Bi.shl.eval x 7#64).toNat = 128*w := by
  show (x <<< (7#64 % 64#64)).toNat = _
  rw [show (7#64 % 64#64 : W64) = 7#64 from rfl, BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
    show (7#64 : W64).toNat = 7 from rfl, Nat.shiftLeft_eq, e]
  omega

/-- The first group. -/
theorem At.first (g0 : 0 < G) :
    At h ib ob length size G 0 (data h ib) (data h ob) h :=
  ⟨g0, by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
    by rw [Nat.zero_mul, Nat.mul_zero, Nat.add_zero], Out.start⟩

/-- The start of the next group, if there is one. -/
theorem At.next {K' : Heap} {p q : W64} (t : At h ib ob length size G g a b K)
    (B : Buffers h ib ob length size G) (d : UniformGroup.post [a, b, length, size] K [] K')
    (lt : g + 1 < G) (hp : p.toNat = 128*width h ib) (hq : q.toNat = 128*width h ob) :
    At h ib ob length size G (g+1) (a + p) (b + q) K' := by
  have ea := t.ha
  have eb := t.hb
  have ri := B.ai.room
  have ro := B.ao.room
  have li := next_le (w := width h ib) lt
  have lo := next_le (w := width h ob) lt
  have wi := B.wi
  have wo := B.wo
  have l0 := B.l0
  have ap := B.ap
  have si := B.ti
  have rs := B.si.room
  have ei : (g+1)*width h ib = g*width h ib + width h ib := Nat.succ_mul ..
  have eo : (g+1)*width h ob = g*width h ob + width h ob := Nat.succ_mul ..
  unfold Apart at ap si
  refine ⟨lt, ?_, ?_, t.step B d⟩
  · rw [BitVec.toNat_add, ea, hp, ei]; omega
  · rw [BitVec.toNat_add, eb, hq, eo]; omega

/-- A load of field `n` of a struct. -/
theorem load_field {X : HCtx} {Q : Post} {ρ : Defs} {p : Val} {k : Prog} {j : Nat} {b : W64}
    (ar : h.Array 8 b.toNat 6 false) (n : Nat) (e : (p.eval X.base ρ).toNat = b.toNat + 8*n)
    (lt : n < 6) (next : ∀ v, v = field h b n → k.wpH X Q h (ρ.set j v)) :
    (Prog.peek j 8 p k).wpH X Q h ρ :=
  Prog.peek_at _ e (ar.get lt) next

/-- The number of groups is small, since a line of the output is not empty. -/
theorem Buffers.count (B : Buffers h ib ob length size G) : 128*G < 2^64 := by
  have le : G*1 ≤ G*width h ob := Nat.mul_le_mul_left _ (Nat.le_trans B.l0 B.wo)
  have ro := B.ao.room
  have si := B.ti
  unfold Apart at si
  omega

/-- A pointer and a constant distance. -/
theorem offset {x p : W64} {c : Nat} (e : x = p + BitVec.ofNat 64 c) (lt : p.toNat + c < 2^64) :
    x.toNat = p.toNat + c := by
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The same behind `s` rows. -/
theorem far {x p s : W64} {c : Nat} (e : x = p + Bi.shl.eval s 7#64 + BitVec.ofNat 64 c)
    (lt : p.toNat + 128*s.toNat + c < 2^64) : x.toNat = p.toNat + 8*(16*s.toNat) + c := by
  have t := by128 (x := s) rfl (by omega)
  rw [e, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, t]; omega

/-- The first row of a group in the output: `kk * (line_length + size1 + size2)` numbers behind the
start of the buffer. -/
theorem first_at {o k w : W64} {wo p : Nat} (hk : k.toNat = 16*g) (hw : w.toNat = wo)
    (hp : p = o.toNat + 8*(16*(g*wo))) (lt : p < 2^64) :
    (Bi.add.eval o (Bi.shl.eval (Bi.mul.eval k w) 3#64)).toNat = p := by
  have m : (Bi.mul.eval k w).toNat = 16*(g*wo) := by
    show (k * w).toNat = _
    rw [BitVec.toNat_mul, hk, hw, Nat.mul_assoc]
    omega
  rw [indexed (n := o.toNat) rfl (by omega), m, hp]

theorem first_at' {o k w : W64} {wo p : Nat} (hk : k.toNat = 16*g) (hw : w.toNat = wo)
    (hp : p = o.toNat + 8*(16*(g*wo))) (lt : p < 2^64) :
    (Bi.add.eval o (Bi.shl.eval (Bi.mul.eval w k) 3#64)).toNat = p := by
  rw [show Bi.mul.eval w k = Bi.mul.eval k w from BitVec.mul_comm ..]
  exact first_at hk hw hp lt

/-! ## The steps that are left -/

/-- `k` lines are done with this group, and `c` steps are left in the group. -/
def rank (lines size length k c : Nat) : Nat := (lines - k)*(size + length + 3) + c

theorem rank_lt {l s n k c c' : Nat} (lt : c < c') : rank l s n k c < rank l s n k c' :=
  Nat.add_lt_add_left lt _

theorem rank_next {l s n k k' c' : Nat} (e : k' = k + 16) (le : k' ≤ l) :
    rank l s n k' (s + n + 3) < rank l s n k c' := by
  subst e
  unfold rank
  have t := Nat.mul_le_mul_right (s + n + 3) (show l - (k + 16) + 2 ≤ l - k by omega)
  rw [Nat.add_mul] at t
  omega

/-! ## Tests -/

theorem less_16 (x : W64) : x + 18446744073709551600#64 = x - 16#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

/-- `cmp x, 16` and `jge` -/
theorem x86_lt16 {x : W64} (hx : x.toNat < 2^63) :
    (Bi.xor.eval (Bi.xor.eval (Bi.shr.eval (x + 18446744073709551600#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 16#64) (Bi.xor.eval x (x + 18446744073709551600#64))) 63#64)) 1#64
      == 0#64) = decide (x.toNat < 16) := by
  rw [less_16]; exact x86_lt hx (by decide)

/-- `cmp x, 16` and `b.ge` -/
theorem arm_lt16 {x : W64} (hx : x.toNat < 2^63) :
    (Bi.eq.eval (Bi.shr.eval (x + 18446744073709551600#64) 63#64) (Bi.shr.eval
      (Bi.and.eval (Bi.xor.eval x 16#64) (Bi.xor.eval x (x + 18446744073709551600#64))) 63#64)
      == 0#64) = decide (x.toNat < 16) := by
  rw [less_16]; exact arm_lt hx (by decide)

/-- `cmp x, k` and `jg`, for two numbers below `2^63` -/
theorem x86_le {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.xor.eval (Bi.or.eval (Bi.eq.eval x k) (Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64)
      (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64))) 1#64
      == 0#64) = decide (x.toNat ≤ k.toNat) := by
  have e : Bi.xor.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64) = bit64 (BitVec.slt x k) := by
    show (x - k) >>> 63 ^^^ ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63 = _
    rw [sub_over, top64, ← slt_x86 x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  by_cases c : x = k
  · subst c
    rw [decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.le_refl _),
      show Bi.eq.eval x x = 1#64 from by show bit64 (x == x) = _; rw [beq_self_eq_true]; rfl]
    rfl
  · have d : x.toNat ≠ k.toNat := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [show Bi.eq.eval x k = 0#64 from by
      show bit64 (x == k) = _; rw [beq_eq_false_iff_ne.2 c]; rfl]
    by_cases l : x.toNat < k.toNat
    · rw [decide_eq_true l, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_false (by omega)]; rfl

/-- `cmp x, k` and `b.gt`, for two numbers below `2^63` -/
theorem arm_le {x k : W64} (hx : x.toNat < 2^63) (hk : k.toNat < 2^63) :
    (Bi.and.eval (Bi.eq.eval (Bi.eq.eval x k) 0#64) (Bi.eq.eval
      (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval (Bi.xor.eval x k)
        (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) == 0#64) = decide (x.toNat ≤ k.toNat) := by
  have e : (Bi.eq.eval (Bi.shr.eval (Bi.sub.eval x k) 63#64) (Bi.shr.eval (Bi.and.eval
      (Bi.xor.eval x k) (Bi.xor.eval x (Bi.sub.eval x k))) 63#64)) = bit64 (!BitVec.slt x k) := by
    show bit64 ((x - k) >>> 63 == ((x ^^^ k) &&& (x ^^^ (x - k))) >>> 63) = _
    rw [sub_over, top64, ← slt_arm x k _ rfl]
    cases BitVec.slt (x - k) 0#64 <;> cases subOver x k (x - k) <;> rfl
  rw [e, slt_nat hx hk]
  by_cases c : x = k
  · subst c
    rw [decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.le_refl _),
      show Bi.eq.eval x x = 1#64 from by show bit64 (x == x) = _; rw [beq_self_eq_true]; rfl]
    rfl
  · have d : x.toNat ≠ k.toNat := fun h => c (BitVec.eq_of_toNat_eq h)
    rw [show Bi.eq.eval x k = 0#64 from by
      show bit64 (x == k) = _; rw [beq_eq_false_iff_ne.2 c]; rfl]
    by_cases l : x.toNat < k.toNat
    · rw [decide_eq_true l, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_false l, decide_eq_false (by omega)]; rfl

end UniformGroups

end AsIf.Machine.Lines
