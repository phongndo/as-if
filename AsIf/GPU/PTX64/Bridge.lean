import AsIf.GPU.PTX64.Link
import AsIf.Machine.Sound.Function

/-!
A thread of a GPU follows the program that `Link.lean` makes from a function. So the theorems
`implements` and `transforms_cut` of `AsIf.Machine`, for this program, give the contract of the
function, `Fulfils` or `HFulfils`.

`outer` is the environment of that program. Its imported functions are the functions that `f` calls,
and by their contracts they return what `HFulfils` or `External` says. `follows` is the induction:
`Mirror` relates a state of the program and a state of the thread at the same statement.

A function can only start if the tables are in memory, and not in its heap. So the contracts of the
program say in addition that the heap has no table (`Clear`). `wpH_clear` proves that no function
has to care for this.
-/

namespace AsIf.GPU.PTX64

open AsIf.Math64 AsIf.Machine Sym

/-! ## Reaching several things at once -/

/-- Nothing happens after `t`. -/
def Stuck (D : Decoder) (E : Env) (t : State) : Prop :=
  fetch D E t = none ∧ ∀ u, ¬ E.ext t.pc t u

/-- A program that arrives at `P x` for every `x` arrives at one state with all of them, if it
cannot go on from there. -/
theorem reach_all {D : Decoder} {E : Env} {ι : Type} {I : ι → Prop} {P : ι → State → Prop}
    (stuck : ∀ x t, I x → P x t → Stuck D E t)
    (off : ∀ t i, fetch D E t = some i → ¬ E.size ≤ (t.pc - E.base).toNat) {x : ι} (hx : I x)
    {s : State} (h : Machine.Reach D E (P x) s) :
    (∀ y, I y → Machine.Reach D E (P y) s) → Machine.Reach D E (fun t => ∀ y, I y → P y t) s := by
  induction h with
  | @done s p =>
    intro g
    have ⟨no, out⟩ := stuck x s hx p
    refine .done fun y hy => ?_
    cases g y hy with
    | done q => exact q
    | step _ f _ _ => rw [no] at f; cases f
    | call _ e _ => obtain ⟨u, e⟩ := e; exact absurd e (out u)
  | @step s t i m f e _ ih =>
    intro g
    refine .step m f e (ih fun y hy => ?_)
    cases g y hy with
    | done q => rw [(stuck y s hy q).1] at f; cases f
    | step _ f' e' r =>
      rw [f] at f'; cases f'
      rw [e] at e'; cases e'
      exact r
    | call o _ _ => exact absurd o (off s i f)
  | @call s o e _ ih =>
    intro g
    refine .call o e fun t ht => ih t ht fun y hy => ?_
    cases g y hy with
    | done q => exact absurd ht ((stuck y s hy q).2 t)
    | step _ f _ _ => exact absurd o (off s _ f)
    | call _ _ r => exact r t ht

theorem Reach.trans {W : World} {P Q : Thread → Prop} {t : Thread} (h : Reach W P t)
    (g : ∀ u, P u → Reach W Q u) : Reach W Q t := by
  induction h with
  | done p => exact g _ p
  | step e _ ih => exact .step e ih

/-! ## The micro-operations do the same in both states -/

/-- The states differ only in the two registers of `Link.lean`, the program counter and `ctl`. -/
structure Near (s t : State) : Prop where
  reg : ∀ r, free r = true → s.reg r = t.reg r
  mem : s.mem = t.mem
  rd : s.rd = t.rd
  wr : s.wr = t.wr
  tick : s.tick = t.tick

/-- The environments give the same values. -/
structure Alike (E F : Env) : Prop where
  base : E.base = F.base
  nan1 : E.nan1 = F.nan1
  nan2 : E.nan2 = F.nan2
  nan3 : E.nan3 = F.nan3
  junk : E.junk = F.junk

variable {E F : Env} {s s' t : State}

theorem Near.eval (n : Near s t) (a : Alike E F) : ∀ {e : Exp}, e.clean = true →
    e.eval E s = e.eval F t
  | .reg r, c => n.reg r c
  | .const _, _ => rfl
  | .image off, _ => by simp only [Exp.eval, a.base]
  | .un o x, c => by
    simp only [Exp.eval, Un.run, eval n a (e := x) c, a.nan1, n.tick]
  | .bi o x y, c => by
    simp only [Exp.clean, Bool.and_eq_true] at c
    simp only [Exp.eval, Bi.run, eval n a c.1, eval n a c.2, a.nan2, n.tick]
  | .tr o x y z, c => by
    simp only [Exp.clean, Bool.and_eq_true] at c
    simp only [Exp.eval, Tr.run, eval n a c.1.1, eval n a c.1.2, eval n a c.2, a.nan3, n.tick]

theorem Near.put (n : Near s t) (d : Nat) (v : W64) : Near (s.put d v) (t.put d v) :=
  { n with reg := fun r c => by simp only [State.put, n.reg r c] }

/-- What a micro-operation does not change. -/
structure Quiet (s s' : State) : Prop where
  back : s'.reg back = s.reg back
  goBack : s'.reg goBack = s.reg goBack
  pc : s'.pc = s.pc
  live : s'.live = s.live
  ctl : s'.ctl = s.ctl
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  mem : ∀ a, s.wr a = false → s'.mem a = s.mem a

theorem Quiet.refl (s : State) : Quiet s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem Quiet.trans {s'' : State} (a : Quiet s s') (b : Quiet s' s'') : Quiet s s'' where
  back := b.back.trans a.back
  goBack := b.goBack.trans a.goBack
  pc := b.pc.trans a.pc
  live := b.live.trans a.live
  ctl := b.ctl.trans a.ctl
  rd := b.rd.trans a.rd
  wr := b.wr.trans a.wr
  mem := fun x h => (b.mem x (by rw [a.wr]; exact h)).trans (a.mem x h)

theorem free_ne {d : Nat} (h : free d = true) :
    Nat.beq back d = false ∧ Nat.beq goBack d = false := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', beq_ne] at h ⊢
  exact ⟨Ne.symm h.1, Ne.symm h.2⟩

theorem Quiet.put (s : State) {d : Nat} (h : free d = true) (v : W64) : Quiet s (s.put d v) where
  back := by simp only [State.put, (free_ne h).1, Bool.cond_false]
  goBack := by simp only [State.put, (free_ne h).2, Bool.cond_false]
  pc := rfl
  live := rfl
  ctl := rfl
  rd := rfl
  wr := rfl
  mem := fun _ _ => rfl

theorem exec_near (n : Near s t) (a : Alike E F) {m : Micro} (c : m.clean = true)
    (h : m.exec E s = some s') : ∃ t', m.exec F t = some t' ∧ Near s' t' ∧ Quiet s s' := by
  cases m with
  | set d e =>
    simp only [Micro.clean, Bool.and_eq_true] at c
    cases h
    exact ⟨_, rfl, by rw [n.eval a c.2]; exact n.put .., .put s c.1 _⟩
  | low d e =>
    simp only [Micro.clean, Bool.and_eq_true] at c
    cases h
    exact ⟨_, rfl, by rw [n.eval a c.2, n.reg d c.1]; exact n.put .., .put s c.1 _⟩
  | load d k e =>
    simp only [Micro.clean, Bool.and_eq_true] at c
    simp only [Micro.exec, n.eval a c.2, n.rd, n.mem] at h ⊢
    cases al : allowed t.rd (e.eval F t).toNat k with
    | false => rw [al] at h; cases h
    | true =>
      rw [al] at h
      cases h
      exact ⟨_, rfl, n.put .., .put s c.1 _⟩
  | store k e v =>
    simp only [Micro.clean, Bool.and_eq_true] at c
    have ev := n.eval a c.2
    have ew := n.wr
    simp only [Micro.exec, n.eval a c.1, ev, n.wr] at h ⊢
    cases al : allowed t.wr (e.eval F t).toNat k with
    | false => rw [al] at h; cases h
    | true =>
      rw [al] at h
      cases h
      refine ⟨_, rfl, { n with mem := by dsimp only; rw [n.mem], wr := rfl }, rfl, rfl, rfl, rfl,
        rfl, rfl, ew.symm, fun x w => Mem.write_out _ _ ?_⟩
      have := (allowed_iff.1 al).2
      by_cases i : (e.eval F t).toNat ≤ x ∧ x < (e.eval F t).toNat + k
      · have g := this (x - (e.eval F t).toNat) (by omega)
        rw [Nat.add_sub_cancel' i.1, ← ew, w] at g
        cases g
      · omega
  | junk d =>
    cases h
    exact ⟨_, rfl, by rw [a.junk, n.tick]; exact n.put .., .put s c _⟩
  | blur k d =>
    cases h
    exact ⟨_, rfl, by rw [a.junk, n.tick, n.reg d c]; exact n.put .., .put s c _⟩
  | guard e =>
    simp only [Micro.exec, n.eval a (e := e) c] at h ⊢
    cases z : e.eval F t == 0#64 with
    | true => rw [z] at h; cases h
    | false => rw [z] at h; cases h; exact ⟨_, rfl, n, .refl _⟩

theorem execAll_near (a : Alike E F) : ∀ {ms : List Micro} {s t : State}, Near s t →
    ms.all Micro.clean = true → execAll E ms s = some s' →
    ∃ t', execAll F ms t = some t' ∧ Near s' t' ∧ Quiet s s'
  | [], s, t, n, _, h => by cases h; exact ⟨t, rfl, n, .refl _⟩
  | m :: ms, s, t, n, c, h => by
    simp only [List.all_cons, Bool.and_eq_true] at c
    simp only [execAll] at h ⊢
    cases e : m.exec E s with
    | none => rw [e] at h; cases h
    | some s1 =>
      rw [e] at h
      obtain ⟨t1, e1, n1, q1⟩ := exec_near n a c.1 e
      obtain ⟨t2, e2, n2, q2⟩ := execAll_near a n1 c.2 h
      exact ⟨t2, by rw [e1]; exact e2, n2, q1.trans q2⟩

theorem execAll_quiet {ms : List Micro} (c : ms.all Micro.clean = true)
    (h : execAll E ms s = some s') : Quiet s s' :=
  have ⟨_, _, _, q⟩ := execAll_near (E := E) (F := E) ⟨rfl, rfl, rfl, rfl, rfl⟩
    (t := s) ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩ c h
  q

/-! ## Registers of a call -/

theorem args_map {u : State} : ∀ {l : List (Nat × Tag)} {as : List W64},
    (∀ p ∈ l, u.reg p.1 = s.reg (outSlot 0 (4 * p.1))) →
    (Args s (l.map fun p => (outSlot 0 (4 * p.1), p.2)) as ↔ Args u l as)
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | _ :: _, [], _ => .rfl
  | (r, k) :: l, a :: as, h => by
    have h1 := h (r, k) List.mem_cons_self
    simp only [List.map_cons, Args, args_map (l := l) fun p m => h p (List.mem_cons_of_mem _ m)]
    rw [h1]

theorem results_map {u : State} {f : Nat → W64} : ∀ {l : List (Nat × Tag × Nat)} {j : Nat},
    (∀ p ∈ l, t.reg (p.1 + 32) = u.reg p.1) → Results u f j l →
    Results t f j (l.map fun p => (p.1 + 32, p.2))
  | [], _, _, _ => trivial
  | (r, k, b) :: l, j, h, ⟨a, lt, more⟩ =>
    ⟨by rw [h (r, k, b) List.mem_cons_self]; exact a, lt,
      results_map (l := l) (fun p m => h p (List.mem_cons_of_mem _ m)) more⟩

theorem args_same {u : State} : ∀ {l : List (Nat × Tag)} {as : List W64},
    (∀ p ∈ l, u.reg p.1 = s.reg p.1) → (Args u l as ↔ Args s l as)
  | [], [], _ => .rfl
  | [], _ :: _, _ => .rfl
  | _ :: _, [], _ => .rfl
  | (r, k) :: l, a :: as, h => by
    have h1 := h (r, k) List.mem_cons_self
    simp only [Args, args_same (l := l) fun p m => h p (List.mem_cons_of_mem _ m)]
    rw [h1]

theorem results_same {u : State} {f : Nat → W64} : ∀ {l : List (Nat × Tag × Nat)} {j : Nat},
    (∀ p ∈ l, u.reg p.1 = s.reg p.1) → Results s f j l → Results u f j l
  | [], _, _, _ => trivial
  | (r, k, b) :: l, j, h, ⟨a, lt, more⟩ =>
    ⟨by rw [h (r, k, b) List.mem_cons_self]; exact a, lt,
      results_same (l := l) (fun p m => h p (List.mem_cons_of_mem _ m)) more⟩

theorem position_some {n : Nat} : ∀ {l : List HCallee} {j k : Nat}, position n j l = some k →
    ∃ i d, k = j + i ∧ l[i]? = some d ∧ d.name = n
  | [], _, _, h => by cases h
  | c :: l, j, k, h => by
    unfold position at h
    cases b : Nat.beq n c.name with
    | true =>
      rw [b] at h
      cases h
      exact ⟨0, c, rfl, rfl, (Nat.eq_of_beq_eq_true b).symm⟩
    | false =>
      rw [b] at h
      obtain ⟨i, d, e, hi, hn⟩ := position_some h
      exact ⟨i+1, d, by omega, hi, hn⟩

/-! ## The tables and the heap -/

/-- The heap has no byte of a table. -/
def Clear (W : World) (h : Heap) : Prop :=
  ∀ t ∈ W.tables, ∀ i, i < t.size → h.rd ((W.addr t.name).toNat + i) = false

theorem Clear.empty {W : World} : Clear W .empty := fun _ _ _ _ => rfl

section
variable {W : World} {R : Rest} {h h' : Heap}

/-- The tables are in the rest of the memory. -/
theorem Clear.rest (c : Clear W h) (l : W.Loaded s) (i : h.In R s) : W.Loaded (R.of s) := by
  intro x hx
  obtain ⟨al, room, bytes⟩ := l x hx
  refine ⟨al, room, fun j lt => ?_⟩
  obtain ⟨r, w, b⟩ := bytes j lt
  rw [i.rd, c x hx j lt, Bool.or_false] at r
  rw [i.wr, Bool.or_eq_false_iff] at w
  exact ⟨r, w.1, b⟩

theorem World.Loaded.clear (l : W.Loaded (R.of s))
    (apart : ∀ a, h.rd a = true → R.rd a = false) : Clear W h := by
  intro x hx j lt
  have r : R.rd ((W.addr x.name).toNat + j) = true := ((l x hx).2.2 j lt).1
  cases g : h.rd ((W.addr x.name).toNat + j) with
  | false => rfl
  | true => rw [apart _ g] at r; cases r

/-- The tables stay if only the heap changes. -/
theorem World.Loaded.past (l : W.Loaded (R.of s)) (i : h.In R t)
    (mem : ∀ a, R.rd a = true → t.mem a = s.mem a) : W.Loaded t := by
  intro x hx
  obtain ⟨al, room, bytes⟩ := l x hx
  refine ⟨al, room, fun j lt => ?_⟩
  obtain ⟨r, w, b⟩ := bytes j lt
  exact ⟨i.rd_rest r, i.wr_not r w, by rw [mem _ r]; exact b⟩

end

/-! ## The program of a function -/

/-- The function `d` of the module or of the system keeps its contract. -/
def Served (W : World) (d : HCallee) : Prop :=
  (∃ g, W.find d.name = some g ∧ g.params = d.params ∧ g.res = d.out ∧ HFulfils W g d.spec) ∨
    External W d.name d.spec

/-- The functions that `f` calls have their contracts. -/
def HLinked (W : World) (calls : List HCallee) : Prop := ∀ d ∈ calls, Served W d
def Linked (W : World) (calls : List Callee) : Prop := HLinked W (calls.map Callee.heap)

def abi (f : Func) (calls : List HCallee) : Abi :=
  ⟨fun _ i => f.insn calls i, localEnd, f.size % f.align, some back, fun _ => true, f.align, 1, 1,
    none⟩

/-- The environment of the program for `f`. -/
def outer (W : World) (f : Func) (calls : List HCallee) (keep : List Nat) : Env :=
  { W.env f with
    size := 2^32
    ext := fun pc s t => ∃ k d, calls[k]? = some d ∧
      pc = (W.env f).base + BitVec.ofNat 64 (outside k) ∧
      (∃ args R h, Asks d.spec s args R h ∧ Clear W h) ∧
      (t.pc = (W.env f).base + BitVec.ofNat 64 theEnd ∨
        ∀ args R h, Asks d.spec s args R h → Clear W h → ∃ vs h',
          Returned (abi f calls) (d.call k keep) (R.of s) (R.of t) ∧ h'.In R t ∧
          vs.length = d.spec.res.length ∧ Results t (vs.getD · 0#64) 0 (got d.spec.res) ∧
          d.spec.post args h vs h' ∧ Clear W h') }

/-- The end of the thread. -/
def Over (W : World) (f : Func) (t : State) : Prop :=
  t.pc = (W.env f).base + BitVec.ofNat 64 theEnd

theorem place_sub {B : W64} {a : Nat} (ha : a < 2^64) :
    (B + BitVec.ofNat 64 a - B).toNat = a := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem place_inj {B : W64} {a b : Nat} (ha : a < 2^64) (hb : b < 2^64)
    (h : B + BitVec.ofNat 64 a = B + BitVec.ofNat 64 b) : a = b := by
  rw [← place_sub (B := B) ha, h, place_sub hb]

/-- A function that `f` calls, as `transforms` wants it. -/
theorem hlinked {W : World} {f : Func} {calls : List HCallee} {keep : List Nat} {P : List Chunk}
    (many : calls.length < 2^32) {k : Nat} {d : HCallee} (hd : calls[k]? = some d) :
    Transforms (abi f calls) P (outer W f calls keep) (Over W f)
      ((W.env f).base + BitVec.ofNat 64 (outside k)) (d.call k keep)
      (fun args h => d.spec.pre args h ∧ Clear W h)
      (fun args h vs h' => d.spec.post args h vs h' ∧ Clear W h') := by
  intro s args R h pc ready ha hin hp
  have lt := Nat.lt_trans (List.getElem?_eq_some_iff.1 hd).1 many
  have small : outside k < 2^64 := by simp only [outside]; omega
  have asks : Asks d.spec s args R h := ⟨ha, hin, ready.sub, hp.1⟩
  refine .call ?_ ⟨{ s with pc := (W.env f).base + BitVec.ofNat 64 theEnd }, k, d, hd, pc,
    ⟨args, R, h, asks, hp.2⟩, .inl rfl⟩ fun t ht => .done ?_
  · rw [pc]
    show 2^32 ≤ ((W.env f).base + BitVec.ofNat 64 (outside k) - (W.env f).base).toNat
    rw [place_sub small]
    simp only [outside]
    omega
  · obtain ⟨k', d', hd', pc', _, o⟩ := ht
    have lt' := Nat.lt_trans (List.getElem?_eq_some_iff.1 hd').1 many
    have : outside k = outside k' :=
      place_inj small (by simp only [outside]; omega) (pc.symm.trans pc')
    obtain rfl : k = k' := by simp only [outside] at this; omega
    rw [hd] at hd'
    cases hd'
    refine o.imp id fun g => ?_
    obtain ⟨vs, h', r, i, len, res, po, cl⟩ := g args R h asks hp.2
    exact ⟨vs, h', r, i, len.trans (List.length_map ..).symm, res, po, cl⟩

/-- The contract of a function without a heap, from the one with the empty heap. -/
theorem implements_empty {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {W : World}
    {c c' : Call} {off : Nat} {pre : List W64 → Prop} {f : Nat → List W64 → W64}
    (e : c' = { c with heap := true })
    (h : Transforms A P E Ab (E.base + BitVec.ofNat 64 off) c'
      (fun args h => pre args ∧ Clear W h)
      (fun args h vs h' => (vs = outcomes c f args ∧ h' = h) ∧ Clear W h')) :
    Implements A P E Ab off c pre f := by
  subst e
  intro s args pc ready ha hp
  refine (h s args ⟨s.rd, s.wr, s.live⟩ .empty pc ready ha (.empty s) ⟨hp, .empty⟩).mono
    fun t => Or.imp id ?_
  rintro ⟨vs, h', r, i, _, res, ⟨rfl, rfl⟩, _⟩
  have ⟨rd, wr, live⟩ := i.of_empty
  exact ⟨⟨r.back, r.pc, r.sp, r.keep, r.mem, rd, wr, live, r.ctl⟩,
    res.congr fun i _ lt => outcomes_getD (by omega)⟩

theorem callees_mem {keep : List Nat} {x : Sym.Callee} : ∀ {l : List Callee} {k : Nat},
    x ∈ callees keep k l → (∃ (i : Nat) (d : Callee), l[i]? = some d ∧
      x = ⟨d.call (k+i) keep, d.spec.pre, d.spec.f⟩) ∨ x.call = endCall
  | [], _, h => .inr (by rw [List.mem_singleton.1 h])
  | d :: l, k, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact .inl ⟨0, d, rfl, rfl⟩
    · rcases callees_mem h with ⟨i, d', e, rfl⟩ | e
      · exact .inl ⟨i+1, d', e, by rw [Nat.add_right_comm k 1 i]; rfl⟩
      · exact .inr e

theorem hcallees_mem {keep : List Nat} {x : Machine.HCallee} : ∀ {l : List HCallee} {k : Nat},
    x ∈ hcallees keep k l → ∃ (i : Nat) (d : HCallee), l[i]? = some d ∧
      x = ⟨d.call (k+i) keep, d.spec.pre, d.spec.post⟩
  | d :: l, k, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨0, d, rfl, rfl⟩
    · obtain ⟨i, d', e, rfl⟩ := hcallees_mem h
      exact ⟨i+1, d', e, by rw [Nat.add_right_comm k 1 i]; rfl⟩

/-- The functions without a heap, as `implements` wants them. -/
theorem linked_plain {W : World} {f : Func} {calls : List Callee} {all : List HCallee}
    {keep : List Nat} {P : List Chunk} (many : all.length < 2^32)
    (sub : ∀ (k : Nat) (d : Callee), calls[k]? = some d → all[k]? = some d.heap) :
    ∀ x ∈ callees keep 0 calls,
      Implements (abi f all) P (outer W f all keep) (Over W f) x.call.id x.call x.pre x.f := by
  intro x hx
  rcases callees_mem hx with ⟨k, d, hd, rfl⟩ | e
  · rw [Nat.zero_add]
    refine implements_empty (W := W) (c' := d.heap.call k keep) rfl ?_
    have l := hlinked (W := W) (f := f) (keep := keep) (P := P) many (sub k d hd)
    have e : ∀ args, outcomes (d.call k keep) d.spec.f args =
        (List.range d.spec.res.length).map (d.spec.f · args) := fun args => by
      unfold outcomes Callee.call got; rw [List.length_map]
    simp only [e]
    exact l
  · intro s args pc _ _ _
    exact .done (.inl (by rw [e] at pc; exact pc))

/-! ### No table is in the heap -/

/-- The contract with the condition that the heap has no table. -/
def clear (W : World) (d : Machine.HCallee) : Machine.HCallee where
  call := d.call
  pre := fun args h => d.pre args h ∧ Clear W h
  post := fun args h vs h' => d.post args h vs h' ∧ Clear W h'

theorem linked_heap {W : World} {f : Func} {hs all : List HCallee} {keep : List Nat}
    {P : List Chunk} {n : Nat} (many : all.length < 2^32)
    (sub : ∀ (i : Nat) (d : HCallee), hs[i]? = some d → all[n+i]? = some d) :
    ∀ x ∈ (hcallees keep n hs).map (clear W), Transforms (abi f all) P (outer W f all keep)
      (Over W f) ((W.env f).base + BitVec.ofNat 64 x.call.id) x.call x.pre x.post := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, d, hd, rfl⟩ := hcallees_mem hy
  exact hlinked many (sub i d hd)

theorem look_clear {W : World} {g : Nat} : ∀ {hs : HCallees},
    HCallees.look (hs.map (clear W)) g = (hs.look g).map (clear W)
  | [] => rfl
  | d :: l => by
    show cond (Nat.beq d.call.id g) _ (HCallees.look (l.map (clear W)) g) =
      (cond (Nat.beq d.call.id g) (some d) (HCallees.look l g)).map (clear W)
    rw [look_clear (hs := l)]
    cases Nat.beq d.call.id g <;> rfl

theorem calls_clear {W : World} {l : Callees} {hs : HCallees} :
    HeapCalls.calls l (hs.map (clear W)) = HeapCalls.calls l hs := by
  funext g
  unfold HeapCalls.calls
  rw [look_clear]
  cases hs.look g <;> rfl

theorem kinds_clear {W : World} {l : Callees} {hs : HCallees} :
    HeapCalls.kinds l (hs.map (clear W)) = HeapCalls.kinds l hs := by
  unfold HeapCalls.kinds
  rw [List.all_map]
  rfl

theorem specs_pre {W : World} {l : Callees} {hs : HCallees} {g : Nat} {args : List W64} {h : Heap}
    (p : (HeapCalls.specs l hs).hpre g args h) (c : Clear W h) :
    (HeapCalls.specs l (hs.map (clear W))).hpre g args h := by
  unfold HeapCalls.specs at p ⊢
  dsimp only at p ⊢
  rw [look_clear]
  cases e : hs.look g with
  | none => rw [e] at p; exact p.elim
  | some d => rw [e] at p; exact ⟨p, c⟩

theorem specs_post {W : World} {l : Callees} {hs : HCallees} {g : Nat} {args vs : List W64}
    {h h' : Heap} (p : (HeapCalls.specs l (hs.map (clear W))).hpost g args h vs h') :
    (HeapCalls.specs l hs).hpost g args h vs h' ∧ Clear W h' := by
  unfold HeapCalls.specs at p ⊢
  dsimp only at p ⊢
  rw [look_clear] at p
  cases e : hs.look g with
  | none => rw [e] at p; exact p.elim
  | some d => rw [e] at p; exact p

/-- The heap never gets a table. So a proof with the contracts `hs` is one with `clear W`. -/
theorem wpH_clear {W : World} {X Y : HCtx} {Q : Post} {l : Callees} {hs : HCallees}
    (ctx : X.toCtx = Y.toCtx) (ex : X.specs = HeapCalls.specs l hs)
    (ey : Y.specs = HeapCalls.specs l (hs.map (clear W))) : ∀ {p : Prog} {K : Heap} {ρ : Defs},
      Clear W K → p.wpH X Q K ρ → p.wpH Y (fun h e ρ => Q h e ρ ∧ Clear W h) K ρ
  | .bind _ _ k, _, _, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    exact wpH_clear ctx ex ey (p := k) c w
  | .need _ k, _, _, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    exact ⟨w.1, wpH_clear ctx ex ey (p := k) c w.2⟩
  | .test v y n, K, ρ, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    cases z : v.eval Y.base ρ == 0#64 with
    | true => rw [z] at w; exact wpH_clear ctx ex ey (p := n) c w
    | false => rw [z] at w; exact wpH_clear ctx ex ey (p := y) c w
  | .any _ _ k, _, _, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    exact fun b f => wpH_clear ctx ex ey (p := k) c (w b f)
  | .stop _, _, _, c, w => ⟨w, c⟩
  | .quit, _, _, _, _ => trivial
  | .fail _, _, _, _, w => w.elim
  | .peek _ _ _ k, _, _, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    exact ⟨w.1, wpH_clear ctx ex ey (p := k) c w.2⟩
  | .put _ _ _ k, _, _, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx] at w
    exact ⟨w.1, wpH_clear ctx ex ey (p := k) c w.2⟩
  | .heap g _ _ _ k, K, ρ, c, w => by
    unfold Prog.wpH at w ⊢
    rw [ctx, show X.hpre = _ from congrArg Specs.hpre ex,
      show X.hpost = _ from congrArg Specs.hpost ex] at w
    rw [show Y.hpre = _ from congrArg Specs.hpre ey, show Y.hpost = _ from congrArg Specs.hpost ey]
    refine ⟨specs_pre w.1 c, fun vs h' len po => ?_⟩
    have ⟨po, c'⟩ := specs_post po
    exact wpH_clear ctx ex ey (p := k) c' (w.2 vs h' len po)

theorem meets_clear {W : World} {C : Cfg} {H : Heads} {B : W64} {c : Call}
    {post : List W64 → Heap → Prop} {I : Nat → List W64 → Heap → Prop} {K : Heap} {e : Exit}
    {ρ : Defs} (h : MeetsH C H B c post I K e ρ) (cl : Clear W K) :
    MeetsH C H B c (fun vs h => post vs h ∧ Clear W h) (fun off vs h => I off vs h ∧ Clear W h)
      K e ρ := by
  unfold MeetsH at h ⊢
  split
  · rename_i off e
    rw [e] at h
    dsimp only at h
    split at h
    · exact ⟨h, cl⟩
    · exact h.elim
  · rename_i no
    split at h
    · rename_i off e; exact absurd e (no off)
    · obtain ⟨vs, len, good, po⟩ := h
      exact ⟨vs, len, good, po, cl⟩

/-- `HeapCalls.cut` with the additional condition in all contracts, but not in the hypotheses
`start` and `step`. -/
theorem cut_clear {W : World} {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {C : Cfg}
    {H : Heads} {c : Call} {fuel : Nat} {p : Prog} {q : Nat → Prog} {P : List Chunk}
    {Ab : State → Prop} {l : Callees} {hs : HCallees}
    {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → β)
    (hp : C.prog c.args fuel = p) (hc : (C.shape c && p.all (Exit.goes C H c)) = true)
    (hq : ∀ d ∈ H, run C fuel d.1 (d.2.state C) = q d.1 ∧ (q d.1).all (Exit.goes C H c) = true)
    (code : C.code ∈ P) (rom : C.rom ∈ P) (hi : C.imports = [])
    (hf : C.calls = HeapCalls.calls l hs) (kind : HeapCalls.kinds l hs = true)
    (fl : ∀ d ∈ l, Implements C.abi P E Ab d.call.id d.call d.pre d.f)
    (fh : ∀ d ∈ hs.map (clear W),
      Transforms C.abi P E Ab (E.base + BitVec.ofNat 64 d.call.id) d.call d.pre d.post)
    (start : ∀ X K args regs ret, X.base = E.base → X.rom = C.rom →
      X.specs = HeapCalls.specs l hs → args.length = c.args.length → pre args K →
      p.wpH X (MeetsH C H X.base c (post args K) (I args K)) K (Defs.start regs ret c.args args))
    (step : ∀ X K₀ K args regs ret, X.base = E.base → X.rom = C.rom →
      X.specs = HeapCalls.specs l hs → args.length = c.args.length → pre args K₀ → ∀ d ∈ H, ∀ vs,
      vs.length = d.2.size → I args K₀ d.1 vs K →
      (q d.1).wpH X (MeetsH C H X.base c (post args K₀) fun off us K' =>
        I args K₀ off us K' ∧ lt (μ args K₀ off us K') (μ args K₀ d.1 vs K)) K
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Transforms C.abi P E Ab (E.base + BitVec.ofNat 64 C.entry) c
      (fun args h => pre args h ∧ Clear W h)
      (fun args h vs h' => post args h vs h' ∧ Clear W h') := by
  have weak : ∀ X : HCtx, X.specs = HeapCalls.specs l (hs.map (clear W)) →
      ∃ Y : HCtx, Y.toCtx = X.toCtx ∧ Y.specs = HeapCalls.specs l hs := fun X e =>
    ⟨{ X with hpre := (HeapCalls.specs l hs).hpre, hpost := (HeapCalls.specs l hs).hpost }, rfl, by
      have e1 : X.fn = l.fn := congrArg Specs.fn e
      have e2 : X.pre = l.need := congrArg Specs.pre e
      show Specs.mk X.fn X.pre _ _ = _
      rw [e1, e2]; rfl⟩
  refine HeapCalls.cut wf (fun args K off vs K' => I args K off vs K' ∧ Clear W K') μ hp hc hq code
    rom hi (hf.trans calls_clear.symm) (kinds_clear.trans kind) fl fh ?_ ?_
  · intro X K args regs ret hb hr hs' hl ⟨hpre, cl⟩
    obtain ⟨Y, ctx, e⟩ := weak X hs'
    have w := start Y K args regs ret ((congrArg Ctx.base ctx).trans hb)
      ((congrArg Ctx.rom ctx).trans hr) e hl hpre
    refine Prog.wpH_mono (fun h e ρ ⟨m, cl⟩ => ?_) (wpH_clear ctx e hs' cl w)
    rw [ctx] at m
    exact meets_clear m cl
  · intro X K₀ K args regs ret hb hr hs' hl ⟨hpre, cl₀⟩ d hd vs hv ⟨inv, cl⟩
    obtain ⟨Y, ctx, e⟩ := weak X hs'
    have w := step Y K₀ K args regs ret ((congrArg Ctx.base ctx).trans hb)
      ((congrArg Ctx.rom ctx).trans hr) e hl hpre d hd vs hv inv
    refine Prog.wpH_mono (fun h e ρ ⟨m, cl⟩ => ?_) (wpH_clear ctx e hs' cl w)
    rw [ctx] at m
    exact (meets_clear m cl).imp fun _ _ _ ⟨⟨i, lt⟩, cl⟩ => ⟨⟨i, cl⟩, lt⟩

/-! ## The checks of the kernel -/

/-- What `Func.hfits` says. -/
structure Fits (f : Func) (c : HSpec) (calls : List HCallee) (keep : List Nat) (rom : Nat) :
    Prop where
  len : f.code.length < 2^32
  rom : rom ≤ 2^32
  many : calls.length < 2^32
  first : ∃ ms, f.code[0]? = some (.op ms)
  code : ∀ (i : Nat) s, f.code[i]? = some s → s.fits calls c.quits = true
  callee : ∀ d ∈ calls, d.fits c.quits = true
  keep : ∀ r ∈ keep, kept r = true
  args : ∀ p ∈ c.args, p.1 < 64
  res : ∀ p ∈ c.res, isRet p.1 = true

theorem Func.hfits_iff {f : Func} {c : HSpec} {calls : List HCallee} {keep : List Nat} {rom : Nat}
    (h : f.hfits c calls keep rom = true) : Fits f c calls keep rom := by
  simp only [Func.hfits, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨len, rom⟩, many⟩, first⟩, code⟩, callee⟩, keep⟩, args⟩, res⟩ := h
  refine ⟨len, rom, many, ?_, fun i s e => code s (List.mem_of_getElem? e), callee, keep, args,
    res⟩
  cases e : f.code with
  | nil => rw [e] at first; cases first
  | cons s l => cases s <;> first | exact ⟨_, rfl⟩ | (rw [e] at first; cases first)

theorem isRet_slot {r : Nat} (h : isRet r = true) : ∃ i, i < 8 ∧ r = retSlot (4*i) := by
  simp only [isRet, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, retSlot, gotSlot] at h
  exact ⟨(r - 387) / 4, by omega, by simp only [retSlot]; omega⟩

/-! ## The induction -/

/-- The state `s` of the program and the state `t` of the thread agree, but for the number of
steps. -/
structure Mirror (s t : State) : Prop where
  reg : ∀ r, free r = true → s.reg r = t.reg r
  mem : s.mem = t.mem
  rd : s.rd = t.rd
  wr : s.wr = t.wr
  live : s.live = t.live
  ctl : s.ctl = t.ctl

/-- The address that the function gets as its return address. -/
def home (W : World) (f : Func) : W64 := (W.env f).base + BitVec.ofNat 64 (theEnd + 1)

theorem fetch_insn {W : World} {f : Func} {calls : List HCallee} {keep : List Nat} {i : Insn}
    (h : fetch (abi f calls).dec (outer W f calls keep) s = some i) :
    f.insn calls (s.pc - (W.env f).base).toNat = some i := by
  unfold fetch at h
  dsimp only [abi] at h
  split at h
  · cases h
  · rename_i j e
    rw [show (outer W f calls keep).base = (W.env f).base from rfl] at e
    rw [e]
    cases c : (decide ((s.pc - (outer W f calls keep).base).toNat + j.size ≤
        (outer W f calls keep).size) && allowed s.rd s.pc.toNat j.size &&
        (List.range j.size).all fun k => !s.wr (s.pc.toNat + k)) with
    | true => rw [c] at h; exact h
    | false => rw [c] at h; cases h

theorem insn_some {f : Func} {calls : List HCallee} {n : Nat} {i : Insn}
    (h : f.insn calls n = some i) : ∃ s, f.code[n]? = some s ∧ s.insn calls n = some i := by
  unfold Func.insn at h
  split at h
  · rename_i s e; exact ⟨s, e, h⟩
  · cases h

theorem alike (W : World) (f : Func) (calls : List HCallee) (keep : List Nat) :
    Alike (outer W f calls keep) (W.env f) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A state at the start of a call. -/
theorem enters_some (W : World) (g : Func) (s : State) (d : Nat) : ∃ t, Enters W g s d t := by
  refine ⟨{ s with
    reg := fun r => if r < 64 then s.reg (outSlot 0 (4*r)) else
      if r = 64 then BitVec.ofNat 64 (d + g.size) else
      match g.tables[r - 65]? with
      | some n => W.addr n
      | none => 0#64
    rd := fun a => s.rd a || inside d g.size a
    wr := fun a => s.wr a || inside d g.size a
    tick := s.tick + 1 }, fun i lt => ite_eq_left lt, rfl, fun k n h => ?_, fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
  have e : tableAt (k+1) - 65 = k+1 := by simp only [tableAt]; omega
  have a : ¬ tableAt (k+1) < 64 := by simp only [tableAt]; omega
  have b : tableAt (k+1) ≠ 64 := by simp only [tableAt]; omega
  dsimp only
  rw [ite_eq_right a, ite_eq_right b, e, h]

/-- A call goes on if there is a free place, so `Step.full` is not the only step. -/
theorem call_goes {W : World} {f g : Func} {i n res d : Nat} {s : State} {up : List Frame}
    {sizes : List Nat} (code : f.code[i]? = some (.call n sizes res)) (hg : W.find n = some g)
    (hs : g.params = sizes) (hr : g.res = res) (fr : Free g s d) :
    ∃ t, Step W ⟨f, i, s, up, none⟩ ⟨g, 0, t, ⟨f, i, s, d⟩ :: up, none⟩ :=
  (enters_some W g s d).imp fun _ en => .call code hg hs hr fr en

/-- A state after a call. -/
theorem leaves_some (g : Func) (c : Frame) (s : State) : ∃ t, Leaves g c s t := by
  refine ⟨{ s with
    reg := fun r => if ∃ i, i < 8 ∧ r = gotSlot (4*i) then s.reg (r - 32) else c.s.reg r
    rd := fun a => s.rd a && !inside c.start g.size a
    wr := fun a => s.wr a && !inside c.start g.size a
    tick := s.tick + 1 }, fun i lt => ?_, fun r _ h => ?_, rfl, fun _ => rfl, fun _ => rfl, rfl,
    rfl, rfl⟩
  · dsimp only
    rw [ite_eq_left ⟨i, lt, rfl⟩]
    congr 1
    simp only [gotSlot, retSlot]; omega
  · exact ite_eq_right fun ⟨i, lt, e⟩ => h i lt e

theorem inside_iff {d n a : Nat} : inside d n a = true ↔ d ≤ a ∧ a < d + n := by
  simp only [inside, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]

/-- The rest of the memory with `n` more bytes from `d` on. -/
def _root_.AsIf.Machine.Rest.more (R : Rest) (d n : Nat) : Rest :=
  ⟨fun a => R.rd a || inside d n a, fun a => R.wr a || inside d n a, R.live⟩

section
variable {W : World} {g : Func} {c : HSpec} {d : Nat} {args : List W64} {R : Rest} {h : Heap}
  {w x : State}

theorem Free.not (fr : Free g s d) {a : Nat} (r : s.rd a = true) : inside d g.size a = false := by
  rw [Bool.eq_false_iff, ne_eq, inside_iff]
  intro i
  rw [fr.none a i.1 i.2] at r
  cases r

theorem Enters.end' (en : Enters W g s d t) (fr : Free g s d) :
    (t.reg localEnd).toNat = d + g.size := by
  have := fr.room
  rw [en.local', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The function `g` can start after a call. -/
theorem Asks.given (a : Asks c s args R h) (cl : Clear W h) (l : W.Loaded s) (fr : Free g s d)
    (en : Enters W g s d t) (fit : ∀ p ∈ c.args, p.1 < 64) :
    Given W g c t args (R.more d g.size) h where
  starts := by
    have e := en.end' fr
    have o := fr.room
    refine ⟨fun y hy => ?_, en.tables, ?_, ?_, fun b l u => ?_, fun b w => ?_⟩
    · obtain ⟨al, room, bytes⟩ := cl.rest l a.heap y hy
      refine ⟨al, room, fun j lt => ?_⟩
      obtain ⟨r, w, b⟩ := bytes j lt
      have r' := a.heap.rd_rest r
      refine ⟨Bool.or_eq_true_iff.2 (.inl r), Bool.or_eq_false_iff.2 ⟨w, fr.not r'⟩, ?_⟩
      show (t.mem _).toNat = _
      rw [en.mem _ r']
      exact b
    · show g.size ≤ (t.reg localEnd).toNat; omega
    · show ((t.reg localEnd).toNat - _) % _ = 0
      rw [e, Nat.add_sub_cancel]; exact fr.align
    · have l : (t.reg localEnd).toNat - g.size ≤ b := l
      have u : b < (t.reg localEnd).toNat := u
      exact Bool.or_eq_true_iff.2 (.inr (inside_iff.2 (by omega)))
    · exact Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 w).imp (a.sub b) id)
  args := (args_map fun p hp => en.args _ (fit p hp)).1 a.args
  heap := {
    mem := fun b e => (en.mem b (a.heap.rd_heap e)).trans (a.heap.mem b e)
    rd := fun b => by
      show t.rd b = ((R.rd b || inside d g.size b) || h.rd b)
      rw [en.rd, a.heap.rd, Bool.or_right_comm]
    wr := fun b => by
      show t.wr b = ((R.wr b || inside d g.size b) || h.wr b)
      rw [en.wr, a.heap.wr, Bool.or_right_comm]
    live := fun p => by rw [en.live]; exact a.heap.live p
    apart := fun b e => Bool.or_eq_false_iff.2 ⟨a.heap.apart b e, fr.not (a.heap.rd_heap e)⟩
    old := a.heap.old }
  pre := a.pre

/-- What the caller sees of a function of the module, which was called in the state `s`, started in
`t` and was at a `ret` in `w`. -/
theorem Made.answers {f : Frame} (hs : f.start = d) (m : Made g c t w args (R.more d g.size) h)
    (a : Asks c s args R h) (fr : Free g s d) (en : Enters W g s d t) (le : Leaves g f w x)
    (fit : ∀ p ∈ c.res, isRet p.1 = true) : Answers c s x args R h := by
  obtain ⟨vs, h', mem, i, len, res, po⟩ := m
  subst hs
  have e := en.end' fr
  have away : ∀ b, R.rd b = true → inside f.start g.size b = false := fun b r =>
    fr.not (a.heap.rd_rest r)
  have away' : ∀ b, h'.rd b = true → inside f.start g.size b = false := fun b r =>
    (Bool.or_eq_false_iff.1 (i.apart b r)).2
  refine ⟨vs, h', fun b r => ?_, {
    mem := fun b e => by rw [le.mem]; exact i.mem b e
    rd := fun b => ?_
    wr := fun b => ?_
    live := fun p => by rw [le.live]; exact i.live p
    apart := fun b e => (Bool.or_eq_false_iff.1 (i.apart b e)).1
    old := i.old }, len, ?_, po⟩
  · have o := away b r
    rw [Bool.eq_false_iff, ne_eq, inside_iff] at o
    rw [le.mem, mem b (Bool.or_eq_true_iff.2 (.inl r)) (by omega), en.mem b (a.heap.rd_rest r)]
  · rw [le.rd, i.rd]
    show (((R.rd b || inside f.start g.size b) || h'.rd b) && !inside f.start g.size b) = _
    cases z : inside f.start g.size b with
    | false => rw [Bool.or_false, Bool.not_false, Bool.and_true]
    | true =>
      cases r : R.rd b with
      | true => rw [away b r] at z; cases z
      | false =>
        cases r' : h'.rd b with
        | true => rw [away' b r'] at z; cases z
        | false => rfl
  · rw [le.wr, i.wr]
    show (((R.wr b || inside f.start g.size b) || h'.wr b) && !inside f.start g.size b) = _
    cases z : inside f.start g.size b with
    | false => rw [Bool.or_false, Bool.not_false, Bool.and_true]
    | true =>
      cases r : R.wr b with
      | true => rw [away b (a.sub b r)] at z; cases z
      | false =>
        cases r' : h'.wr b with
        | true => rw [away' b (h'.sub b r')] at z; cases z
        | false => rfl
  · refine results_map (fun p hp => ?_) res
    obtain ⟨i, lt, e⟩ := isRet_slot (fit p hp)
    have e1 : p.1 + 32 = gotSlot (4*i) := by rw [e]; simp only [gotSlot, retSlot]; omega
    rw [e1, le.res i lt, e]

end

/-- What the induction needs to know at the ends of the thread. -/
structure Finish (W : World) (f : Func) (quits : Bool) (up : List Frame) (P : State → Prop)
    (Q : Thread → Prop) : Prop where
  over : ∀ s, P s → Over W f s ∨ s.pc = home W f
  full : ∀ t, t.stop = some .full → Q t
  exit : quits = true → ∀ t, t.stop = some .exit → Q t
  ret : ∀ s t i, P s → s.pc = home W f → f.code[i]? = some .ret → Mirror s t →
    Q ⟨f, i, t, up, none⟩

section
attribute [local irreducible] outside theEnd

theorem outside_eq (k : Nat) : outside k = 4294967296 + k := by unfold outside; rfl
theorem theEnd_eq : theEnd = 8589934592 := by unfold theEnd; rfl

theorem free_out {i : Nat} (h : i < 64) : free (outSlot 0 (4*i)) = true := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', beq_ne, outSlot, back, goBack]
  omega

theorem free_got {i : Nat} (h : i < 8) : free (gotSlot (4*i)) = true := by
  simp only [free, Bool.and_eq_true, Bool.not_eq_true', beq_ne, gotSlot, back, goBack]
  omega

theorem Asks.same {c : HSpec} {args : List W64} {R : Rest} {h : Heap} (m : Mirror s t)
    (fit : ∀ p ∈ c.args, p.1 < 64) : Asks c s args R h ↔ Asks c t args R h := by
  have regs : ∀ p ∈ sent c.args, s.reg p.1 = t.reg p.1 := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact m.reg _ (free_out (fit q hq))
  refine ⟨fun a => ⟨(args_same regs).1 a.args, a.heap.congr m.rd.symm m.wr.symm m.live.symm
      fun _ _ => by rw [m.mem], a.sub, a.pre⟩,
    fun a => ⟨(args_same regs).2 a.args, a.heap.congr m.rd m.wr m.live
      fun _ _ => by rw [m.mem], a.sub, a.pre⟩⟩

/-- The end of a call: the thread is in the state `x`. -/
theorem after_call {W : World} {f : Func} {calls : List HCallee} {keep : List Nat} {k i : Nat}
    {d : HCallee} {s t x : State} (hkeep : ∀ r ∈ keep, kept r = true) (hd : calls[k]? = some d)
    (fa : ∀ p ∈ d.spec.args, p.1 < 64) (fr : ∀ p ∈ d.spec.res, isRet p.1 = true)
    (m : Mirror s t) (loaded : W.Loaded t)
    (hback : s.reg back = (W.env f).base + BitVec.ofNat 64 (i+1))
    (hhome : s.reg goBack = home W f) (pc : s.pc = (W.env f).base + BitVec.ofNat 64 (outside k))
    (ex : ∃ args R h, Asks d.spec s args R h ∧ Clear W h)
    (regs : ∀ r, r ≠ carryFlag → (∀ i, i < 8 → r ≠ gotSlot (4*i)) → x.reg r = t.reg r)
    (ctl : x.ctl = t.ctl)
    (ans : ∀ args R h, Asks d.spec t args R h → Clear W h → Answers d.spec t x args R h) :
    ∃ y, (outer W f calls keep).ext s.pc s y ∧ Mirror y x ∧ y.tick = x.tick ∧
      y.pc = (W.env f).base + BitVec.ofNat 64 (i+1) ∧ y.reg goBack = home W f ∧ W.Loaded x := by
  have reg : ∀ r, free r = true → kept r = true → x.reg r = s.reg r := fun r fr kp => by
    simp only [kept, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_ne, Nat.blt_eq,
      Nat.ble_eq] at kp
    rw [m.reg r fr]
    refine regs r kp.1.2 fun i lt e => ?_
    simp only [gotSlot] at kp e
    omega
  let y : State := { x with
    reg := fun r => cond (Nat.beq r back) ((W.env f).base + BitVec.ofNat 64 (i+1))
      (cond (Nat.beq r goBack) (home W f) (x.reg r))
    pc := (W.env f).base + BitVec.ofNat 64 (i+1) }
  have yreg : ∀ r, free r = true → y.reg r = x.reg r := fun r h => by
    simp only [free, Bool.and_eq_true, Bool.not_eq_true'] at h
    show cond _ _ (cond _ _ _) = _
    rw [h.1, h.2]
    rfl
  refine ⟨y, ⟨k, d, hd, pc, ex, .inr fun args R h a cl => ?_⟩,
    ⟨yreg, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  · have a' := (Asks.same m fa).1 a
    obtain ⟨vs, h', mem, i', len, res, po⟩ := ans args R h a' cl
    refine ⟨vs, h', {
      back := rfl, pc := hback.symm, sp := ?_, keep := fun r hr => ?_
      mem := fun b r _ => ?_, rd := rfl, wr := rfl, live := rfl, ctl := ctl.trans m.ctl.symm },
      i'.congr rfl rfl rfl fun _ _ => rfl, len, results_same (fun p hp => ?_) res, po,
      (cl.rest loaded a'.heap).clear i'.apart⟩
    · exact (yreg localEnd rfl).trans (reg localEnd rfl rfl)
    · have kp := hkeep r hr
      cases fr : free r with
      | true => exact (yreg r fr).trans (reg r fr kp)
      | false =>
        simp only [free, Bool.and_eq_false_iff, Bool.not_eq_false', Nat.beq_eq] at fr
        rcases fr with rfl | rfl
        · cases kp
        · exact hhome.symm
    · exact (mem b r).trans (by rw [← m.mem]; rfl)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨i, lt, e⟩ := isRet_slot (fr q hq)
      refine yreg _ ?_
      show free (q.1 + 32) = true
      rw [show q.1 + 32 = gotSlot (4*i) by rw [e]; simp only [gotSlot, retSlot]; omega]
      exact free_got lt
  · obtain ⟨args, R, h, a, cl⟩ := ex
    have a' := (Asks.same m fa).1 a
    obtain ⟨vs, h', mem, i', _⟩ := ans args R h a' cl
    exact (cl.rest loaded a'.heap).past i' mem

/-- The thread before the statement `i`, and the program. -/
structure At (W : World) (f : Func) (i : Nat) (s t : State) : Prop where
  lt : i < 2^32
  same : Mirror s t
  tick : s.tick = t.tick
  pc : s.pc = (W.env f).base + BitVec.ofNat 64 i
  home : s.reg (cond (Nat.beq i 0) back goBack) = home W f
  loaded : W.Loaded t

/-- The thread before a call, and the program at the function that it calls. -/
structure Calls (W : World) (f : Func) (calls : List HCallee) (i : Nat) (s t : State) :
    Prop where
  lt : i + 1 < 2^32
  same : Mirror s t
  back : s.reg back = (W.env f).base + BitVec.ofNat 64 (i+1)
  home : s.reg goBack = home W f
  callee : ∃ k d, calls[k]? = some d ∧ s.pc = (W.env f).base + BitVec.ofNat 64 (outside k) ∧
    f.code[i]? = some (.call d.name d.params d.out)
  loaded : W.Loaded t

theorem follows {W : World} {f : Func} {c : HSpec} {calls : List HCallee} {keep : List Nat}
    {rom : Nat} {up : List Frame} {P : State → Prop} {Q : Thread → Prop}
    (fit : Fits f c calls keep rom) (lk : HLinked W calls)
    (fin : Finish W f c.quits up P Q) {s : State}
    (h : Machine.Reach (abi f calls).dec (outer W f calls keep) P s) :
    (∀ i t, At W f i s t → Reach W Q ⟨f, i, t, up, none⟩) ∧
      ∀ i t, Calls W f calls i s t → Reach W Q ⟨f, i, t, up, none⟩ := by
  have many := fit.many
  have small : ∀ {k : Nat} {d : HCallee}, calls[k]? = some d → k < 2^32 := fun h =>
    Nat.lt_trans (List.getElem?_eq_some_iff.1 h).1 many
  -- the end and the return address are no statement and no function
  have notDone : ∀ {s : State} {n : Nat}, P s → s.pc = (W.env f).base + BitVec.ofNat 64 n →
      n < theEnd → False := by
    intro s n p pc lt
    rw [theEnd_eq] at lt
    rcases fin.over s p with e | e
    · have := place_inj (by rw [theEnd_eq]; omega) (by omega) (e.symm.trans pc)
      rw [theEnd_eq] at this; omega
    · have := place_inj (by rw [theEnd_eq]; omega) (by omega) (e.symm.trans pc)
      rw [theEnd_eq] at this; omega
  have notOut : ∀ {s t : State} {n : Nat}, (outer W f calls keep).ext s.pc s t →
      s.pc = (W.env f).base + BitVec.ofNat 64 n → n < 2^64 → n < 2^32 ∨ theEnd ≤ n → False := by
    intro s t n ⟨k, d, hd, pc, _⟩ e lt o
    have := small hd
    have := place_inj lt (by rw [outside_eq]; omega) (e.symm.trans pc)
    rw [outside_eq] at this
    rw [theEnd_eq] at o
    omega
  have fetched : ∀ {s : State} {ins : Insn} {n : Nat},
      fetch (abi f calls).dec (outer W f calls keep) s = some ins →
      s.pc = (W.env f).base + BitVec.ofNat 64 n → n < 2^64 →
      ∃ x, f.code[n]? = some x ∧ x.insn calls n = some ins ∧ n < 2^32 - 1 + 1 := by
    intro s ins n h pc lt
    have := fetch_insn h
    rw [pc, place_sub lt] at this
    obtain ⟨x, e, g⟩ := insn_some this
    exact ⟨x, e, g, Nat.lt_trans (List.getElem?_eq_some_iff.1 e).1 fit.len⟩
  induction h with
  | @done s p =>
    refine ⟨fun i t a => (notDone p a.pc ?_).elim, fun i t a => ?_⟩
    · have := a.lt; rw [theEnd_eq]; omega
    · obtain ⟨k, d, hd, pc, _⟩ := a.callee
      have := small hd
      exact (notDone p pc (by rw [outside_eq, theEnd_eq]; omega)).elim
  | @call s o e _ ih =>
    refine ⟨fun i t a => ?_, fun i t a => ?_⟩
    · obtain ⟨u, e⟩ := e
      have := a.lt
      exact (notOut e a.pc (by omega) (.inl this)).elim
    obtain ⟨k, d, hd, pc, code⟩ := a.callee
    have fitd := fit.callee d (List.mem_of_getElem? hd)
    simp only [HCallee.fits, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at fitd
    -- the arguments and the heap, from any outcome of the call
    have ex : ∃ args R h, Asks d.spec s args R h ∧ Clear W h := by
      obtain ⟨_, k', d', hd', pc', args, _⟩ := e
      have := small hd
      have := small hd'
      have := place_inj (by rw [outside_eq]; omega) (by rw [outside_eq]; omega)
        (pc.symm.trans pc')
      rw [outside_eq, outside_eq] at this
      obtain rfl : k = k' := by omega
      rw [hd] at hd'
      cases hd'
      exact args
    have after := fun {x : State} regs ctl ans => after_call (x := x) (i := i) fit.keep hd
      fitd.1.1 fitd.1.2 a.same a.loaded a.back a.home pc ex regs ctl ans
    rcases lk d (List.mem_of_getElem? hd) with ⟨g, hg, hpar, hout, ful⟩ | sys
    · refine .step ⟨_, .full code hg hpar hout⟩ fun v hv => ?_
      cases hv with
      | full => exact .done (fin.full _ rfl)
      | sys code' none _ _ | sysFull code' none _ _ =>
        rw [code] at code'
        cases code'
        rw [hg] at none; cases none
      | @call _ _ _ _ _ _ _ g' dd u code' hg' _ _ fr en =>
        rw [code] at code'
        cases code'
        rw [hg] at hg'
        cases hg'
        have given := fun {args R h} (x : Asks d.spec t args R h) (cl : Clear W h) =>
          x.given cl a.loaded fr en fitd.1.1
        refine (ful u _ ?_).trans fun w o => ?_
        · obtain ⟨args, R, h, x, cl⟩ := ex
          exact ⟨args, _, h, given ((Asks.same a.same fitd.1.1).1 x) cl⟩
        rcases o with o | ⟨q, o⟩ | ⟨ends, made⟩
        · exact .done (fin.full _ o)
        · refine .done (fin.exit ?_ _ o)
          rcases fitd.2 with n | y
          · rw [q] at n; cases n
          · exact y
        · obtain ⟨g', j, w, up', stop⟩ := w
          obtain rfl : g' = g := ends.f
          obtain rfl : up' = _ := ends.up
          obtain rfl : stop = none := ends.stop
          obtain ⟨x, le⟩ := leaves_some g' ⟨f, i, t, dd⟩ w
          refine .step ⟨_, .ret ends.ret le⟩ fun v hv => ?_
          cases hv with
          | ret _ le =>
            obtain ⟨y, hy, m, tick, ypc, yhome, ld⟩ := after le.regs
              (le.ctl.trans (ends.ctl.trans en.ctl)) fun args R h x cl =>
                (made args _ h (given x cl)).answers rfl x fr en le fitd.1.2
            refine (ih y hy).1 (i+1) _ ⟨a.lt, m, tick, ypc, ?_, ld⟩
            exact yhome
          | _ h => have := ends.ret.symm.trans h; cases this
      | _ h => rw [code] at h; cases h
    · refine .step ?_ fun v hv => ?_
      · obtain ⟨args, R, h, x, _⟩ := ex
        obtain ⟨u, su, re⟩ := sys.returns t args R h ((Asks.same a.same fitd.1.1).1 x)
        exact ⟨_, .sys code sys.absent su re⟩
      cases hv with
      | sys code' _ su re =>
        rw [code] at code'
        cases code'
        obtain ⟨y, hy, m, tick, ypc, yhome, ld⟩ := after re.regs re.ctl fun args R h x _ =>
          sys.obeys t _ su re args R h x
        refine (ih y hy).1 (i+1) _ ⟨a.lt, m, tick, ypc, ?_, ld⟩
        exact yhome
      | call code' some _ _ _ _ =>
        rw [code] at code'
        cases code'
        rw [sys.absent] at some; cases some
      | full code' some _ _ =>
        rw [code] at code'
        cases code'
        rw [sys.absent] at some; cases some
      | sysFull => exact .done (fin.full _ rfl)
      | _ h => rw [code] at h; cases h
  | @step s s' ins mode hf ex next ih =>
    refine ⟨fun i t a => ?_, fun i t a => ?_⟩
    rotate_left
    · obtain ⟨k, d, hd, pc, _⟩ := a.callee
      have := small hd
      obtain ⟨_, _, _, lt⟩ := fetched hf pc (by rw [outside_eq]; omega)
      rw [outside_eq] at lt
      omega
    have ilt := a.lt
    obtain ⟨x, code, hins, _⟩ := fetched hf a.pc (by omega)
    have len : i + 1 < 2^32 := by
      have := (List.getElem?_eq_some_iff.1 code).1
      have := fit.len
      omega
    have fits := fit.code i x code
    have near : Near s t := ⟨a.same.reg, a.same.mem, a.same.rd, a.same.wr, a.tick⟩
    have exec : ∃ s1, execAll (outer W f calls keep) ins.body s = some s1 ∧ s' = { s1 with
        pc := ins.flow.target (outer W f calls keep) s1 ins.size, tick := s1.tick + 1 } := by
      unfold Insn.exec at ex
      split at ex
      · cases ex
      · rename_i s1 e; cases ex; exact ⟨s1, e, rfl⟩
    obtain ⟨s1, ran, rfl⟩ := exec
    clear ex
    -- only the first statement finds the return address in `back`
    have home : (∀ ms, x ≠ .op ms) → i ≠ 0 ∧ s.reg goBack = home W f := fun no => by
      have ne : i ≠ 0 := fun e => by
        obtain ⟨ms, first⟩ := fit.first
        rw [e, first] at code
        cases code
        exact no ms rfl
      have := a.home
      rw [beq_ne.2 ne] at this
      exact ⟨ne, this⟩
    have move : ∀ (l : Nat) (e : Exp), s.reg goBack = AsIf.GPU.PTX64.home W f →
        target l = true → ins = ⟨0, [], .goto e⟩ ∨ ins = ⟨0, [], .jump l⟩ →
        e.eval (outer W f calls keep) s = (W.env f).base + BitVec.ofNat 64 l →
        Reach W Q ⟨f, l, State.next t, up, none⟩ := by
      intro l e hh hl hi he
      simp only [target, Bool.and_eq_true, Nat.blt_eq] at hl
      refine ih.1 l _ ⟨hl.2, ?_, ?_, ?_, ?_, a.loaded⟩
      all_goals
        rcases hi with rfl | rfl <;> cases ran
      · exact { a.same with }
      · exact { a.same with }
      · exact congrArg (· + 1) a.tick
      · exact congrArg (· + 1) a.tick
      · exact he
      · rfl
      · rw [beq_ne.2 (by omega)]; exact hh
      · rw [beq_ne.2 (by omega)]; exact hh
    have up1 : target (i+1) = true := by
      simp only [target, Bool.and_eq_true, Nat.blt_eq]; omega
    cases x with
    | bad l => cases fits
    | op ms =>
      have fits : ms.all Micro.clean = true := fits
      cases hins
      -- the state after the copy of the return address
      have copy : ∃ s2, execAll (outer W f calls keep) ms s2 = some s1 ∧ Near s2 t ∧
          s2.reg goBack = AsIf.GPU.PTX64.home W f ∧ s2.ctl = s.ctl ∧
            s2.live = s.live := by
        have hh := a.home
        cases z : Nat.beq i 0 with
        | true =>
          rw [z] at hh ran
          refine ⟨s.put goBack (s.reg back), ran,
            ⟨fun r fr => ?_, near.mem, near.rd, near.wr, near.tick⟩, ?_, rfl, rfl⟩
          · have := (free_ne fr).2
            show cond (Nat.beq r goBack) _ _ = _
            rw [beq_ne.2 (Ne.symm (beq_ne.1 this))]
            exact near.reg r fr
          · exact hh
        | false => rw [z] at hh ran; exact ⟨s, ran, near, hh, rfl, rfl⟩
      obtain ⟨s2, ex, n2, h2, c2, l2⟩ := copy
      obtain ⟨t1, et, n1, q⟩ := execAll_near (alike W f calls keep) n2 fits ex
      have qt := execAll_quiet fits et
      refine .step ⟨_, .op code et⟩ fun v hv => ?_
      cases hv with
      | op code' et' =>
        rw [code] at code'
        cases code'
        rw [et] at et'
        cases et'
        refine ih.1 (i+1) _ ⟨len, {
          reg := n1.reg, mem := n1.mem, rd := n1.rd, wr := n1.wr
          live := (q.live.trans l2).trans (a.same.live.trans qt.live.symm)
          ctl := (q.ctl.trans c2).trans (a.same.ctl.trans qt.ctl.symm) },
          congrArg (· + 1) n1.tick, rfl, ?_, fun x hx => ?_⟩
        · exact q.goBack.trans h2
        · obtain ⟨al, room, bytes⟩ := a.loaded x hx
          refine ⟨al, room, fun j lt => ?_⟩
          obtain ⟨r, w, b⟩ := bytes j lt
          exact ⟨(congrFun qt.rd _).trans r, (congrFun qt.wr _).trans w,
            (congrArg BitVec.toNat (qt.mem _ w)).trans b⟩
      | _ h => rw [code] at h; cases h
    | label l =>
      cases hins
      refine .step ⟨_, .label code⟩ fun v hv => ?_
      cases hv with
      | label _ =>
        exact move (i+1) (.image (i+1)) (home (by intro _ h; cases h)).2 up1 (.inr rfl) rfl
      | _ h => rw [code] at h; cases h
    | jump l =>
      cases hins
      refine .step ⟨_, .jump code⟩ fun v hv => ?_
      cases hv with
      | jump code' =>
        rw [code] at code'
        cases code'
        exact move l (.image l) (home (by intro _ h; cases h)).2 fits (.inr rfl) rfl
      | _ h => rw [code] at h; cases h
    | branch neg p l =>
      have fits : (free p && target l) = true := fits
      rw [Bool.and_eq_true] at fits
      cases hins
      refine .step ⟨_, .branch code⟩ fun v hv => ?_
      cases hv with
      | branch code' =>
        rw [code] at code'
        cases code'
        refine move _ _ (home (by intro _ h; cases h)).2 ?_ (.inl rfl) ?_
        · cases (t.reg p == 0#64) == neg
          · exact up1
          · exact fits.2
        · show cond (s.reg p == 0#64) (_ + BitVec.ofNat 64 _) (_ + BitVec.ofNat 64 _) = _
          rw [near.reg p fits.1]
          cases t.reg p == 0#64 <;> cases neg <;> rfl
      | _ h => rw [code] at h; cases h
    | call g sizes res =>
      have hh := home (by intro _ h; cases h)
      have fits : (match (position g 0 calls).bind (calls[·]?) with
        | some d => decide (d.params = sizes) && Nat.beq d.out res
        | none => false) = true := fits
      cases hk : position g 0 calls with
      | none => rw [hk] at fits; cases fits
      | some k =>
        obtain ⟨j, d, ek, hd, hn⟩ := position_some hk
        obtain rfl : k = j := by omega
        rw [hk] at fits
        dsimp only [Option.bind] at fits
        rw [hd] at fits
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at fits
        obtain ⟨rfl, rfl⟩ := fits
        subst hn
        simp only [Stmt.insn, hk, Option.map] at hins
        cases hins
        cases ran
        refine ih.2 i t ⟨len, { a.same with reg := fun r fr => ?_ }, rfl, hh.2,
          ⟨k, d, hd, rfl, code⟩, a.loaded⟩
        show cond (Nat.beq r back) _ _ = _
        rw [beq_ne.2 (Ne.symm (beq_ne.1 (free_ne fr).1))]
        exact a.same.reg r fr
    | ret =>
      have hh := (home (by intro _ h; cases h)).2
      cases hins
      cases ran
      have pc : (Flow.goto (.reg goBack)).target (outer W f calls keep) s 0 =
        (W.env f).base + BitVec.ofNat 64 (theEnd + 1) := hh
      cases next with
      | done p => exact .done (fin.ret _ t i p hh code { a.same with })
      | step _ hf _ _ =>
        obtain ⟨_, _, _, lt⟩ := fetched hf pc (by rw [theEnd_eq]; omega)
        rw [theEnd_eq] at lt
        omega
      | call _ e _ =>
        obtain ⟨_, e⟩ := e
        exact (notOut e pc (by rw [theEnd_eq]; omega) (.inr (by omega))).elim
    | exit =>
      refine .step ⟨_, .exit code⟩ fun v hv => ?_
      cases hv with
      | exit _ => exact .done (fin.exit fits _ rfl)
      | _ h => rw [code] at h; cases h
    | trap =>
      refine .step ⟨_, .trap code⟩ fun v hv => ?_
      cases hv with
      | trap _ => exact .done (fin.exit fits _ rfl)
      | _ h => rw [code] at h; cases h

/-! ## The contract -/

/-- `rom` is the first table of `f`, with the alignment `align`. -/
def Rom (W : World) (f : Func) (rom : Chunk) (align : Nat) : Prop :=
  match f.tables with
  | [] => rom = ⟨0, 0, 0⟩
  | n :: _ => ∃ t ∈ W.tables, t.name = n ∧ rom = ⟨0, t.size, t.data⟩ ∧ t.align = align

theorem no_bytes {n : Nat} {rd wr : Nat → Bool} {m : Mem} (h : n ≤ E.size) :
    (⟨n, 0, 0⟩ : Chunk).Loaded E rd wr m := by
  have no : ∀ {i : Nat}, n ≤ i → ¬ i < n + 0 := fun a b => by omega
  exact ⟨h, fun h => absurd h (Nat.lt_irrefl 0), fun _ a b => (no a b).elim,
    fun _ a b => (no a b).elim, fun _ a b => (no a b).elim⟩

/-- The registers have the addresses of the tables of `f` after the first one. -/
def Named (W : World) (f : Func) (s : State) : Prop :=
  ∀ k n, f.tables[k+1]? = some n → s.reg (tableAt (k+1)) = W.addr n

/-- The contract of `f` with a heap, from the contract of its program, which can use what a start
state has to do with the tables. -/
theorem hfulfils_from {W : World} {f : Func} {c : HSpec} {calls : List HCallee} {keep : List Nat}
    {rom : Chunk} {align : Nat} (fit : f.hfits c calls keep rom.size = true)
    (lk : HLinked W calls) (hr : Rom W f rom align)
    (h : (W.env f).base.toNat % align = 0 → ∀ s args R K,
      s.pc = (W.env f).base + BitVec.ofNat 64 0 →
      Ready (abi f calls) [⟨f.code.length, 0, 0⟩, rom] (outer W f calls keep) f.size (R.of s) →
      Args s c.args args → K.In R s → c.pre args K ∧ Clear W K → W.Loaded (R.of s) → Named W f s →
      Machine.Reach (abi f calls).dec (outer W f calls keep) (fun t => Over W f t ∨ ∃ vs h',
        Returned (abi f calls) (f.hcall c) (R.of s) (R.of t) ∧ h'.In R t ∧
        vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
        c.post args K vs h' ∧ Clear W h') s) :
    HFulfils W f c := by
  intro s up ex
  have fit := f.hfits_iff fit
  let s1 : State := { s with
    reg := fun r => cond (Nat.beq r back) (home W f) (s.reg r)
    pc := (W.env f).base + BitVec.ofNat 64 0 }
  have reg : ∀ r, r ≠ back → s1.reg r = s.reg r := fun r ne => by
    show cond _ _ _ = _
    rw [beq_ne.2 ne]; rfl
  have regs : ∀ p ∈ c.args, s1.reg p.1 = s.reg p.1 := fun p hp => by
    have := fit.args p hp
    exact reg _ (by simp only [back]; omega)
  have hsp : s1.reg localEnd = s.reg localEnd := reg _ (by decide)
  have start : ∀ {args : List W64} {R : Rest} {h : Heap}, Given W f c s args R h →
      (W.env f).base.toNat % align = 0 ∧
      Ready (abi f calls) [⟨f.code.length, 0, 0⟩, rom] (outer W f calls keep) f.size (R.of s1) := by
    intro args R h g
    have st := g.starts
    refine ⟨?_, ?_⟩
    · unfold Rom at hr
      unfold World.env
      dsimp only
      split at hr
      · rename_i e; rw [e]; exact Nat.zero_mod _
      · rename_i n l e
        obtain ⟨x, hx, hn, _, ha⟩ := hr
        rw [e, ← ha, ← hn]
        exact (st.loaded x hx).1
    have hrom : rom.Loaded (outer W f calls keep) R.rd R.wr s.mem := by
      unfold Rom at hr
      split at hr
      · subst hr
        exact no_bytes (Nat.zero_le _)
      · rename_i n l e
        obtain ⟨x, hx, hn, rfl, _⟩ := hr
        obtain ⟨_, room, bytes⟩ := st.loaded x hx
        have base : (outer W f calls keep).base = W.addr x.name := by
          show (W.env f).base = _
          simp only [World.env, e, hn]
        refine ⟨by rw [Nat.zero_add]; exact fit.rom, fun _ => ?_, fun i _ h => ?_,
          fun i _ h => ?_, fun i _ h => ?_⟩
        · rw [base]; simpa only [Nat.zero_add] using room
        all_goals
          rw [base]
          have b := bytes i (by simpa only [Nat.zero_add] using h)
        · exact b.1
        · exact b.2.1
        · exact b.2.2
    exact {
      program := fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact no_bytes (Nat.le_of_lt fit.len)
        · rw [List.mem_singleton.1 hx]; exact hrom
      place := Nat.mod_one _
      top := nofun
      env := rfl
      mode := rfl
      align := by
        show (s1.reg localEnd).toNat % f.align = f.size % f.align
        rw [hsp]
        have al : ((s.reg localEnd).toNat - f.size) % f.align = 0 := st.align
        have ro : f.size ≤ (s.reg localEnd).toNat := st.room
        have e : (s.reg localEnd).toNat = (s.reg localEnd).toNat - f.size + f.size :=
          (Nat.sub_add_cancel ro).symm
        rw [e, Nat.add_mod, al, Nat.zero_add, Nat.mod_mod]
      room := by show f.size ≤ (s1.reg localEnd).toNat; rw [hsp]; exact st.room
      stack := by show ∀ a, (s1.reg localEnd).toNat - _ ≤ a → _; rw [hsp]; exact st.own
      sub := st.sub
      back := fun h => by cases h
      goes := ⟨Nat.mod_one _, nofun⟩ }
  have ends : ∀ t : State, Over W f t ∨ t.pc = home W f →
      Stuck (abi f calls).dec (outer W f calls keep) t := by
    intro t o
    have : ∃ n, t.pc = (W.env f).base + BitVec.ofNat 64 n ∧ (n = theEnd ∨ n = theEnd + 1) :=
      o.elim (fun e => ⟨_, e, .inl rfl⟩) fun e => ⟨_, e, .inr rfl⟩
    obtain ⟨n, pc, hn⟩ := this
    rw [theEnd_eq] at hn
    refine ⟨?_, fun u ⟨k, d, hd, pc', _⟩ => ?_⟩
    · cases hf : fetch (abi f calls).dec (outer W f calls keep) t with
      | none => rfl
      | some i =>
        have := fetch_insn hf
        rw [pc, place_sub (by omega)] at this
        obtain ⟨x, e, _⟩ := insn_some this
        have := (List.getElem?_eq_some_iff.1 e).1
        have := fit.len
        omega
    · have := (List.getElem?_eq_some_iff.1 hd).1
      have := fit.many
      have := place_inj (by omega) (by rw [outside_eq]; omega) (pc.symm.trans pc')
      rw [outside_eq] at this
      omega
  -- one state is an outcome for all arguments and heaps
  have run : ∀ x : List W64 × Rest × Heap, Given W f c s x.1 x.2.1 x.2.2 →
      Machine.Reach (abi f calls).dec (outer W f calls keep) (fun t => Over W f t ∨ ∃ vs h',
        Returned (abi f calls) (f.hcall c) (x.2.1.of s1) (x.2.1.of t) ∧ h'.In x.2.1 t ∧
        vs.length = c.res.length ∧ Results t (vs.getD · 0#64) 0 c.res ∧
        c.post x.1 x.2.2 vs h' ∧ Clear W h') s1 := fun ⟨args, R, K⟩ g =>
    have ⟨al, ready⟩ := start g
    h al s1 args R K rfl ready ((args_same regs).2 g.args)
      (g.heap.congr rfl rfl rfl fun _ _ => rfl) ⟨g.pre, g.starts.loaded.clear g.heap.apart⟩
      g.starts.loaded fun k n e => (reg _ (by simp only [tableAt, back]; omega)).trans
        (g.starts.tables k n e)
  obtain ⟨args, R, K, g⟩ := ex
  have both := reach_all (D := (abi f calls).dec) (E := outer W f calls keep)
    (ι := List W64 × Rest × Heap) (I := fun x => Given W f c s x.1 x.2.1 x.2.2)
    (fun _ t _ p => ends t (p.imp id fun ⟨_, _, r, _⟩ => r.pc)) (fun t i hf => by
      obtain ⟨x, e, _⟩ := insn_some (fetch_insn hf)
      have := (List.getElem?_eq_some_iff.1 e).1
      have := fit.len
      show ¬ 2^32 ≤ (t.pc - (W.env f).base).toNat
      omega)
    (x := (args, R, K)) g (run _ g) run
  refine (follows (up := up) (Q := HOutcome W f c s up) fit lk ⟨fun t p => ?_, fun _ => .inl,
    fun q _ e => .inr (.inl ⟨q, e⟩), fun t v i p pc code m => ?_⟩ both).1 0 s
    ⟨by omega, ⟨fun r fr => ?_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · exact (p (args, R, K) g).imp id fun ⟨_, _, r, _⟩ => r.pc
  · have back : ∀ {q : Prop}, Over W f t ∨ q → q := fun o => o.resolve_left fun e => by
      have := place_inj (by rw [theEnd_eq]; omega) (by rw [theEnd_eq]; omega) (e.symm.trans pc)
      omega
    obtain ⟨_, _, ret, _⟩ := back (p (args, R, K) g)
    refine .inr (.inr ⟨⟨rfl, rfl, rfl, code, m.ctl.symm.trans ret.ctl⟩, fun args' R' K' g' => ?_⟩)
    obtain ⟨vs, h', ret, i', len, res, po, _⟩ := back (p (args', R', K') g')
    refine ⟨vs, h', fun a ra o => ?_, i'.congr m.rd.symm m.wr.symm m.live.symm
      fun _ _ => by rw [m.mem], len, results_same (fun p hp => ?_) res, po⟩
    · rw [← m.mem]
      refine ret.mem a ra ?_
      show a < (s1.reg localEnd).toNat - f.size ∨ (s1.reg localEnd).toNat ≤ a
      rw [hsp]
      exact o
    · obtain ⟨i, lt, e⟩ := isRet_slot (fit.res p hp)
      refine (m.reg _ ?_).symm
      rw [e]
      simp only [free, Bool.and_eq_true, Bool.not_eq_true', beq_ne, retSlot, AsIf.GPU.PTX64.back,
        goBack]
      omega
  · exact reg r (Ne.symm (beq_ne.1 (free_ne fr).1))
  · rfl
  · exact g.starts.loaded.past g.heap fun _ _ => rfl

/-- The contract of `f` with a heap, from the contract of its program. -/
theorem hfulfils {W : World} {f : Func} {c : HSpec} {calls : List HCallee} {keep : List Nat}
    {rom : Chunk} {align : Nat} (fit : f.hfits c calls keep rom.size = true)
    (lk : HLinked W calls) (hr : Rom W f rom align)
    (h : (W.env f).base.toNat % align = 0 → Transforms (abi f calls)
      [⟨f.code.length, 0, 0⟩, rom] (outer W f calls keep) (Over W f)
      ((W.env f).base + BitVec.ofNat 64 0) (f.hcall c) (fun args h => c.pre args h ∧ Clear W h)
      (fun args h vs h' => c.post args h vs h' ∧ Clear W h')) :
    HFulfils W f c :=
  hfulfils_from fit lk hr fun al s args R K pc ready ha i hp _ _ => h al s args R K pc ready ha i hp

/-! ### Functions without a heap -/

/-- The contract of a function that gives the heap back, for callers without one. -/
theorem HFulfils.plain {W : World} {f : Func} {c : Spec} (h : HFulfils W f c.heap) :
    Fulfils W f c := by
  intro s up st ⟨args, ha, hp⟩
  have given : ∀ {args : List W64}, Args s c.args args → c.pre args →
      Given W f c.heap s args ⟨s.rd, s.wr, s.live⟩ .empty := fun ha hp => ⟨st, ha, .empty s, hp⟩
  refine (h s up ⟨args, _, _, given ha hp⟩).trans fun t o => .done (o.imp id (.imp id ?_))
  rintro ⟨r, made⟩
  obtain ⟨_, _, mem, i, _, _, _, rfl⟩ := made _ _ _ (given ha hp)
  have ⟨rd, wr, live⟩ := i.of_empty
  refine ⟨⟨r.f, r.up, r.stop, r.ret, mem, rd, wr, live, r.ctl⟩, fun args' ha' hp' => ?_⟩
  obtain ⟨_, _, _, _, _, res, rfl, _⟩ := made _ _ _ (given ha' hp')
  exact res.congr fun i _ lt => outcomes_getD (c := f.call c) (f := c.f) (by
    show i < c.res.length; omega)

/-- A function without a heap leaves every heap as it is. -/
theorem Fulfils.heap {W : World} {f : Func} {c : Spec} (h : Fulfils W f c) :
    HFulfils W f c.heap := by
  intro s up ⟨args, R, K, g⟩
  have start : Starts W f s := by
    have st := g.starts
    have i := g.heap
    refine ⟨st.loaded.past i fun _ _ => rfl, st.tables, st.room, st.align,
      fun a l u => i.wr_rest (st.own a l u), fun a w => ?_⟩
    rw [i.wr, Bool.or_eq_true] at w
    exact w.elim (fun w => i.rd_rest (st.sub a w)) fun w => i.rd_heap (K.sub a w)
  refine (h s up start ⟨args, g.args, g.pre⟩).trans fun t o => .done (o.imp id (.imp id ?_))
  rintro ⟨e, res⟩
  refine ⟨⟨e.f, e.up, e.stop, e.ret, e.ctl⟩, fun args R K g => ⟨_, K,
    fun a r o => e.mem a (g.heap.rd_rest r) o, g.heap.congr e.rd e.wr e.live fun a r => ?_,
    outcomes_length (c := f.call c), (res args g.args g.pre).congr fun i _ lt =>
      (outcomes_getD (c := f.call c) (f := c.f)
        (Nat.lt_of_lt_of_eq lt (Nat.zero_add _))).symm, rfl, rfl⟩⟩
  -- the memory of the function in `.local` is in the rest
  refine e.mem a (g.heap.rd_heap r) (Decidable.byContradiction fun o => ?_)
  have own : R.wr a = true := g.starts.own a (by show (s.reg localEnd).toNat - _ ≤ a; omega)
    (by show a < (s.reg localEnd).toNat; omega)
  have own' : R.rd a = true := g.starts.sub a own
  rw [g.heap.apart a r] at own'
  cases own'

/-- The contract of `f`, from the contract of its program. -/
theorem fulfils {W : World} {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat}
    {rom : Chunk} {align : Nat} (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls)
    (hr : Rom W f rom align)
    (h : (W.env f).base.toNat % align = 0 → Implements (abi f (calls.map Callee.heap))
      [⟨f.code.length, 0, 0⟩, rom] (outer W f (calls.map Callee.heap) keep) (Over W f) 0
      (f.call c) c.pre c.f) :
    Fulfils W f c := by
  refine (hfulfils (c := c.heap) fit lk hr fun al s args R K pc ready ha i hp => ?_).plain
  refine ((h al).transforms s args R K pc ready ha i hp.1).mono fun t => Or.imp id ?_
  rintro ⟨vs, K', r, i', len, res, rfl, rfl⟩
  exact ⟨_, K', r, i', len, res, ⟨rfl, rfl⟩, hp.2⟩

theorem heap_at {calls : List Callee} (k : Nat) (d : Callee) (h : calls[k]? = some d) :
    (calls.map Callee.heap)[k]? = some d.heap := by
  rw [List.getElem?_map, h]; rfl

theorem Func.fits_iff {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat} {n : Nat}
    (h : f.fits c calls keep n = true) : Fits f c.heap (calls.map Callee.heap) keep n :=
  f.hfits_iff h

theorem linked {W : World} {f : Func} {calls : List Callee} {keep : List Nat} {P : List Chunk}
    (many : (calls.map Callee.heap).length < 2^32) :
    ∀ x ∈ callees keep 0 calls, Implements (abi f (calls.map Callee.heap)) P
      (outer W f (calls.map Callee.heap) keep) (Over W f) x.call.id x.call x.pre x.f :=
  linked_plain many heap_at

/-- The end of a proof about a function: from the two theorems of `lift_program`, the contracts of
the functions that it calls, and a proof of the statement that `ptx_goal` opens. -/
theorem fulfils_of {W : World} {f : Func} {c : Spec} {calls : List Callee} {keep : List Nat}
    {rom : Chunk} {align depth fuel : Nat} {loose : List (Nat × Nat)} {p : Prog}
    (hp : (f.cfg calls keep rom (fun _ => none) depth (f.call c) loose).prog c.args fuel = p)
    (hc : (f.cfg calls keep rom (fun _ => none) depth (f.call c) loose).checks (f.call c) p = true)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (h : ∀ (base : W64) (mem : Mem) (rd wr : Nat → Bool) (ctl : W64) (regs : Defs) (ret : W64)
      (args : List W64), base.toNat % align = 0 → args.length = c.args.length → c.pre args →
      p.wp ⟨base, mem, rd, wr, ctl, rom, (callees keep 0 calls).fn, (callees keep 0 calls).need⟩
        (Good base (f.call c) c.f args) (Defs.start regs ret (f.call c).args args)) :
    Fulfils W f c := by
  refine fulfils fit lk hr fun al => ?_
  refine implements_at (C := f.cfg calls keep rom (fun _ => none) depth (f.call c) loose) hp hc
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (Callees.calls (linked (f.fits_iff fit).many)) ?_
  rintro ⟨base, mem, rd, wr, ctl, _, _, _⟩ args regs ret hb rfl rfl rfl hl hpre
  exact h base mem rd wr ctl regs ret args (by rw [show base = _ from hb]; exact al) hl hpre

/-- The same for a function with loops, as `implements_cut_at`. -/
theorem fulfils_cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {W : World} {f : Func}
    {c : Spec} {calls : List Callee} {keep : List Nat} {rom : Chunk} {align depth fuel : Nat}
    {loose : List (Nat × Nat)} {H : Heads} {p : Prog} {q : Nat → Prog}
    (I : List W64 → Nat → List W64 → Prop) (μ : List W64 → Nat → List W64 → β)
    (hp : (f.cfg calls keep rom H.cut depth (f.call c) loose).prog c.args fuel = p)
    (hc : (f.cfg calls keep rom H.cut depth (f.call c) loose).fine (f.call c) = true)
    (hg : p.all (Exit.goes (f.cfg calls keep rom H.cut depth (f.call c) loose) H (f.call c)) = true)
    (hq : ∀ d ∈ H, run (f.cfg calls keep rom H.cut depth (f.call c) loose) fuel d.1
        (d.2.state (f.cfg calls keep rom H.cut depth (f.call c) loose)) = q d.1 ∧
      (q d.1).all (Exit.goes (f.cfg calls keep rom H.cut depth (f.call c) loose) H (f.call c)) =
        true)
    (fit : f.fits c calls keep rom.size = true) (lk : Linked W calls) (hr : Rom W f rom align)
    (start : ∀ X args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      args.length = c.args.length → c.pre args →
      p.wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c) loose) H X.base (f.call c) c.f args
        (I args)) (Defs.start regs ret c.args args))
    (step : ∀ X args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.fn = (callees keep 0 calls).fn → X.pre = (callees keep 0 calls).need →
      args.length = c.args.length → c.pre args → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args d.1 vs → (q d.1).wp X (Meets (f.cfg calls keep rom H.cut depth (f.call c) loose) H
        X.base (f.call c) c.f args fun off us => I args off us ∧ lt (μ args off us) (μ args d.1 vs))
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    Fulfils W f c :=
  fulfils fit lk hr fun al =>
    implements_cut_at (C := f.cfg calls keep rom H.cut depth (f.call c) loose) wf I μ hp hc hg hq
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (Callees.calls (linked (f.fits_iff fit).many))
      (fun X args regs ret hb => start X args regs ret (by rw [show X.base = _ from hb]; exact al))
      fun X args regs ret hb => step X args regs ret (by rw [show X.base = _ from hb]; exact al)

/-! ### Functions with a heap -/

theorem kinds_true {keep : List Nat} {calls : List Callee} {hs : List HCallee} {n : Nat} :
    HeapCalls.kinds (callees keep 0 calls) (hcallees keep n hs) = true := by
  rw [HeapCalls.kinds, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases callees_mem hx with ⟨_, d, _, rfl⟩ | e
    · rfl
    · rw [e]; rfl
  · obtain ⟨_, d, _, rfl⟩ := hcallees_mem hx
    rfl

/-- The end of a proof about a function with a heap, as `X64.hfn_cut`. The functions `calls` that it
calls have no heap, and the functions `hs` have one. -/
theorem hfulfils_cut {β : Type} {lt : β → β → Prop} (wf : WellFounded lt) {W : World} {f : Func}
    {c : HSpec} {calls : List Callee} {hs : List HCallee} {keep : List Nat} {rom : Chunk}
    {align depth fuel : Nat} {loose : List (Nat × Nat)} {H : Heads} {p : Prog} {q : Nat → Prog}
    (I : List W64 → Heap → Nat → List W64 → Heap → Prop)
    (μ : List W64 → Heap → Nat → List W64 → Heap → β)
    (hp : (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose).prog c.args fuel = p)
    (hc : ((f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose).shape (f.hcall c) &&
      p.all (Exit.goes (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) H
        (f.hcall c))) = true)
    (hq : ∀ d ∈ H, run (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) fuel d.1
        (d.2.state (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose)) = q d.1 ∧
      (q d.1).all (Exit.goes (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) H
        (f.hcall c)) = true)
    (fit : f.hfits c (calls.map Callee.heap ++ hs) keep rom.size = true) (lk : Linked W calls)
    (lh : HLinked W hs) (hr : Rom W f rom align)
    (start : ∀ X K args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.specs = HeapCalls.specs (callees keep 0 calls) (hcallees keep calls.length hs) →
      args.length = c.args.length → c.pre args K →
      p.wpH X (MeetsH (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) H X.base (f.hcall c)
        (c.post args K) (I args K)) K (Defs.start regs ret c.args args))
    (step : ∀ X K₀ K args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.specs = HeapCalls.specs (callees keep 0 calls) (hcallees keep calls.length hs) →
      args.length = c.args.length → c.pre args K₀ → ∀ d ∈ H, ∀ vs, vs.length = d.2.size →
      I args K₀ d.1 vs K →
      (q d.1).wpH X (MeetsH (f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) H X.base
        (f.hcall c) (c.post args K₀) fun off us K' => I args K₀ off us K' ∧
          lt (μ args K₀ off us K') (μ args K₀ d.1 vs K)) K
        ((Defs.start regs ret c.args args).loop 128 vs)) :
    HFulfils W f c := by
  have many := (f.hfits_iff fit).many
  refine hfulfils fit (fun d hd => ?_) hr fun al => ?_
  · exact (List.mem_append.1 hd).elim (lk d) (lh d)
  refine cut_clear (C := f.hcfg calls hs keep rom H.cut depth (f.hcall c) loose) wf I μ hp hc hq
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl kinds_true
    (linked_plain many fun k d hd => ?_) (linked_heap many fun i d hd => ?_)
    (fun X K args regs ret hb => start X K args regs ret
      (by rw [show X.base = _ from hb]; exact al))
    fun X K₀ K args regs ret hb => step X K₀ K args regs ret
      (by rw [show X.base = _ from hb]; exact al)
  · rw [List.getElem?_append_left (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hd).1)]
    exact heap_at k d hd
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      Nat.add_sub_cancel_left, hd]

/-- A function with a heap and without a loop. -/
theorem hfulfils_line {W : World} {f : Func} {c : HSpec} {calls : List Callee}
    {hs : List HCallee} {keep : List Nat} {rom : Chunk} {align depth fuel : Nat}
    {loose : List (Nat × Nat)} {p : Prog}
    (hp : (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose).prog c.args fuel = p)
    (hc : ((f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose).shape (f.hcall c) &&
      p.all (Exit.goes (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose) []
        (f.hcall c))) = true)
    (fit : f.hfits c (calls.map Callee.heap ++ hs) keep rom.size = true) (lk : Linked W calls)
    (lh : HLinked W hs) (hr : Rom W f rom align)
    (h : ∀ X K args regs ret, X.base.toNat % align = 0 → X.rom = rom →
      X.specs = HeapCalls.specs (callees keep 0 calls) (hcallees keep calls.length hs) →
      args.length = c.args.length → c.pre args K →
      p.wpH X (MeetsH (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose) [] X.base
        (f.hcall c) (c.post args K) fun _ _ _ => False) K (Defs.start regs ret c.args args)) :
    HFulfils W f c :=
  hfulfils_cut (H := []) (q := fun _ => .quit) Nat.lt_wfRel.wf (fun _ _ _ _ _ => False)
    (fun _ _ _ _ _ => 0) hp hc (fun _ m => nomatch m) fit lk lh hr h
    fun _ _ _ _ _ _ _ _ _ _ _ _ m => nomatch m

end

end AsIf.GPU.PTX64
