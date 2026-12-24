import AsIf.GPU.PTX64.HeapCall
import AsIf.GPU.PTX64.Math64.Add
import AsIf.GPU.PTX64.Math64.Copy
import AsIf.GPU.PTX64.Math64.DivLimb
import AsIf.GPU.PTX64.Math64.Free
import AsIf.GPU.PTX64.Math64.Limbs
import AsIf.GPU.PTX64.Math64.MulLimb
import AsIf.GPU.PTX64.Math64.Part
import AsIf.GPU.PTX64.Math64.Sub
import AsIf.GPU.PTX64.Math64.Whole
import AsIf.Machine.ArithTable
import AsIf.Machine.Math64.ExpLimbs

/-!
The PTX texts of `asif_m64_ln_two_sum`, `asif_m64_ln_two` and `asif_m64_ln_split`.

`asif_m64_ln_two` gives the address of the table `ASIF_M64_LN2` to `asif_m64_part`, but the contract
`Part` is about arrays in the heap, and tables are not in it. `part_from` is a second contract of
`asif_m64_part`, for an array that is this table. It follows from the first one: no step of a
program depends on the list `World.tables`, so `asif_m64_part` does the same in the world without
tables, where the bytes of the table can count as an array of the heap that nobody may write.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Machine AsIf.Machine.Sym AsIf.Machine.HeapCalls

set_option maxRecDepth 100000

namespace FromTable

/-- The same module, but the contracts know nothing of its tables. -/
def bare (W : World) : World := { W with tables := [] }

theorem step_bare {W : World} {t u : Thread} : Step (bare W) t u ↔ Step W t u := by
  constructor <;> intro h <;> cases h with
  | op a b => exact .op a b
  | label a => exact .label a
  | jump a => exact .jump a
  | branch a => exact .branch a
  | call a b c d e f =>
    exact .call a b c d e ⟨f.args, f.local', f.tables, f.mem, f.rd, f.wr, f.live, f.ctl, f.tick⟩
  | full a b c d => exact .full a b c d
  | sys a b c d => exact .sys a b c d
  | sysFull a b c d => exact .sysFull a b c d
  | ret a b => exact .ret a b
  | exit a => exact .exit a
  | trap a => exact .trap a

theorem reach_bare {W : World} {P Q : Thread → Prop} (m : ∀ t, P t → Q t) {t : Thread}
    (h : Reach (bare W) P t) : Reach W Q t := by
  induction h with
  | done p => exact .done (m _ p)
  | step e _ ih =>
    exact .step (e.imp fun _ => step_bare.1) fun u s => ih u (step_bare.2 s)

/-- Byte `i` of a table. -/
def byte (t : Table) (i : Nat) : Byte := BitVec.ofNat 8 (t.data / 256^i)

/-- The heap and the table `t` at `b`, which nobody may write. -/
def lend (t : Table) (b : Nat) (h : Heap) : Heap where
  mem := fun a => cond (span b t.size a) (byte t (a-b)) (h.mem a)
  rd := fun a => span b t.size a || h.rd a
  wr := h.wr
  live := h.live
  out := fun a e => by
    rw [Bool.or_eq_false_iff] at e
    rw [e.1]
    exact h.out a e.2
  sub := fun a e => by rw [h.sub a e, Bool.or_true]

/-- The rest of the memory without the table. -/
def without (t : Table) (b : Nat) (R : Rest) : Rest :=
  { R with rd := fun a => R.rd a && !span b t.size a }

/-- The table `t` is at `b` in the rest of the memory, and nobody may write it. -/
structure Lies (t : Table) (b : Nat) (R : Rest) (s : State) : Prop where
  rd : ∀ a, span b t.size a = true → R.rd a = true
  wr : ∀ a, span b t.size a = true → R.wr a = false
  mem : ∀ a, span b t.size a = true → s.mem a = byte t (a-b)

theorem lies {W : World} {t : Table} {R : Rest} {s : State} (l : W.Loaded (R.of s))
    (m : t ∈ W.tables) : Lies t (W.addr t.name).toNat R s := by
  have ⟨_, _, bytes⟩ := l t m
  have at' (a : Nat) (i : span (W.addr t.name).toNat t.size a = true) :
      a - (W.addr t.name).toNat < t.size ∧
        (W.addr t.name).toNat + (a - (W.addr t.name).toNat) = a := by
    rw [span_iff] at i; omega
  refine ⟨fun a i => ?_, fun a i => ?_, fun a i => ?_⟩ <;>
    have ⟨lt, e⟩ := at' a i <;> have ⟨r, w, b⟩ := bytes _ lt <;> rw [e] at r w b
  · exact r
  · exact w
  · refine BitVec.eq_of_toNat_eq ?_
    rw [show s.mem a = (R.of s).mem a from rfl, b, byte, BitVec.toNat_ofNat]

section
variable {t : Table} {b : Nat} {R : Rest} {s u : State} {h K : Heap}

/-- The heap does not meet the table. -/
theorem Lies.not (l : Lies t b R s) (i : h.In R u) {a : Nat} (e : h.rd a = true) :
    span b t.size a = false := by
  cases x : span b t.size a with
  | false => rfl
  | true =>
    have r := l.rd a x
    rw [i.apart a e] at r
    cases r

theorem lend_in (l : Lies t b R s) (i : h.In R s) : (lend t b h).In (without t b R) s where
  mem a e := by
    show _ = cond _ _ _
    cases x : span b t.size a with
    | true => exact l.mem a x
    | false =>
      have e : (span b t.size a || h.rd a) = true := e
      rw [x] at e
      exact i.mem a e
  rd a := by
    show _ = (R.rd a && !span b t.size a || (span b t.size a || h.rd a))
    rw [i.rd]
    cases x : span b t.size a with
    | true => rw [l.rd a x]; rfl
    | false => simp
  wr := i.wr
  live := i.live
  apart a e := by
    show (R.rd a && !span b t.size a) = false
    cases x : span b t.size a with
    | true => exact Bool.and_false _
    | false =>
      have e : (span b t.size a || h.rd a) = true := e
      rw [x] at e
      rw [i.apart a e]
      rfl
  old := i.old

/-- After a function that has changed only the heap, the table is back in the rest. -/
theorem lend_out (l : Lies t b R s) (i : (lend t b K).In (without t b R) u)
    (ap : ∀ a, K.rd a = true → R.rd a = false) : K.In R u where
  mem a e := by
    have x : span b t.size a = false := by
      cases x : span b t.size a with
      | false => rfl
      | true =>
        have r := l.rd a x
        rw [ap a e] at r
        cases r
    have m := i.mem a (show (span b t.size a || K.rd a) = true by rw [e, Bool.or_true])
    rw [m]
    show cond _ _ _ = _
    rw [x]
    rfl
  rd a := by
    rw [i.rd]
    show (R.rd a && !span b t.size a || (span b t.size a || K.rd a)) = _
    cases x : span b t.size a with
    | true => rw [l.rd a x]; rfl
    | false => simp
  wr := i.wr
  live := i.live
  apart := ap
  old := i.old

/-- The words of the table. -/
theorem lend_words {L : List W64} {n m : Nat} (f : Flat t.chunk 0 n L) (room : b + 8*n ≤ 2^64)
    (size : t.size = 8*n) (le : m ≤ n) {i : Nat} (lt : i < m) :
    nth ((lend t b h).words 8 b m) i = nth L i := by
  have ⟨g, _⟩ := f.word (i := i) (p := BitVec.ofNat 64 (8*i)) (by omega) (by
    rw [BitVec.toNat_ofNat]
    omega)
  show List.getD _ _ _ = List.getD _ _ _
  rw [show (default : W64) = 0#64 from rfl, Heap.words_getD lt, ← g, Chunk.get]
  refine congrArg _ (Mem.read_eq fun j hj => ?_)
  show (cond (span b t.size (b + 8*i + j)) (byte t (b + 8*i + j - b)) _).toNat = _
  rw [span_iff.2 (by omega), Bool.cond_true, byte, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show b + 8*i + j - b = 8*i + j by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  show _ = t.data / 256^(8*i % 2^64 - 0) / 256^j % 256
  rw [Nat.sub_zero, Nat.mod_eq_of_lt (show 8*i < 2^64 by omega)]

end

/-- The contract `c` with other conditions. -/
abbrev other (c : HSpec) (pre : List W64 → Heap → Prop)
    (post : List W64 → Heap → List W64 → Heap → Prop) : HSpec := ⟨c.args, c.res, pre, post, c.quits⟩

/-- `asif_m64_part` for the array `L` of `m` limbs in the table at `b`. -/
def spec (b : W64) (L : List W64) (m : Nat) : HSpec := other HSpecs.asif_m64_part
  (fun args h => match args with
    | [r, a, low, n] => a = b ∧ h.Array 8 r.toNat n.toNat true ∧ r.toNat % 8 = 0 ∧ 0 < n.toNat ∧
        low.toNat + n.toNat ≤ m
    | _ => False)
  fun args h vs h' => match args with
    | [r, _, low, n] => vs = [] ∧ h' = h.fill 8 r.toNat
        (asif_m64_part (h.words 8 r.toNat n.toNat) L low.toNat n.toNat)
    | _ => False

/-- The arguments of the two contracts of `asif_m64_part` at the same call. -/
theorem given {W : World} {t : Table} {L : List W64} {m : Nat} (tm : t ∈ W.tables)
    (al : t.align = 8) (size : t.size = 8*m) {s : State} {r a low n : W64} {R : Rest} {h : Heap}
    (g : Given W Lib.asif_m64_part (spec (W.addr t.name) L m) s [r, a, low, n] R h) :
    Given (bare W) Lib.asif_m64_part HSpecs.asif_m64_part s [r, a, low, n]
      (without t (W.addr t.name).toNat R) (lend t (W.addr t.name).toNat h) := by
  have l := lies g.starts.loaded tm
  have ⟨al', room, _⟩ := g.starts.loaded t tm
  obtain ⟨e, ar, r8, n0, le⟩ := g.pre
  subst e
  rw [size] at room
  refine ⟨⟨fun _ h => (nomatch h), g.starts.tables, g.starts.room, g.starts.align, g.starts.own,
    fun a w => ?_⟩, g.args, lend_in l g.heap, ⟨⟨ar.1, fun a i => ar.2 a i⟩,
    ⟨by omega, fun a i => ?_⟩, ?_⟩, r8, ?_, trivial⟩
  · show (R.rd a && !span _ t.size a) = true
    rw [show R.rd a = true from g.starts.sub a w, Bool.true_and]
    cases x : span (W.addr t.name).toNat t.size a with
    | false => rfl
    | true => have := l.wr a x; rw [show R.wr a = true from w] at this; cases this
  · show (span _ t.size a || h.rd a) = true
    rw [span_iff.2 (by rw [span_iff] at i; omega), Bool.true_or]
  · -- both arrays have a first and a last byte, and no byte is in both
    have no (a : Nat) (i : span r.toNat (8*n.toNat) a = true) :
        ¬ ((W.addr t.name).toNat ≤ a ∧ a < (W.addr t.name).toNat + t.size) := fun x => by
      have := l.not g.heap (h.sub a (ar.2 a i))
      rw [span_iff.2 x] at this
      cases this
    have first := no r.toNat (span_iff.2 (by omega))
    have base := fun x => no (W.addr t.name).toNat (span_iff.2 x)
    unfold Apart
    omega
  · rw [← al]
    exact al'

/-- **`asif_m64_part` copies limbs of a table.** -/
theorem part_from {W : World} {t : Table} {L : List W64} {m : Nat} (tm : t ∈ W.tables)
    (al : t.align = 8) (size : t.size = 8*m) (flat : Flat t.chunk 0 m L) :
    HFulfils W Lib.asif_m64_part (spec (W.addr t.name) L m) := by
  intro s up ⟨args, R, h, g⟩
  match args, g.pre with
  | [r, a, low, n], _ => ?_
  refine reach_bare (fun u o => ?_) (part (W := bare W) s up ⟨_, _, _, given tm al size g⟩)
  refine o.imp id (Or.imp id fun ⟨at', made⟩ => ⟨⟨at'.f, at'.up, at'.stop, at'.ret, at'.ctl⟩, ?_⟩)
  intro args R h g
  match args, g.pre with
  | [r, a, low, n], ⟨e, ar, _, _, le⟩ => ?_
  subst e
  have l := lies g.starts.loaded tm
  have ⟨_, room, _⟩ := g.starts.loaded t tm
  rw [size] at room
  obtain ⟨vs, h', same, i, len, res, rfl, rfl⟩ := made _ _ _ (given tm al size g)
  -- the array of the caller is the same in both heaps
  have out (a : Nat) (w : h.wr a = true) : span (W.addr t.name).toNat t.size a = false :=
    l.not g.heap (h.sub a w)
  have w1 : (lend t (W.addr t.name).toNat h).words 8 r.toNat n.toNat =
      h.words 8 r.toNat n.toNat := Heap.words_congr fun a i => by
    show cond _ _ _ = _
    rw [out a (ar.2 a i)]
    rfl
  have w2 : asif_m64_part (h.words 8 r.toNat n.toNat)
      ((lend t (W.addr t.name).toNat h).words 8 (W.addr t.name).toNat (low.toNat + n.toNat))
      low.toNat n.toNat = asif_m64_part (h.words 8 r.toNat n.toNat) L low.toNat n.toNat :=
    (loop_congr (P := fun _ => True) trivial
      (fun j lt _ _ => ⟨by
        dsimp only
        rw [lend_words flat room size le (by omega)], trivial⟩) _
      (Nat.le_refl _)).1
  have heap : (lend t (W.addr t.name).toNat h).fill 8 r.toNat
      (asif_m64_part (h.words 8 r.toNat n.toNat) L low.toNat n.toNat) =
      lend t (W.addr t.name).toNat (h.fill 8 r.toNat
        (asif_m64_part (h.words 8 r.toNat n.toNat) L low.toNat n.toNat)) := by
    refine Heap.ext (fun a => ?_) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
    show cond (h.wr a && _) _ (cond _ _ _) = cond _ _ (cond (h.wr a && _) _ _)
    cases w : h.wr a with
    | false => rfl
    | true => rw [out a w]; rfl
  rw [w1, w2, heap] at i
  refine ⟨[], _, fun a rd far => ?_, lend_out l i fun a e => g.heap.apart a e, len, res, rfl, rfl⟩
  cases x : span (W.addr t.name).toNat t.size a with
  | false =>
    refine same a ?_ far
    show (R.rd a && !span _ t.size a) = true
    rw [rd, x]
    rfl
  | true =>
    rw [l.mem a x, i.mem a (show (span _ t.size a || _) = true by rw [x, Bool.true_or])]
    show cond (span _ t.size a) _ _ = _
    rw [x]
    rfl

/-! ### A callee with another contract

The program of a function does not depend on what the contracts of its callees say, only on their
registers. -/

section
variable {f : Func} {n : Nat} {ps : List Nat} {o : Nat} {c : HSpec} {d : HCallee} {keep : List Nat}
  {pre : List W64 → Heap → Prop} {post : List W64 → Heap → List W64 → Heap → Prop}

theorem cfg_other {rom : Chunk} {cut : Nat → Option (List Nat)} {depth : Nat} {call : Call}
    {loose : List (Nat × Nat)} :
    f.hcfg [] [⟨n, ps, o, other c pre post⟩, d] keep rom cut depth call loose =
      f.hcfg [] [⟨n, ps, o, c⟩, d] keep rom cut depth call loose := by
  have i : f.insn [⟨n, ps, o, other c pre post⟩, d] = f.insn [⟨n, ps, o, c⟩, d] := by
    funext i
    unfold Func.insn
    cases f.code[i]? with
    | none => rfl
    | some s => cases s <;> rfl
  have g : HeapCalls.calls (callees keep 0 []) (hcallees keep 0 [⟨n, ps, o, other c pre post⟩, d]) =
      HeapCalls.calls (callees keep 0 []) (hcallees keep 0 [⟨n, ps, o, c⟩, d]) := by
    funext off
    unfold HeapCalls.calls
    dsimp only [hcallees, HCallees.look, HCallee.call]
    cases Nat.beq (outside 0) off <;> rfl
  let mk (ins : Nat → Option Insn) (calls : Nat → Option Call) : Cfg :=
    { f.hcfg [] [⟨n, ps, o, c⟩, d] keep rom cut depth call loose with
      dec := fun _ i => ins i
      calls := calls
      text := some ⟨ins, fun _ _ => rfl⟩ }
  exact show mk (f.insn [⟨n, ps, o, other c pre post⟩, d]) (HeapCalls.calls (callees keep 0 [])
    (hcallees keep 0 [⟨n, ps, o, other c pre post⟩, d])) = mk _ _ from congr (congrArg mk i) g

theorem fits_other {b : HSpec} {size : Nat} :
    f.hfits b [⟨n, ps, o, other c pre post⟩, d] keep size =
      f.hfits b [⟨n, ps, o, c⟩, d] keep size := by
  have i : Stmt.fits [⟨n, ps, o, other c pre post⟩, d] = Stmt.fits [⟨n, ps, o, c⟩, d] := by
    funext q s
    cases s <;> try rfl
    rename_i g _ _
    dsimp only [Stmt.fits, position]
    cases Nat.beq g n with
    | true => rfl
    | false => cases Nat.beq g d.name <;> rfl
  unfold Func.hfits
  rw [i]
  rfl

end

/-- `hfulfils_line`, where the place of the first table of the function is known. -/
theorem line_at {W : World} {f : Func} {c : HSpec} {calls : List Callee}
    {hs : List HCallee} {keep : List Nat} {rom : Chunk} {align depth fuel : Nat}
    {loose : List (Nat × Nat)} {p : Prog}
    (hp : (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose).prog c.args fuel = p)
    (hc : ((f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose).shape (f.hcall c) &&
      p.all (Exit.goes (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose) []
        (f.hcall c))) = true)
    (fit : f.hfits c (calls.map Callee.heap ++ hs) keep rom.size = true) (lk : Linked W calls)
    (lh : HLinked W hs) (hr : Rom W f rom align)
    (h : ∀ X K args regs ret, X.base = (W.env f).base → X.rom = rom →
      X.specs = HeapCalls.specs (callees keep 0 calls) (hcallees keep calls.length hs) →
      args.length = c.args.length → c.pre args K →
      p.wpH X (MeetsH (f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose) [] X.base
        (f.hcall c) (c.post args K) fun _ _ _ => False) K (Defs.start regs ret c.args args)) :
    HFulfils W f c := by
  have many := (f.hfits_iff fit).many
  refine hfulfils fit (fun d hd => ?_) hr fun _ => ?_
  · exact (List.mem_append.1 hd).elim (lk d) (lh d)
  refine cut_clear (C := f.hcfg calls hs keep rom (fun _ => none) depth (f.hcall c) loose) (H := [])
    (q := fun _ => .quit) Nat.lt_wfRel.wf (fun _ _ _ _ _ => False) (fun _ _ _ _ _ => 0) hp hc
    (fun _ m => nomatch m) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl
    kinds_true (linked_plain many fun k d hd => ?_) (linked_heap many fun i d hd => ?_) h
    fun _ _ _ _ _ _ _ _ _ _ _ _ m => nomatch m
  · rw [List.getElem?_append_left (by
      rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hd).1)]
    exact heap_at k d hd
  · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
      Nat.add_sub_cancel_left, hd]

end FromTable

/-- `ptx_call` for a function whose result, a carry, is not used. -/
macro "ptx_carry " e:ident v:ident " := " t:term : tactic => `(tactic| (
  refine call1 (S := ?S) $e rfl ?args ?ha ?hp ?ht ?hk
  case ha => simp only [List.map_cons, List.map_nil]; wp_defs; exact rfl
  case hp => eights
  case ht => exact $t
  clear $v
  intro u K' p
  have $v := p.2
  clear p
  blocks_list $v
  repeat wp_step))

/-! ### `asif_m64_ln_two_sum` -/

-- The own array, the divisor, and the number of terms to do.
ptx_heap_lift asif_m64_ln_two_sum [(0x13, {
    vars := [(140, .word, 64), (144, .word, 64), (148, .word, 64)]
    regs := [(64, .node 64), (132, .node 0), (136, .node 8), (475, .node 65)] })]

namespace LnTwoSum

open Progs.asif_m64_ln_two_sum Machine.LnTwoSum

abbrev spec : HSpec := HSpecs.asif_m64_ln_two_sum
abbrev call : Call := Lib.asif_m64_ln_two_sum.hcall spec

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [p, n], [t, d, c] => t.toNat % 8 = 0 ∧ Going h p n t c d K
  | _, _ => False

/-- The number of terms to do. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  (vs.getD 2 0).toNat

end LnTwoSum

/-- **The PTX text of `asif_m64_ln_two_sum` is right.** -/
theorem ln_two_sum {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_two_sum HSpecs.asif_m64_ln_two_sum := by
  ptx_heap_start asif_m64_ln_two_sum [limbs h y, free h y, whole, div_limb, mul_limb, add]
    LnTwoSum.Inv LnTwoSum.left
  · intro X K args regs ret _ _ e hl hp
    match args, hl with
    | [p, n], _ => ?_
    obtain ⟨⟨pa, hn⟩, p8, -⟩ := hp
    replace p8 : p.toNat % 8 = 0 := p8
    have v := (Blocks.start K).borrow pa hn.1 fun _ m => nomatch m
    generalize hQ : MeetsH _ _ _ _ _ _ = Q
    unfold Progs.asif_m64_ln_two_sum.first
    dsimp only [HSpecs.asif_m64_ln_two_sum, HSpec.on, Calls64.asif_m64_ln_two_sum, Spec.of]
    repeat wp_step
    heap_call e [⟨t0, t8, v⟩] := limbs_on v hn.1
    blocks_list v
    ptx_call e v := Whole.on v 0 rfl (by simp) hn.1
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
      wp_ends
      wp_prune
      wp_inline
      exact ⟨t8, Machine.LnTwoSum.Going.first hn ⟨t0, v⟩ rfl (DivLimb.pred _)⟩
  · intro X h K args regs ret _ _ e hl hp d' hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [p, n], _, [t, d, c], _ => ?_
    obtain ⟨⟨-, hn⟩, p8, -⟩ := hp
    replace p8 : p.toNat % 8 = 0 := p8
    obtain ⟨t8, g⟩ := inv
    obtain ⟨k, a, b, lt, hc, hd', d0, t0, len, s, v⟩ := g.found hn
    generalize hQ : MeetsH _ _ _ _ _ _ = Q
    show Progs.asif_m64_ln_two_sum.body1.wpH _ _ _ _
    unfold Progs.asif_m64_ln_two_sum.body1
    dsimp only [HSpecs.asif_m64_ln_two_sum, HSpec.on, Calls64.asif_m64_ln_two_sum, Spec.of]
    repeat wp_step
    ptx_call e v := Whole.on v 1 rfl (by own_len len) hn.1
    ptx_carry e v := DivLimb.on v 1 rfl (by own_len len) d0
    ptx_carry e v := DivLimb.on v 0 rfl (by own_len len) (d := 9#64) (by decide)
    ptx_carry e v := Add.on v 0 rfl (by own_len len) (v.source 1 rfl (by decide)
      (by own_len len))
    wp_branch
    all_goals rename_i z
    · have z : c - 1#64 = 0#64 := by
        wp_vals
        rw [DivLimb.pred] at z
        exact Limb.zero_iff.1 z
      have z := (Machine.LnTwoSum.next (h := h) (K := K) (p := p) (t := t) hn lt hc).1 z
      ptx_carry e v := MulLimb.on v 0 rfl (by own_len len)
      ptx_carry e v := DivLimb.on v 0 rfl (by own_len len) (d := 3#64) (by decide)
      ptx_call e v := Free.on v 1 rfl t0
      unfold Prog.wpH
      subst hQ
      subst hd'
      exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, Machine.LnTwoSum.Heaps.done hn z
        (congrArg (fun s => (Machine.LnTwoSum.step n.toNat k s).2) s) v⟩
    · subst hQ hd'
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      wp_ends
      wp_prune
      wp_inline
      rw [DivLimb.pred] at z ⊢
      have z := Limb.zero_ne.1 z
      rw [Machine.LnTwoSum.pred_two]
      exact ⟨⟨t8, (Machine.LnTwoSum.next hn lt hc).2 z (.succ s t0 v)⟩,
        Machine.LnTwoSum.less fun g => by rw [g] at hc; simp at hc; omega⟩

/-! ### `asif_m64_ln_two` -/

ptx_hlift asif_m64_ln_two

/-- `setp.gt.u64 n, 8`. -/
theorem LnTwo.gt_iff {n : W64} : (Bi.ult.eval 8#64 n == 0#64) = false ↔ 8 < n.toNat := by
  show (cond (BitVec.ult 8#64 n) 1#64 0#64 == 0#64) = false ↔ _
  rw [BitVec.ult, show (8#64 : W64).toNat = 8 from rfl]
  by_cases a : 8 < n.toNat <;> simp [a]

theorem LnTwo.start {n : W64} (le : n.toNat ≤ 8) : (8#64 - n).toNat = 8 - n.toNat := by
  rw [BitVec.toNat_sub, show (8#64 : W64).toNat = 8 from rfl]
  omega

theorem LnTwo.short {l : List W64} {n : Nat} (le : n ≤ 8) :
    asif_m64_part l ASIF_M64_LN2 (8 - n) n = asif_m64_ln_two l n := by
  unfold asif_m64_ln_two
  rw [Nat.ble_eq_true_of_le le]
  rfl

abbrev LnTwo.call : Call := Lib.asif_m64_ln_two.hcall HSpecs.asif_m64_ln_two

/-- The check of the program. -/
def LnTwo.Good (C : Cfg) : Prop :=
  (C.shape LnTwo.call && Progs.asif_m64_ln_two.prog.all (Exit.goes C [] LnTwo.call)) = true

theorem LnTwo.good : LnTwo.Good (Lib.asif_m64_ln_two.hcfg []
    [Lib.asif_m64_part.hcallee HSpecs.asif_m64_part,
      Lib.asif_m64_ln_two_sum.hcallee HSpecs.asif_m64_ln_two_sum] Lib.asif_m64_ln_two.keep
    Lib.ASIF_M64_LN2.chunk (fun _ => none) 10 LnTwo.call Lib.asif_m64_ln_two.loose) :=
  show (_ && _) = true by decide +kernel

/-- **The PTX text of `asif_m64_ln_two` is right.** -/
theorem ln_two {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_two HSpecs.asif_m64_ln_two := by
  have copy := FromTable.part_from (L := ASIF_M64_LN2) (m := 8)
    (h.tables _ Lib.ASIF_M64_LN2.mem) rfl rfl (by decide +kernel)
  have cfg := FromTable.cfg_other (f := Lib.asif_m64_ln_two) (n := Lib.asif_m64_part.name)
    (ps := Lib.asif_m64_part.params) (o := Lib.asif_m64_part.res) (c := HSpecs.asif_m64_part)
    (d := Lib.asif_m64_ln_two_sum.hcallee HSpecs.asif_m64_ln_two_sum)
    (keep := Lib.asif_m64_ln_two.keep) (rom := Lib.ASIF_M64_LN2.chunk) (cut := fun _ => none)
    (depth := 10) (call := LnTwo.call) (loose := Lib.asif_m64_ln_two.loose)
    (pre := (FromTable.spec (W.addr Lib.ASIF_M64_LN2.name) ASIF_M64_LN2 8).pre)
    (post := (FromTable.spec (W.addr Lib.ASIF_M64_LN2.name) ASIF_M64_LN2 8).post)
  refine FromTable.line_at (align := 8) (calls := []) (fuel := 2000)
    (hs := [Lib.asif_m64_part.hcallee
        (FromTable.spec (W.addr Lib.ASIF_M64_LN2.name) ASIF_M64_LN2 8),
      Lib.asif_m64_ln_two_sum.hcallee HSpecs.asif_m64_ln_two_sum])
    ((congrArg (fun C => Cfg.prog C _ 2000) cfg).trans Progs.asif_m64_ln_two.prog.eq)
    (show LnTwo.Good _ from cfg ▸ LnTwo.good)
    (FromTable.fits_other.trans (by decide +kernel)) .nil
    (h.hcall Lib.asif_m64_part.mem copy
      (h.hcall Lib.asif_m64_ln_two_sum.mem (ln_two_sum h y) .nil))
    (h.table Lib.ASIF_M64_LN2.mem rfl) ?_
  intro X K args regs ret base _ e hl hp
  match args, hl with
  | [p, n], _ => ?_
  obtain ⟨⟨pa, n0, n1⟩, p8, -⟩ := hp
  replace p8 : p.toNat % 8 = 0 := p8
  have v := (Blocks.start K).borrow pa n0 fun _ m => nomatch m
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ln_two.prog
  dsimp only [HSpecs.asif_m64_ln_two, HSpec.on, Calls64.asif_m64_ln_two, Spec.of]
  repeat wp_step
  wp_branch
  all_goals rename_i z
  · have gt : 8 < n.toNat := by
      wp_vals
      exact LnTwo.gt_iff.1 z
    ptx_call e v := Machine.LnTwoSum.on v 0 rfl (Heap.words_length ..) n0 n1
    unfold Prog.wpH
    subst hQ
    refine MeetsH.back rfl ⟨[], rfl, trivial, rfl, ?_⟩
    rw [Machine.LnTwo.long gt]
    exact v.back
  · have le : n.toNat ≤ 8 := by
      wp_vals
      exact Nat.le_of_not_lt fun g => by rw [LnTwo.gt_iff.2 g] at z; cases z
    clear z
    repeat wp_step
    refine Prog.call0 (S := fun K' => K' = K.fill 8 p.toNat (asif_m64_ln_two
      (K.words 8 p.toNat n.toNat) n.toNat)) e rfl [p, W.addr Lib.ASIF_M64_LN2.name, 8#64 - n, n] ?_
      ⟨⟨rfl, pa, p8, n0, ?_⟩, ?_⟩ ?_
    · simp only [List.map_cons, List.map_nil]
      wp_defs
      wp_inline
      rw [show X.base = W.addr Lib.ASIF_M64_LN2.name from base, BitVec.add_zero]
      rfl
    · rw [LnTwo.start le]
      omega
    · rintro K' ⟨-, rfl⟩
      rw [LnTwo.start le, LnTwo.short le]
    · rintro K' rfl
      unfold Prog.wpH
      subst hQ
      exact MeetsH.back rfl ⟨[], rfl, trivial, rfl, rfl⟩

/-! ### `asif_m64_ln_split` -/

ptx_hlift asif_m64_ln_split

/-- The bits as the PTX code computes them. -/
theorem LnSplit.ptx_bits (x : W64) :
    Bi.and.eval (Bi.shr.eval x 12#64) 4095#64 = Machine.LnSplit.bits x := rfl

/-- **The PTX text of `asif_m64_ln_split` is right.** -/
theorem ln_split {W : World} (h : HasMath64 W) (y : System W) :
    HFulfils W Lib.asif_m64_ln_split HSpecs.asif_m64_ln_split := by
  ptx_hstart asif_m64_ln_split [limbs h y, free h y, ln_two h y, copy, mul_limb, sub]
  intro X K args regs ret _ _ e hl hp
  match args, hl with
  | [r, n], _ => ?_
  obtain ⟨⟨ra, n0, n1⟩, r8, -⟩ := hp
  replace r8 : r.toNat % 8 = 0 := r8
  have v := (Blocks.start K).borrow ra n0 fun _ m => nomatch m
  have len : (K.words 8 r.toNat n.toNat).length = n.toNat := Heap.words_length ..
  generalize hQ : MeetsH _ _ _ _ _ _ = Q
  unfold Progs.asif_m64_ln_split.prog
  dsimp only [HSpecs.asif_m64_ln_split, HSpec.on, Calls64.asif_m64_ln_split, Spec.of]
  repeat wp_step
  heap_call e [⟨t0, t8, v⟩] := limbs_on v n0
  blocks_list v
  ptx_call e v := Copy.on v 1 rfl (by own_len len) (v.source 0 rfl (by decide) len)
  ptx_carry e v := MulLimb.on v 1 rfl (by own_len len)
  have rd := v.read (j := n.toNat - 1) 1 rfl (by
    rw [Defined.mul_limb_length, Defined.copy_length, Blocks.limbs_len]; omega)
  have room := (v.array _ (.tail _ (.head _))).room
  rw [Defined.mul_limb_length, Defined.copy_length, Blocks.limbs_len] at room
  ptx_gate (Whole.end8 t8 n)
  refine Prog.peek_at (_ + 8*(n.toNat - 1)) ?_ rd.1 fun x hx => ?_
  · wp_vals
    exact Machine.LnSplit.last_at room n0
  replace hx := hx.trans rd.2
  repeat wp_step
  ptx_call e v := Machine.LnTwo.on v 1 rfl (by own_len len) n0 n1
  ptx_carry e v := MulLimb.on v 1 rfl (by own_len len)
  ptx_carry e v := Sub.on v 0 rfl len (v.source 1 rfl (by decide) (by own_len len))
  ptx_call e v := Free.on v 1 rfl t0
  unfold Prog.wpH
  subst hQ
  refine MeetsH.back rfl ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_⟩
  · wp_vals
    rw [LnSplit.ptx_bits]
    exact Nat.lt_trans (Machine.LnSplit.bits_lt _) (by decide)
  · wp_vals
    rw [LnSplit.ptx_bits] at v ⊢
    exact ⟨congrArg (fun q => [q]) (Machine.LnSplit.up_bits _).symm, v.back⟩

end AsIf.GPU.PTX64.Machine64
