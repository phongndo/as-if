import AsIf.GPU.PTX64.Math64.AtanSide
import AsIf.GPU.PTX64.Specs
import AsIf.Machine.Loop
import AsIf.Machine.Math64.LimbSteps

/-!
The PTX text of `asif_m64_atan2_above` and `asif_m64_atanpi_above`. They return the result of the
Lean definition for enough steps, or the thread stops: without memory, or from `2^54` limbs on.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Math64 AsIf.Math64.TrigSide AsIf.Math64.AtanSide AsIf.Machine AsIf.Machine.Sym

theorem Atan2Side.on {K : Heap} {b kb a ka i ym yk kb1 ka1 i1 yk1 n : W64}
    (n0 : 0 < n.toNat) (n1 : n.toNat < 2^55)
    (ekb : lo kb1 = lo kb) (eka : lo ka1 = lo ka) (ei : lo i1 = lo i) (eyk : lo yk1 = lo yk) :
    Machine.Atan2Side.pre [b, kb1, a, ka1, i1, ym, yk1, n] K ∧
      ∀ r K', Machine.Atan2Side.post [b, kb1, a, ka1, i1, ym, yk1, n] K [r] K' →
        r = up (asif_m64_atan2_side b (lo kb) a (lo ka) (lo i) ym (lo yk) n.toNat) ∧ K' = K :=
  ⟨⟨n0, Nat.lt_trans n1 (by decide)⟩, fun _ _ p => by
    have q := (List.cons.inj p.1).1
    rw [ekb, eka, ei, eyk] at q
    exact ⟨q, p.2⟩⟩

theorem AtanpiSide.on {K : Heap} {b kb a ka ym yk kb1 ka1 yk1 n : W64}
    (n0 : 0 < n.toNat) (n1 : n.toNat < 2^55)
    (ekb : lo kb1 = lo kb) (eka : lo ka1 = lo ka) (eyk : lo yk1 = lo yk) :
    Machine.AtanpiSide.pre [b, kb1, a, ka1, ym, yk1, n] K ∧
      ∀ r K', Machine.AtanpiSide.post [b, kb1, a, ka1, ym, yk1, n] K [r] K' →
        r = up (asif_m64_atanpi_side b (lo kb) a (lo ka) ym (lo yk) n.toNat) ∧ K' = K :=
  ⟨⟨n0, Nat.lt_trans n1 (by decide)⟩, fun _ _ p => by
    have q := (List.cons.inj p.1).1
    rw [ekb, eka, eyk] at q
    exact ⟨q, p.2⟩⟩

namespace Atan2Above

abbrev callees : List HCallee := [Lib.asif_m64_atan2_side.hcallee HSpecs.asif_m64_atan2_side,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (141, .word, 64), (145, .word, 64), (144, .word, 64)]
  regs := [(132, .node 0), (136, .node 16), (140, .node 40),
    (localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(11, head)]
def cfg : Cfg := Lib.asif_m64_atan2_above.hcfg [] callees Lib.asif_m64_atan2_above.keep noTable
  heads.cut 10 (Lib.asif_m64_atan2_above.call (Calls64.asif_m64_atan2_above Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_atan2_above Math64.regs).args 100
machine_literal body := run cfg 100 11 (head.state cfg)

/-- The registers have the arguments, and the search goes on with `n` limbs. -/
def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [b, kb, a, ka, i, ym, yk], [kb1, ka1, i1, yk1, n] =>
    (lo kb1 = lo kb ∧ lo ka1 = lo ka ∧ lo i1 = lo i ∧ lo yk1 = lo yk) ∧
      Doubling.Going (asif_m64_atan2_side b (lo kb) a (lo ka) (lo i) ym (lo yk))
        (limit fun f => asif_m64_atan2_above f b (lo kb) a (lo ka) (lo i) ym (lo yk)) n ∧ K = h
  | _, _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 4 0).toNat

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (atan2_side : HFulfils W Lib.asif_m64_atan2_side HSpecs.asif_m64_atan2_side)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_atan2_above Specs.asif_m64_atan2_above := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_atan2_side.mem) atan2_side
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [b, kb, a, ka, i, ym, yk], _ => ?_
    have p : Machine.Ends fun n => asif_m64_atan2_above n b (lo kb) a (lo ka) (lo i) ym (lo yk) := p
    unfold first
    dsimp only [Specs.asif_m64_atan2_above, Spec.heap, Calls64.asif_m64_atan2_above, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have w (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)
    exact ⟨⟨w _, w _, w _, w _⟩, Doubling.Going.of_ends p (Math64.atan2_above_mono ..)
      (fun _ => atan2_above_eq ..) (Doubling.first_size yk), rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [b, kb, a, ka, i, ym, yk], _, [kb1, ka1, i1, yk1, n], _ => ?_
    obtain ⟨⟨ekb, eka, ei, eyk⟩, g, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_atan2_above, Spec.heap, Calls64.asif_m64_atan2_above, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := Atan2Side.on g.1 g.2.1 ekb eka ei eyk
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [again32] at z
    · repeat wp_step
      unfold Prog.wpH
      have t := (TanSide.lowest _).trans (congrArg up (g.stop (ne_of_beq_false z)))
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [t]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) t
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨ekb, eka, ei, eyk⟩, t.1, rfl⟩, t.2⟩

end Atan2Above

namespace AtanpiAbove

abbrev callees : List HCallee := [Lib.asif_m64_atanpi_side.hcallee HSpecs.asif_m64_atanpi_side,
  Lib.asif_m64_more.hcallee HSpecs.asif_m64_more]

/-- The registers at the loop: the arguments and the number of limbs. -/
def head : Head where
  vars := [(133, .word, 64), (137, .word, 64), (141, .word, 64), (144, .word, 64)]
  regs := [(132, .node 0), (136, .node 16), (140, .node 32),
    (localEnd, .node localEnd), (goBack, .node back)]

def heads : Heads := [(10, head)]
def cfg : Cfg := Lib.asif_m64_atanpi_above.hcfg [] callees Lib.asif_m64_atanpi_above.keep noTable
  heads.cut 10 (Lib.asif_m64_atanpi_above.call (Calls64.asif_m64_atanpi_above Math64.regs))

machine_literal first := cfg.prog (Calls64.asif_m64_atanpi_above Math64.regs).args 100
machine_literal body := run cfg 100 10 (head.state cfg)

/-- The registers have the arguments, and the search goes on with `n` limbs. -/
def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [b, kb, a, ka, ym, yk], [kb1, ka1, yk1, n] =>
    (lo kb1 = lo kb ∧ lo ka1 = lo ka ∧ lo yk1 = lo yk) ∧
      Doubling.Going (asif_m64_atanpi_side b (lo kb) a (lo ka) ym (lo yk))
        (limit fun f => asif_m64_atanpi_above f b (lo kb) a (lo ka) ym (lo yk)) n ∧ K = h
  | _, _ => False

/-- The distance to `2^55` limbs. -/
def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 3 0).toNat

/-- The text keeps the contract, if the functions that it calls do. -/
theorem right {W : World} (h : HasMath64 W)
    (atanpi_side : HFulfils W Lib.asif_m64_atanpi_side HSpecs.asif_m64_atanpi_side)
    (more : HFulfils W Lib.asif_m64_more HSpecs.asif_m64_more) :
    Fulfils W Lib.asif_m64_atanpi_above Specs.asif_m64_atanpi_above := by
  refine HFulfils.plain ?_
  refine hfulfils_cut (align := 1) (calls := []) (hs := callees) (H := heads) (q := fun _ => body)
    Nat.lt_wfRel.wf Inv left first.eq (by decide +kernel) ?_ (by decide +kernel) .nil
    (.cons (h.find _ Lib.asif_m64_atanpi_side.mem) atanpi_side
      (.cons (h.find _ Lib.asif_m64_more.mem) more .nil)) rfl ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X K args regs ret _ _ _ hl p
    match args, hl with
    | [b, kb, a, ka, ym, yk], _ => ?_
    have p : Machine.Ends fun n => asif_m64_atanpi_above n b (lo kb) a (lo ka) ym (lo yk) := p
    unfold first
    dsimp only [Specs.asif_m64_atanpi_above, Spec.heap, Calls64.asif_m64_atanpi_above, Spec.of]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    have w (x : W64) : lo ((Un.zext 32).eval x) = lo x := Machine.lo_up (lo x)
    exact ⟨⟨w _, w _, w _⟩, Doubling.Going.of_ends p (Math64.atanpi_above_mono ..)
      (fun _ => atanpi_above_eq ..) (Doubling.first_size yk), rfl⟩
  · intro X K₀ K args regs ret _ _ e hl p d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [b, kb, a, ka, ym, yk], _, [kb1, ka1, yk1, n], _ => ?_
    obtain ⟨⟨ekb, eka, eyk⟩, g, rfl⟩ := inv
    unfold body
    dsimp only [Specs.asif_m64_atanpi_above, Spec.heap, Calls64.asif_m64_atanpi_above, Spec.of]
    repeat wp_step
    ptx_call e [⟨r, rfl⟩] := AtanpiSide.on g.1 g.2.1 ekb eka eyk
    wp_branch
    all_goals
      rename_i z
      wp_inline
      rw [again32] at z
    · repeat wp_step
      unfold Prog.wpH
      have t := (TanSide.lowest _).trans (congrArg up (g.stop (ne_of_beq_false z)))
      refine MeetsH.back rfl ?_
      refine ⟨[_], rfl, ⟨⟨rfl, ?_⟩, trivial⟩, ?_, rfl⟩
      · wp_vals
        rw [t]
        exact Sym.up_lt _
      · wp_vals
        exact congrArg (fun x => [x]) t
    · ptx_call e [⟨r, lt, rfl⟩] := More.on
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      have t := g.more (beq_iff_eq.1 z) lt
      exact ⟨⟨⟨ekb, eka, eyk⟩, t.1, rfl⟩, t.2⟩

end AtanpiAbove

end AsIf.GPU.PTX64.Machine64
