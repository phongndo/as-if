import AsIf.Machine.Math64.AtanSide
import AsIf.Machine.Math64.LimbSteps
import AsIf.AArch64.Math64.Add
import AsIf.AArch64.Math64.AtanSide
import AsIf.AArch64.Math64.CosRest
import AsIf.AArch64.Math64.Free
import AsIf.AArch64.Math64.Limbs
import AsIf.AArch64.Math64.More
import AsIf.AArch64.Math64.MulLimb
import AsIf.AArch64.Math64.Order
import AsIf.AArch64.Math64.Pi
import AsIf.AArch64.Math64.Shr
import AsIf.AArch64.Math64.SinRest
import AsIf.AArch64.Math64.Whole

/-!
The bytes of `atan2_above` and `atanpi_above` in the image for Apple silicon.
Each calls `atan2_side` or `atanpi_side` with more and more limbs until the result is not 0. The
only condition is that this search ends in the source (`Ends`). The program may also stop in
`abort`: without memory, or from `2^54` limbs on.
-/

namespace AsIf.AArch64.Machine64

open AsIf.Math64 AsIf.Math64.TrigSide AsIf.Math64.AtanSide AsIf.Machine AsIf.Machine.Sym

namespace AtanAbove

set_option maxRecDepth 100000

/-! ## `atan2_above` -/

namespace Radians

abbrev above : Call := { Calls64.asif_m64_atan2_above with heap := true }
abbrev callees : HCallees :=
  [Atan2Side.callee Calls64.asif_m64_atan2_side, More.callee Calls64.asif_m64_more]

/-- `n` is in `x26`. The four `int`s are in the registers of the call and in saved registers. -/
def head : Head where
  vars := [(1, .half, 64), (3, .half, 64), (4, .half, 64), (6, .half, 64), (19, .word, 32),
    (21, .word, 32), (22, .word, 32), (24, .word, 32), (26, .word, 64)]
  regs := [(0, .node 0), (2, .node 2), (5, .node 5), (20, .node 5), (23, .node 2), (25, .node 0),
    (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 80)), (48, .node 48), (50, .node 50),
    (52, .node 52), (54, .node 54), (56, .node 56), (58, .node 58), (60, .node 60), (62, .node 62)]
  saved := [((2^64 - 80), .node 26), ((2^64 - 72), .node 25), ((2^64 - 64), .node 24),
    ((2^64 - 56), .node 23), ((2^64 - 48), .node 22), ((2^64 - 40), .node 21),
    ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
    ((2^64 - 8), .node 30)]

def heads : Heads := [(0x30f4, head)]

machine_literal first := (A64.hcfg [] callees above heads.cut).prog above.args 100
machine_literal body := run (A64.hcfg [] callees above heads.cut) 100 0x30f4
  (head.state (A64.hcfg [] callees above heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [b, kb, a, ka, i, ym, yk], [b1, a1, i1, y1, y2, i2, a2, b2, n] =>
    K = h ∧ (lo b1 = lo kb ∧ lo a1 = lo ka ∧ lo i1 = lo i ∧ lo y1 = lo yk) ∧
      (lo b2 = lo kb ∧ lo a2 = lo ka ∧ lo i2 = lo i ∧ lo y2 = lo yk) ∧
      Doubling.Going (asif_m64_atan2_side b (lo kb) a (lo ka) (lo i) ym (lo yk))
        (limit fun f => asif_m64_atan2_above f b (lo kb) a (lo ka) (lo i) ym (lo yk)) n
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 8 0).toNat

end Radians

open Radians in
theorem _root_.AsIf.AArch64.Machine64.atan2_above {E : Env} {Ab : State → Prop}
    (calls : ∀ d ∈ Radians.callees, A64.HFn E Ab d) :
    A64.Fn E Ab (Math64.atan2_above Calls64.asif_m64_atan2_above) := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := heads) (q := fun _ => body) (l := []) Nat.lt_wfRel.wf Inv left
    first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) calls ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X h args regs ret _ e hl hp
    match args, hl with
    | [b, kb, a, ka, i, ym, yk], _ => ?_
    have hp : Ends fun n => asif_m64_atan2_above n b (lo kb) a (lo ka) (lo i) ym (lo yk) := hp
    unfold first
    dsimp only [above, Sym.Callee.heap, Math64.atan2_above, Calls64.asif_m64_atan2_above,
      A64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩,
      ⟨AsIf.Machine.lo_up _, AsIf.Machine.lo_up _, AsIf.Machine.lo_up _, AsIf.Machine.lo_up _⟩,
      Doubling.Going.of_ends hp (Math64.atan2_above_mono ..) (fun _ => atan2_above_eq ..)
        (Doubling.first_size yk)⟩
  · intro X h K args regs ret _ e hl hp d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [b, kb, a, ka, i, ym, yk], _, [b1, a1, i1, y1, y2, i2, a2, b2, n], _ => ?_
    obtain ⟨rfl, ⟨eb, ea, ei, ey⟩, ⟨fb, fa, fi, fy⟩, g⟩ := inv
    unfold body
    dsimp only [above, Sym.Callee.heap, Math64.atan2_above, Calls64.asif_m64_atan2_above,
      A64.call]
    repeat wp_step
    refine Prog.heap1 e rfl [b, b1, a, a1, i1, ym, y1, n] ?_
      ⟨g.1, by have := g.2.1; omega⟩ fun v K p => ?_
    · limb_args
    obtain ⟨hv, rfl⟩ := p
    rw [eb, ea, ei, ey] at hv
    obtain rfl : v = _ := (List.cons.inj hv).1
    repeat wp_step
    wp_branch
    all_goals
      rename_i z
      repeat wp_step
    all_goals
      wp_vals
      rw [Doubling.arm_again] at z
    · unfold Prog.wpH
      refine MeetsH.back rfl ⟨[up (limit fun f =>
        asif_m64_atan2_above f b (lo kb) a (lo ka) (lo i) ym (lo yk))], rfl,
        ⟨⟨?_, AsIf.Machine.up_lt _⟩, trivial⟩, rfl, rfl⟩
      wp_vals
      exact (Doubling.last_bit _).trans ((g.stop (ne_of_beq_false z)).trans
        (AsIf.Machine.lo_up _).symm)
    · refine Prog.heap1 e rfl [n] ?_ trivial fun v K q => ?_
      · limb_args
      obtain ⟨hv, lt, rfl⟩ := q
      obtain rfl : v = _ := (List.cons.inj hv).1
      have t := g.more (eq_of_beq z) lt
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨rfl, ⟨fb, fa, fi, fy⟩, ⟨fb, fa, fi, fy⟩, t.1⟩, t.2⟩

/-! ## `atanpi_above` -/

namespace HalfTurns

abbrev above : Call := { Calls64.asif_m64_atanpi_above with heap := true }
abbrev callees : HCallees :=
  [AtanpiSide.callee Calls64.asif_m64_atanpi_side, More.callee Calls64.asif_m64_more]

/-- `n` is in `x25`. The three `int`s are in the registers of the call and in saved registers. -/
def head : Head where
  vars := [(1, .half, 64), (3, .half, 64), (5, .half, 64), (19, .word, 32), (21, .word, 32),
    (23, .word, 32), (25, .word, 64)]
  regs := [(0, .node 0), (2, .node 2), (4, .node 4), (20, .node 4), (22, .node 2), (24, .node 0),
    (27, .node 27), (28, .node 28), (31, .plus 31 (2^64 - 80)), (48, .node 48), (50, .node 50),
    (52, .node 52), (54, .node 54), (56, .node 56), (58, .node 58), (60, .node 60), (62, .node 62)]
  saved := [((2^64 - 80), .node 26), ((2^64 - 72), .node 25), ((2^64 - 64), .node 24),
    ((2^64 - 56), .node 23), ((2^64 - 48), .node 22), ((2^64 - 40), .node 21),
    ((2^64 - 32), .node 20), ((2^64 - 24), .node 19), ((2^64 - 16), .node 29),
    ((2^64 - 8), .node 30)]

def heads : Heads := [(0x4aec, head)]

machine_literal first := (A64.hcfg [] callees above heads.cut).prog above.args 100
machine_literal body := run (A64.hcfg [] callees above heads.cut) 100 0x4aec
  (head.state (A64.hcfg [] callees above heads.cut))

def Inv (args : List W64) (h : Heap) (_ : Nat) (vs : List W64) (K : Heap) : Prop :=
  match args, vs with
  | [b, kb, a, ka, ym, yk], [b1, a1, y1, y2, a2, b2, n] =>
    K = h ∧ (lo b1 = lo kb ∧ lo a1 = lo ka ∧ lo y1 = lo yk) ∧
      (lo b2 = lo kb ∧ lo a2 = lo ka ∧ lo y2 = lo yk) ∧
      Doubling.Going (asif_m64_atanpi_side b (lo kb) a (lo ka) ym (lo yk))
        (limit fun f => asif_m64_atanpi_above f b (lo kb) a (lo ka) ym (lo yk)) n
  | _, _ => False

def left (_ : List W64) (_ : Heap) (_ : Nat) (vs : List W64) (_ : Heap) : Nat :=
  2^55 - (vs.getD 6 0).toNat

end HalfTurns

open HalfTurns in
theorem _root_.AsIf.AArch64.Machine64.atanpi_above {E : Env} {Ab : State → Prop}
    (calls : ∀ d ∈ HalfTurns.callees, A64.HFn E Ab d) :
    A64.Fn E Ab (Math64.atanpi_above Calls64.asif_m64_atanpi_above) := by
  refine A64.fn_of_heap ?_
  refine A64.hfn_cut (H := heads) (q := fun _ => body) (l := []) Nat.lt_wfRel.wf Inv left
    first.eq (by decide +kernel) ?_ rfl (fun _ m => nomatch m) calls ?_ ?_
  · intro d hd
    cases List.mem_singleton.1 hd
    exact ⟨body.eq, by decide +kernel⟩
  · intro X h args regs ret _ e hl hp
    match args, hl with
    | [b, kb, a, ka, ym, yk], _ => ?_
    have hp : Ends fun n => asif_m64_atanpi_above n b (lo kb) a (lo ka) ym (lo yk) := hp
    unfold first
    dsimp only [above, Sym.Callee.heap, Math64.atanpi_above, Calls64.asif_m64_atanpi_above,
      A64.call]
    repeat wp_step
    unfold Prog.wpH
    refine MeetsH.head rfl rfl ?_
    unfold head
    wp_ends
    wp_prune
    wp_inline
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩,
      ⟨AsIf.Machine.lo_up _, AsIf.Machine.lo_up _, AsIf.Machine.lo_up _⟩,
      Doubling.Going.of_ends hp (Math64.atanpi_above_mono ..) (fun _ => atanpi_above_eq ..)
        (Doubling.first_size yk)⟩
  · intro X h K args regs ret _ e hl hp d hd vs hv inv
    cases List.mem_singleton.1 hd
    match args, hl, vs, hv with
    | [b, kb, a, ka, ym, yk], _, [b1, a1, y1, y2, a2, b2, n], _ => ?_
    obtain ⟨rfl, ⟨eb, ea, ey⟩, ⟨fb, fa, fy⟩, g⟩ := inv
    unfold body
    dsimp only [above, Sym.Callee.heap, Math64.atanpi_above, Calls64.asif_m64_atanpi_above,
      A64.call]
    repeat wp_step
    refine Prog.heap1 e rfl [b, b1, a, a1, ym, y1, n] ?_
      ⟨g.1, by have := g.2.1; omega⟩ fun v K p => ?_
    · limb_args
    obtain ⟨hv, rfl⟩ := p
    rw [eb, ea, ey] at hv
    obtain rfl : v = _ := (List.cons.inj hv).1
    repeat wp_step
    wp_branch
    all_goals
      rename_i z
      repeat wp_step
    all_goals
      wp_vals
      rw [Doubling.arm_again] at z
    · unfold Prog.wpH
      refine MeetsH.back rfl ⟨[up (limit fun f =>
        asif_m64_atanpi_above f b (lo kb) a (lo ka) ym (lo yk))], rfl,
        ⟨⟨?_, AsIf.Machine.up_lt _⟩, trivial⟩, rfl, rfl⟩
      wp_vals
      exact (Doubling.last_bit _).trans ((g.stop (ne_of_beq_false z)).trans
        (AsIf.Machine.lo_up _).symm)
    · refine Prog.heap1 e rfl [n] ?_ trivial fun v K q => ?_
      · limb_args
      obtain ⟨hv, lt, rfl⟩ := q
      obtain rfl : v = _ := (List.cons.inj hv).1
      have t := g.more (eq_of_beq z) lt
      repeat wp_step
      unfold Prog.wpH
      refine MeetsH.head rfl rfl ?_
      unfold head
      wp_ends
      wp_prune
      wp_inline
      exact ⟨⟨rfl, ⟨fb, fa, fy⟩, ⟨fb, fa, fy⟩, t.1⟩, t.2⟩

/-! ## With the functions below them -/

/-- What both comparisons call is right. -/
theorem below {E : Env} {Ab : State → Prop} :
    ∀ d ∈ AtanSide.callees, A64.HFn E Ab d := fun d hd => by
  simp only [AtanSide.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact limbs
  · exact whole E Ab
  · exact shr E Ab
  · exact sin_rest
  · exact cos_rest
  · exact mul_limb E Ab
  · exact A64.HFn₀.fn (Add.transforms E Ab)
  · exact order
  · exact free

/-- **The machine code of `atan2_above` is right.** -/
theorem atan2 {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.atan2_above Calls64.asif_m64_atan2_above) :=
  atan2_above fun d hd => by
    simp only [Radians.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact atan2_side below
    · exact more

/-- **The machine code of `atanpi_above` is right.** -/
theorem atanpi {E : Env} {Ab : State → Prop} :
    A64.Fn E Ab (Math64.atanpi_above Calls64.asif_m64_atanpi_above) :=
  atanpi_above fun d hd => by
    simp only [HalfTurns.callees, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · refine atanpi_side fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · exact pi
      · exact below d hd
    · exact more

end AtanAbove

end AsIf.AArch64.Machine64
