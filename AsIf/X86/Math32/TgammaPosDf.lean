import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Tgamma
import AsIf.X86.Tables32
import AsIf.X86.Calls32

/-!
The x86-64 code of `asif_tgamma_pos_df_regs` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The numbers of factors in the two loops depend on `y`, so the proof has an invariant for each
(`Machine/Math32/Tgamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_tgamma_pos_df_regs` in
Contracts.lean: `Span.Is (lo y_hi) [(0, 0x42800000)]`. In numbers: `y_hi` is from +0 to 64.
-/

namespace AsIf.X86.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_tgamma_pos_df_regs

abbrev callees : Callees := [C.asif_df_add_f X86.Calls32.asif_df_add_f,
  C.asif_df_mul X86.Calls32.asif_df_mul,
  C.asif_df_div X86.Calls32.asif_df_div,
  C.asif_tgamma_25_df X86.Calls32.asif_tgamma_25_df]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x158ce, {
    vars := [(0, .word, 32), (3, .word, 32), (5, .word, 64), (16, .s, 32), (20, .s, 32)]
    slots := [((2^64 - 40), .s, 64), ((2^64 - 36), .s, 64)]
    regs := [(4, .plus 4 (2^64 - 56)), (12, .node 12), (13, .node 13), (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] }),
  (0x158da, {
    vars := [(0, .word, 32), (3, .word, 32), (5, .word, 64)]
    slots := [((2^64 - 48), .s, 32), ((2^64 - 44), .s, 32), ((2^64 - 40), .s, 64),
      ((2^64 - 36), .s, 64)]
    regs := [(4, .plus 4 (2^64 - 56)), (12, .node 12), (13, .node 13), (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] }),
  (0x1583a, {
    vars := [(3, .word, 32), (5, .word, 64), (24, .s, 64), (28, .s, 64)]
    slots := [((2^64 - 48), .s, 32), ((2^64 - 44), .s, 32), ((2^64 - 40), .s, 64),
      ((2^64 - 36), .s, 64)]
    regs := [(4, .plus 4 (2^64 - 56)), (12, .node 12), (13, .node 13), (15, .node 15)]
    saved := [(0, .node 127), ((2^64 - 24), .node 3), ((2^64 - 16), .node 14),
      ((2^64 - 8), .node 5)] })]

lift_loops F (X64.cfg32 callees) X86.Calls32.asif_tgamma_pos_df_regs heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (off : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [s, n, j, p, q, h, l] =>
    match off with
    | 0x158ce => lo h = lo x ∧ lo l = lo y ∧ lo n = 2#32 - Tgamma.whole ⟨lo x, lo y⟩ ∧
      Tgamma.Up ⟨lo x, lo y⟩ (lo j) (⟨lo p, lo q⟩, lo s)
    | 0x158da => lo l = lo y ∧ lo h = lo x ∧ lo n = 2#32 - Tgamma.whole ⟨lo x, lo y⟩ ∧
      Tgamma.Up ⟨lo x, lo y⟩ (lo j) (⟨lo q, lo p⟩, lo s)
    | _ => False
  | [x, y], [n, j, p, q, g1, g0, h, l] => lo h = lo x ∧ lo l = lo y ∧
    n.toNat = 2 - (Tgamma.whole ⟨lo x, lo y⟩).toNat ∧ Tgamma.first ⟨lo x, lo y⟩ = ⟨lo g0, lo g1⟩ ∧
      Tgamma.Low ⟨lo x, lo y⟩ (lo j) ⟨lo p, lo q⟩
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (off : Nat) (vs : List W64) : Nat :=
  match vs with
  | [_, _, j, _, _, _, _] => 2 * (100 - (lo j).toNat) + cond (Nat.beq off 0x158ce) 1 0
  | [_, j, _, _, _, _, _, _] => 100 - (lo j).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, X64.Fn32 E Ab d) :
    X64.Fn32 E Ab (C.asif_tgamma_pos_df_regs X86.Calls32.asif_tgamma_pos_df_regs) := by
  refine X64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x, y]
    have small := Tgamma.whole_lt (y := ⟨lo x, lo y⟩) hp.2
    have int : toIntX (floorf (lo x)) = Tgamma.whole ⟨lo x,
      lo y⟩ := (Tgamma.whole_same (y := ⟨lo x, lo y⟩) hp.2).1
    obtain ⟨c1, -, c3, c4, -⟩ := Tgamma.flags small
    intro u _
    simp only [int, Tgamma.low_half, Tgamma.signs, Tgamma.first_eq, AsIf.Machine.lo_up, toNat_up]
    refine ⟨fun t => ?_, fun t => ⟨fun r => ?_, fun r => ?_⟩⟩
    · have t := Nat.ble_eq.mp (c1.symm.trans t)
      exact ⟨trivial, trivial, c4 t, trivial, Tgamma.Low.start t⟩
    · have r := Nat.beq_eq.mp (c3.symm.trans r)
      rw [Tgamma.two r]
      exact ⟨rfl, rfl, rfl⟩
    · have r := Tgamma.ne_of (c3.symm.trans r)
      have t : ¬ (Tgamma.whole ⟨lo x, lo y⟩).toNat < 2 := fun l =>
        Bool.noConfusion ((Nat.ble_eq.mpr l).symm.trans (c1.symm.trans t))
      have g := (Tgamma.High.start (y := ⟨lo x, lo y⟩) (by omega) small).after
      refine ⟨fun v => ?_, fun v => ?_⟩
      · rw [Tgamma.up_big (y := ⟨lo x, lo y⟩) (j := 1#32) (s := (Tgamma.first ⟨lo x, lo y⟩,
        0#32)) v] at g
        simp only [v, Bool.cond_true]
        exact ⟨trivial, trivial, trivial, g⟩
      · rw [Tgamma.up_small (y := ⟨lo x, lo y⟩) (j := 1#32) (s := (Tgamma.first ⟨lo x, lo y⟩,
        0#32)) v] at g
        simp only [v, Bool.cond_false]
        exact ⟨trivial, trivial, trivial, g⟩
  loop_pieces
  · machine_goal [x, y] [s, n, j, p, q, h, l]
    obtain ⟨hh, hl, hn, g⟩ := inv
    exact ⟨⟨hl, hh, hn, g⟩, Nat.lt_succ_self _⟩
  · machine_goal [x, y] [s, n, j, p, q, h, l]
    obtain ⟨hl, hh, hn, g⟩ := inv
    have c := g.last
    have j1 := g.2.2.2.1
    have small := g.2.1
    simp only [hh, hl, hn, AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done (Nat.beq_eq.mp (c.symm.trans t))]
      exact ⟨rfl, rfl, rfl⟩
    · have g := (g.next (Tgamma.ne_of (c.symm.trans t))).after
      have e := Tgamma.succ (j := lo j) (by omega)
      refine ⟨fun v => ?_, fun v => ?_⟩
      · rw [Tgamma.up_big (y := ⟨lo x, lo y⟩) (j := lo j + 1#32) (s := (⟨lo q, lo p⟩, lo s)) v] at g
        simp only [v, Bool.cond_true, AsIf.Machine.lo_up]
        refine ⟨⟨trivial, trivial, trivial, g⟩, ?_⟩
        rw [e]
        show 2 * (100 - (_ + 1)) + 0 < 2 * (100 - _) + 0
        omega
      · rw [Tgamma.up_small (y := ⟨lo x, lo y⟩) (j := lo j + 1#32) (s := (⟨lo q, lo p⟩,
        lo s)) v] at g
        simp only [v, Bool.cond_false]
        refine ⟨⟨trivial, trivial, trivial, g⟩, ?_⟩
        rw [e]
        show 2 * (100 - (_ + 1)) + 1 < 2 * (100 - _) + 0
        omega
  · machine_goal [x, y] [n, j, p, q, g1, g0, h, l]
    obtain ⟨hh, hl, hn, hg, g⟩ := inv
    have j1 := g.2.1
    have c := Tgamma.count_eq (n := n) (j := lo j) (by omega)
    have e := Tgamma.succ (j := lo j) (by omega)
    simp only [hh, hl, AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done ((Nat.beq_eq.mp (c.symm.trans t)).trans hn), hg]
      exact ⟨rfl, rfl, rfl⟩
    · have g := g.next (fun l => Tgamma.ne_of (c.symm.trans t) (l.trans hn.symm))
      refine ⟨⟨trivial, trivial, hn, hg, g⟩, ?_⟩
      rw [e]
      omega

end asif_tgamma_pos_df_regs

end AsIf.X86.Machine32
