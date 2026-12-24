import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Loop
import AsIf.Machine.Math32.Tgamma
import AsIf.AArch64.Tables32
import AsIf.AArch64.Calls32

/-!
The AArch64 code of `asif_tgamma_pos_df_regs` computes the definition in Source.lean. The premise is
the same statement for the functions that the code calls.
The numbers of factors in the two loops depend on `y`, so the proof has an invariant for each
(`Machine/Math32/Tgamma.lean`).

The theorem has a condition on the arguments, `pre` of `C.asif_tgamma_pos_df_regs` in
Contracts.lean: `Span.Is (lo y_hi) [(0, 0x42800000)]`. In numbers: `y_hi` is from +0 to 64.
-/

namespace AsIf.AArch64.Machine32

open AsIf.Machine AsIf.Machine.Sym AsIf.MathCore AsIf.Machine.Math32

namespace asif_tgamma_pos_df_regs

abbrev callees : Callees := [C.asif_df_add_f AArch64.Calls32.asif_df_add_f,
  C.asif_df_mul AArch64.Calls32.asif_df_mul,
  C.asif_df_div AArch64.Calls32.asif_df_div,
  C.asif_tgamma_25_df AArch64.Calls32.asif_tgamma_25_df]

/-- What is in the registers and in the frame at the head of each loop. -/
def heads : Heads := [(0x1763c, {
    vars := [(19, .word, 64), (20, .word, 32), (21, .word, 64), (48, .s, 64), (50, .s, 64),
      (52, .s, 32), (54, .s, 32)]
    regs := [(23, .node 23), (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27),
      (28, .node 28), (31, .plus 31 (2^64 - 96)), (56, .const 0x1f800000),
      (58, .const 0x5f800000), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 96), .node 58), ((2^64 - 88), .node 56), ((2^64 - 80), .node 54),
      ((2^64 - 72), .node 52), ((2^64 - 64), .node 50), ((2^64 - 56), .node 48),
      ((2^64 - 48), .node 22), ((2^64 - 40), .node 21), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] }),
  (0x175c4, {
    vars := [(19, .word, 64), (20, .word, 32), (48, .s, 64), (50, .s, 64), (52, .s, 32),
      (54, .s, 32), (56, .s, 64), (58, .s, 64)]
    regs := [(23, .node 23), (24, .node 24), (25, .node 25), (26, .node 26), (27, .node 27),
      (28, .node 28), (31, .plus 31 (2^64 - 96)), (60, .node 60), (62, .node 62)]
    saved := [((2^64 - 96), .node 58), ((2^64 - 88), .node 56), ((2^64 - 80), .node 54),
      ((2^64 - 72), .node 52), ((2^64 - 64), .node 50), ((2^64 - 56), .node 48),
      ((2^64 - 48), .node 22), ((2^64 - 40), .node 21), ((2^64 - 32), .node 20),
      ((2^64 - 24), .node 19), ((2^64 - 16), .node 29), ((2^64 - 8), .node 30)] })]

lift_loops F (A64.cfg32 callees) AArch64.Calls32.asif_tgamma_pos_df_regs heads 600

/-- At a head: how far the C source is. -/
def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [x, y], [s, m, j, h, l, p, q] => lo h = lo x ∧ lo l = lo y ∧
    m.toNat + (lo j).toNat = (Tgamma.whole ⟨lo x, lo y⟩).toNat - 1 ∧
      Tgamma.High ⟨lo x, lo y⟩ (lo j) (⟨lo p, lo q⟩, lo s)
  | [x, y], [j, n, h, l, g0, g1, p, q] => lo h = lo x ∧ lo l = lo y ∧
    n.toNat = 2 - (Tgamma.whole ⟨lo x, lo y⟩).toNat ∧ Tgamma.first ⟨lo x, lo y⟩ = ⟨lo g0, lo g1⟩ ∧
      Tgamma.Low ⟨lo x, lo y⟩ (lo j) ⟨lo p, lo q⟩
  | _, _ => False

/-- It is smaller at the next head. -/
def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat :=
  match vs with
  | [_, _, j, _, _, _, _] => 100 - (lo j).toNat
  | [j, _, _, _, _, _, _, _] => 100 - (lo j).toNat
  | _ => 0

theorem fn {E : Env} {Ab : State → Prop} (h : ∀ d ∈ callees, A64.Fn32 E Ab d) :
    A64.Fn32 E Ab (C.asif_tgamma_pos_df_regs AArch64.Calls32.asif_tgamma_pos_df_regs) := by
  refine A64.fn32_of_loops F.lifted h Inv left ?_ ?_
  · machine_goal [x, y]
    have small := Tgamma.whole_lt (y := ⟨lo x, lo y⟩) hp.2
    have int : toIntA (floorf (lo x)) = Tgamma.whole ⟨lo x,
      lo y⟩ := (Tgamma.whole_same (y := ⟨lo x, lo y⟩) hp.2).2
    obtain ⟨-, c2, c3, c4, c5⟩ := Tgamma.flags small
    simp only [int, Tgamma.first_eq, AsIf.Machine.lo_up, toNat_up]
    refine ⟨fun t => ?_, fun t => ⟨fun r => ?_, fun r => ?_⟩⟩
    · have t := Nat.ble_eq.mp (c2.symm.trans t)
      exact ⟨trivial, trivial, c4 t, trivial, Tgamma.Low.start t⟩
    · have r := Nat.beq_eq.mp (c3.symm.trans r)
      rw [Tgamma.two r]
      exact ⟨rfl, rfl, rfl⟩
    · have r := Tgamma.ne_of (c3.symm.trans r)
      have t : ¬ (Tgamma.whole ⟨lo x, lo y⟩).toNat < 2 := fun l =>
        Bool.noConfusion ((Nat.ble_eq.mpr l).symm.trans (c2.symm.trans t))
      exact ⟨trivial, trivial, c5 (by omega), Tgamma.High.start (y := ⟨lo x,
        lo y⟩) (by omega) small⟩
  loop_pieces
  · machine_goal [x, y] [s, m, j, h, l, p, q]
    obtain ⟨hh, hl, hm, g⟩ := inv
    have j0 := g.2.2.1
    have j1 := g.2.2.2.1
    have small := g.2.1
    have e := Tgamma.succ (j := lo j) (by omega)
    have d := Tgamma.less_one (m := m) (by omega) (by omega)
    simp only [hh, hl, Rto.gt_of_ge, Tgamma.unsigned_eq (j := lo j) (by omega), AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have t := Nat.beq_eq.mp (Tgamma.is_last.symm.trans t)
      rw [g.done (by omega), Tgamma.up_eq]
      exact ⟨rfl, rfl, rfl⟩
    · have t := Tgamma.ne_of (Tgamma.is_last.symm.trans t)
      have g := g.next (by omega)
      rw [Tgamma.up_eq] at g
      refine ⟨⟨trivial, trivial, ?_, g⟩, ?_⟩
      · rw [d, e]; omega
      · rw [e]; omega
  · machine_goal [x, y] [j, n, h, l, g0, g1, p, q]
    obtain ⟨hh, hl, hn, hg, g⟩ := inv
    have j1 := g.2.1
    have c := Tgamma.count_eq (n := n) (j := lo j) (by omega)
    have e := Tgamma.succ (j := lo j) (by omega)
    simp only [hh, hl, Tgamma.unsigned_eq (j := lo j) (by omega), AsIf.Machine.lo_up]
    refine ⟨fun t => ?_, fun t => ?_⟩
    · rw [g.done ((Nat.beq_eq.mp (c.symm.trans t)).trans hn), hg]
      exact ⟨rfl, rfl, rfl⟩
    · have g := g.next (fun l => Tgamma.ne_of (c.symm.trans t) (l.trans hn.symm))
      refine ⟨⟨trivial, trivial, hn, hg, g⟩, ?_⟩
      rw [e]
      omega

end asif_tgamma_pos_df_regs

end AsIf.AArch64.Machine32
