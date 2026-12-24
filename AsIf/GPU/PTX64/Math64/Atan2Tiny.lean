import AsIf.GPU.PTX64.Loop
import AsIf.GPU.PTX64.Specs
import AsIf.GPU.PTX64.Math64.Round
import AsIf.Machine.Math64.Atan2Ways
import AsIf.Machine.Math64.AtanDivide

/-!
`atan2_tiny` in the PTX module, for all arguments of its contract. LLVM has a loop there in place of
the division of a number of 128 bits. The mathematics is in `AsIf/Machine/Math64/AtanDivide.lean`.
-/

namespace AsIf.GPU.PTX64.Machine64

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64
open AsIf.Machine.Math64.Atan

-- `k`, `d - 1` in two words, the last bit of the quotient, a zero, the counter in two words, the
-- remainder and the dividend.
ptx_lift_loops asif_m64_atan2_tiny [(0x3d, {
    vars := [(133, .word, 32), (140, .word, 64), (144, .word, 64), (276, .word, 1), (280, .word, 1),
      (284, .word, 64), (288, .word, 64), (292, .word, 64), (296, .word, 64), (300, .word, 64),
      (304, .word, 64)]
    regs := [(64, .node 64), (148, .node 8), (475, .node 65)] })]

namespace Tiny

def Inv (args : List W64) (_ : Nat) (vs : List W64) : Prop :=
  match args, vs with
  | [m, d, k], [k', d0, d1, c, z, n, n1, r0, r1, x0, x1] => k' = up (lo k) ∧ d0 = d - 1#64 ∧
    d1 = 0#64 ∧ z = 0#64 ∧ n1 = 0#64 ∧ 0 < n.toNat ∧ n.toNat ≤ 127 ∧
    Divide.Going (m <<< 2 - 1#64 ++ 0xffffffffffffffff#64 : W128).toNat d.toNat
      (x1.toNat * 2^64 + x0.toNat) c.toNat (r1.toNat * 2^64 + r0.toNat) n.toNat
  | _, _ => False

def left (_ : List W64) (_ : Nat) (vs : List W64) : Nat := (vs.getD 5 0).toNat

theorem zeros {m d : W64} (h : Significands m d) : clz64 d = 11#64 ∧
    (clz64 (m <<< 2 - 1#64) = 9#64 ∧ (m <<< 2 - 1#64).toNat < 2^55 ∨
      clz64 (m <<< 2 - 1#64) = 10#64 ∧ (m <<< 2 - 1#64).toNat < 2^54) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have e : (m <<< 2 - 1#64).toNat = 4 * m.toNat - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl]
    omega
  have ne {x : W64} (h : 0 < x.toNat) : x ≠ 0#64 := fun z => by
    rw [z] at h; exact absurd h (by decide)
  have at_ {x : W64} (i : Nat) (h : 0 < x.toNat) (a : 2^i ≤ x.toNat) (b : x.toNat < 2^(i+1)) :
      clz64 x = BitVec.ofNat 64 (63 - i) := by
    rw [clz64_eq (ne h), (Nat.log2_eq_iff (by omega)).mpr ⟨a, b⟩]
  refine ⟨at_ 52 (by omega) h2 h3, ?_⟩
  by_cases c : m.toNat = 2^52
  · exact .inr ⟨at_ 53 (by omega) (by omega) (by omega), by omega⟩
  · exact .inl ⟨at_ 54 (by omega) (by omega) (by omega), by omega⟩

/-- The two words of the quotient give the result. -/
theorem finish {m d u v : W64} {k : W} (hs : Significands m d)
    (hk : -2^30 ≤ k.toInt ∧ k.toInt < 2^30)
    (q : (u ++ v).toNat = (m <<< 2 - 1#64 ++ 0xffffffffffffffff#64 : W128).toNat / d.toNat) :
    (u ≠ 0#64 ∧ (lo (up (k - 66#32))).toInt + 1149 < 2^31) ∧
      asif_m64_nearest (u ++ v) (lo (up (k - 66#32))) = asif_m64_atan2_tiny m d k := by
  have r := atan2_tiny_goal hs hk.1 hk.2 (u ++ v) (BitVec.eq_of_toNat_eq (q.trans (by
    rw [BitVec.toNat_udiv, Div128.wide_small])))
  have w := Div128.word_wide (Div128.wide_toNat u v)
  rw [w.1, w.2] at r
  rw [AsIf.Machine.lo_up]
  exact r

end Tiny

theorem atan2_tiny {W : World} (h : HasMath64 W) :
    Fulfils W Lib.asif_m64_atan2_tiny Specs.asif_m64_atan2_tiny := by
  ptx_start_loops asif_m64_atan2_tiny [nearest] Tiny.Inv Tiny.left
  · machine_goal [m, d, k]
    obtain ⟨hs, hk⟩ : Significands m d ∧ (-2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30) := hp
    obtain ⟨z1, z2⟩ := Tiny.zeros hs
    have d0 : (d == 0#64) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd hs.2.2.1 (by decide)
    rw [d0, z1]
    have hd := hs.2.2.1
    clear hs hk
    generalize m <<< 2 - 1#64 = t at *
    rcases z2 with ⟨z2, lt⟩ | ⟨z2, lt⟩ <;> rw [z2] <;>
      refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd h (by decide), fun _ => ?_⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide,
        Divide.start 3 (.inr rfl) (by omega) rfl rfl rfl rfl rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide,
        Divide.start 2 (.inl rfl) (by omega) rfl rfl rfl rfl rfl⟩
  loop_pieces
  machine_goal [m, d, k] [k', d0, d1, c, z, n, n1, r0, r1, x0, x1]
  obtain ⟨hs, h0, h1⟩ : Significands m d ∧ (-2^30 ≤ (lo k).toInt ∧ (lo k).toInt < 2^30) := hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, n0, n1, g⟩ := inv
  have nz : (n == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; rintro rfl; exact absurd n0 (by decide)
  have low : (n - 1#64).toNat < n.toNat ∧ (n - 1#64).toNat ≤ 127 ∧
      (n.toNat ≠ 1 → 0 < (n - 1#64).toNat) := by
    rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]; clear g; omega
  have g' := Divide.step g n0 n1 rfl
  clear g
  simp only [nz, BitVec.zero_or, Divide.shl1_fold, AsIf.Machine.lo_up, true_and]
  refine ⟨fun e => ?_, fun e => ⟨⟨rfl, low.2.2 fun z => ?_, low.2.1, ?_⟩, low.1⟩⟩
  · have e : n = 1#64 := eq_of_beq (Bool.and_eq_true_iff.mp e).1
    subst e
    exact Tiny.finish hs ⟨h0, h1⟩ (Divide.done g' rfl)
  · rw [show n = 1#64 from BitVec.eq_of_toNat_eq z] at e
    exact absurd e (by decide)
  · exact g'

end AsIf.GPU.PTX64.Machine64
