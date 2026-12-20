import AsIf.Optimizations.LogTail
import AsIf.Optimizations.TailCorrection

/-!
From uniform natural-log bounds to a strict binary32 rounding cell.
The argument can be large enough that even its leading square overflows.
The threshold test always uses the exact, unrounded quadratic term.
-/

namespace AsIf.TailRounding
open Grid Format ExpCut ExpExpr Exp2Boundary ActivationBoundary ShiftedLog

theorem exp_order {p q a b : Nat} (hq : 0 < q) (hb : 0 < b)
    (h : p*b ≤ a*q) : ordered (.exp p q) (.exp a b) := by
  intro j
  refine ⟨lower_pos hq _ _,lower_pos hb _ _,?_⟩
  simp only [eval,le,lower,← Nat.mul_pow,scale,Nat.add_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.mul_comm (q*2^j) (b*2^j), ← Nat.mul_assoc p, ← Nat.mul_assoc a]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem shift {z : Target} {s c : Nat} (hs : 2*z.n = s*z.d) :
    (s+c)*2^149*z.d = z.n*divisor binary32 + c*(z.d*2^149) := by
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm s, ← hs]
  rw [show divisor binary32 = 2*2^149 by decide]
  ac_rfl

theorem below {z : Target} {s c w : Nat} (hd : 0 < z.d) (hs : 2*z.n = s*z.d)
    (hw : w ≤ (s+c)*2^149) : ordered (axis z binary32 w) (.exp c 2) := by
  apply exp_order (Nat.mul_pos hd (Nat.pow_pos (by decide))) (by decide)
  have lim := Nat.mul_le_mul_right z.d hw
  rw [shift hs] at lim
  have diff : displacement z binary32 w ≤ c*(z.d*2^149) := by
    unfold displacement
    omega
  rw [show 2^(binary32.q + 1) = 2^149*2 by decide, ← Nat.mul_assoc z.d, ← Nat.mul_assoc c]
  exact Nat.mul_le_mul_right _ diff

theorem above {z : Target} {s c w : Nat} (hd : 0 < z.d) (hs : 2*z.n = s*z.d)
    (hw : (s+c)*2^149 ≤ w) : ordered (.exp c 2) (axis z binary32 w) := by
  apply exp_order (by decide) (Nat.mul_pos hd (Nat.pow_pos (by decide)))
  have lim := Nat.mul_le_mul_right z.d hw
  rw [shift hs] at lim
  have diff : c*(z.d*2^149) ≤ displacement z binary32 w := by
    unfold displacement
    omega
  rw [show 2^(binary32.q + 1) = 2^149*2 by decide, ← Nat.mul_assoc z.d, ← Nat.mul_assoc c]
  exact Nat.mul_le_mul_right _ diff

def result (s : Nat) := round binary32 1 ((s+34)*2^148)

theorem rounded {a b s : Nat} {z : Target} (ha : 2^23 ≤ a) (hw : LogTail.Window a b)
    (hs : s = a*a ∨ s = 2*(a*a)) (hd : 0 < z.d) (h : 2*z.n = s*z.d)
    (lo : separated (.exp 32 2) z.body) (hi : separated z.body (.exp b 2)) :
    cell true binary32 (axis z binary32) z.body (result s) := by
  have left {w} (hle : w ≤ (s+32)*2^149) : separated (axis z binary32 w) z.body := by
    apply smaller lo
    intro j
    have two := below hd h hle j
    exact ⟨two.1,two.2.2⟩
  obtain ⟨hf,cut⟩ := round_correct binary32 (by decide : 0 < 1) ((s+34)*2^148)
  refine ⟨fun _ => left (Nat.zero_le _),hf,fun i hfin => ?_⟩
  have hb : 34 < b := by unfold LogTail.Window at hw; omega
  have hc := cut i hfin
  simp only [Above,Nat.one_mul] at hc
  have sep := LogTail.separation ha hw hs i
  unfold result
  constructor
  · intro il
    exact left (by unfold midpoint; omega)
  · intro ir
    apply bigger hi
    intro j
    exact (above hd h (c := b) (w := midpoint binary32 i) (by unfold midpoint; omega) j).2

end AsIf.TailRounding
