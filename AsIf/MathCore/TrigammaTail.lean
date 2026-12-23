import AsIf.MathCore.TrigammaMain

/-! The integer test of `trigammaf` from `2^33` on, on natural numbers. -/

namespace AsIf.Trigamma
open MathCore EFT EFT.Lane Grid

theorem sig_nat (u : W) : (asif_mc_sig u).toNat = 2^23 + u.toNat % 2^23 := by
  unfold asif_mc_sig
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x800000#32 : W).toNat = 2^23 from rfl, Nat.or_comm]
  have := Nat.two_pow_add_eq_or_of_lt (i := 23) (Nat.mod_lt u.toNat (by decide)) 1
  rw [Nat.mul_one] at this
  exact this.symm

/-- The significand of the reciprocal, on the scale of the cut above it. -/
def recipSig (m q : Nat) : Nat := if m = 2^23 then 2^24 else 2^23 + q % 2^23

theorem gap_nat {m q : W} (hm : m.toNat < 2^24) :
    (asif_mc_recip_gap m q 1#32).toNat = m.toNat*(2*recipSig m.toNat q.toNat + 1) % 2^32 := by
  have r : (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)).toNat = recipSig m.toNat q.toNat := by
    unfold recipSig
    by_cases h : m = 0x800000#32
    · subst h; rfl
    · rw [beq_eq_false_iff_ne.mpr h, cond_f, sig_nat, ite_eq_right]
      intro e; exact h (BitVec.eq_of_toNat_eq e)
  have s : recipSig m.toNat q.toNat ≤ 2^24 := by unfold recipSig; split <;> omega
  unfold asif_mc_recip_gap
  dsimp only
  rw [show ((1#32 : W) != 0) = true from rfl, cond_t]
  generalize (cond (m == 0x800000#32) 0x1000000#32 (asif_mc_sig q)) = u at *
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, r, show (2#32 : W).toNat = 2 from rfl,
    show (1#32 : W).toNat = 1 from rfl, Nat.mod_eq_of_lt (a := 2*recipSig m.toNat q.toNat) (by omega),
    Nat.mod_eq_of_lt (a := 2*recipSig m.toNat q.toNat + 1) (by omega)]

/-- The branch adds one unit when the test holds. -/
theorem tail_nat {x q : W} (lo : 0x50000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (hq : q.toNat < 0x7f800000) :
    (asif_mc_trigamma_tail x q).toNat = q.toNat + (if x.toNat/2^23 < 175 ∧
      (2^23 + x.toNat%2^23)*(2*recipSig (2^23 + x.toNat%2^23) q.toNat + 1) % 2^32*(2^23 + x.toNat%2^23) ≤
        2^(197 - x.toNat/2^23) then 1 else 0) := by
  have ee : ((x >>> 23) - 127#32).toNat = x.toNat/2^23 - 127 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (127#32 : W).toNat = 127 from rfl]
    omega
  have sm := sig_nat x
  have g := gap_nat (m := asif_mc_sig x) (q := q) (by omega)
  unfold asif_mc_trigamma_tail
  dsimp only
  generalize (x >>> 23) - 127#32 = e at *
  have s : BitVec.sle 48#32 e = decide (48 ≤ e.toNat) := by
    unfold BitVec.sle
    rw [BitVec.toInt_eq_toNat_of_lt (x := e) (by omega), show (48#32 : W).toInt = 48 from rfl]
    congr 1; apply propext; omega
  rw [s]
  by_cases c : 48 ≤ e.toNat
  · rw [decide_eq_true c, cond_t, ite_eq_right (by omega), Nat.add_zero]
  · rw [decide_eq_false c, cond_f]
    rw [sm] at g
    generalize asif_mc_recip_gap (asif_mc_sig x) q 1#32 = G at *
    generalize asif_mc_sig x = m at *
    have p : (BitVec.setWidth 64 G * BitVec.setWidth 64 m).toNat = G.toNat*m.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (a := G.toNat) (by omega),
        Nat.mod_eq_of_lt (a := m.toNat) (by omega)]
      apply Nat.mod_eq_of_lt
      calc G.toNat*m.toNat ≤ 2^32*2^24 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2^64 := by decide
    have k : (70#32 - e).toNat = 197 - x.toNat/2^23 := by
      rw [BitVec.toNat_sub, show (70#32 : W).toNat = 70 from rfl]; omega
    have t : (BitVec.signExtend 64 1#32 <<< (70#32 - e).toNat).toNat = 2^(197 - x.toNat/2^23) := by
      rw [k, BitVec.toNat_shiftLeft, show (BitVec.signExtend 64 1#32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have u : BitVec.ule (BitVec.setWidth 64 G * BitVec.setWidth 64 m) (BitVec.signExtend 64 1#32 <<< (70#32 - e).toNat) =
        decide (G.toNat*m.toNat ≤ 2^(197 - x.toNat/2^23)) := by unfold BitVec.ule; rw [p, t]
    rw [u, g, sm]
    by_cases d : (2^23 + x.toNat%2^23)*(2*recipSig (2^23 + x.toNat%2^23) q.toNat + 1) % 2^32*(2^23 + x.toNat%2^23) ≤
        2^(197 - x.toNat/2^23)
    · rw [decide_eq_true d, ite_eq_left ⟨by omega, d⟩, BitVec.toNat_add, show (bit true).toNat = 1 from rfl]; omega
    · rw [decide_eq_false d, ite_eq_right fun h => d h.2, BitVec.toNat_add, show (bit false).toNat = 0 from rfl]; omega

/-- The products `g*m` just above `2^(70-e)` for `e = 33` and `e = 34` belong to no input: `m` would have to divide
`2^48 + g`. -/
def sparse (S a n : Nat) : Bool := (List.range n).all fun i => (List.range 256).all fun j =>
  let g := a + 256*i + j
  !(Nat.beq (S % g) 0) || !(Nat.beq ((2^48 + g) % (S/g)) 0)

theorem sparse_sound {S a n g m : Nat} (h : sparse S a n = true) (_hm : 0 < m) (e : g*m = S) (lo : a ≤ g) (hi : g < a + 256*n)
    (a0 : 0 < a) : ¬ m ∣ 2^48 + g := by
  intro d
  have := List.all_eq_true.mp (List.all_eq_true.mp h ((g-a)/256) (List.mem_range.mpr (by omega))) ((g-a)%256)
    (List.mem_range.mpr (by omega))
  dsimp only at this
  rw [show a + 256*((g-a)/256) + (g-a)%256 = g by omega, ← e, Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (by omega : 0 < g), Nat.mod_eq_zero_of_dvd d] at this
  exact absurd this (by decide)

theorem sparse_33 : ((List.range 5).all fun d => sparse (2^37 + 1 + d) (2^13) 33) = true := by decide +kernel
theorem sparse_34 : sparse (2^36 + 1) (2^12) 17 = true := by decide +kernel

end AsIf.Trigamma
