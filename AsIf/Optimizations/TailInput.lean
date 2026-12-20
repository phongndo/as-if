import AsIf.Optimizations.TailRounding

/-!
For binary32 words of magnitude at least 2²³, decode an integer and
choose the analytic window from the exponent bits. Halving is exact
on this branch, including at the top binade.
-/

namespace AsIf.TailInput
open Grid Format ActivationBoundary

def a (i : Nat) := (8388608 + i % 8388608) * 2^(i/8388608 - 150)
def bits (neg : Bool) (i : Nat) := binary32.pack neg i

theorem decoded {i : Nat} (hi : 0x4b000000 ≤ i) :
    value binary32.n i = a i * scale32 := by
  have hn : i / 8388608 ≠ 0 := by omega
  have e : i / 8388608 - 1 = i / 8388608 - 150 + 149 := by omega
  simp only [a,value,spacing,show binary32.n = 8388608 by rfl,ite_eq_right hn,e,Nat.pow_add,
    Nat.mul_assoc]
  rfl

theorem exact {i : Nat} (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf) (neg : Bool) :
    units (bits neg i) = a i * scale32 := by
  have lt := Nat.lt_trans hf binary32.room
  have ht : bits neg i % binary32.sign = i := by
    cases neg <;> simp [bits,pack,Nat.mod_eq_of_lt lt]
  unfold units
  rw [ht,decoded hi]

theorem large {i : Nat} (hi : 0x4b000000 ≤ i) : 2^23 ≤ a i := by
  have h := monotone binary32.nt hi
  rw [decoded hi, show value binary32.n 0x4b000000 = 2^23 * scale32 by decide] at h
  exact Nat.le_of_mul_le_mul_right h (by decide)

private theorem divisible {i b : Nat} (h : 150+b ≤ i/8388608) : 2^b ∣ a i :=
  Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega : b ≤ i/8388608 - 150)) _

private theorem limit {i m u : Nat} (h : 0x4b000000 ≤ i) (hi : i ≤ m)
    (hu : value binary32.n m = u * scale32) : a i ≤ u := by
  have t := monotone binary32.nt hi
  rw [decoded h,hu] at t
  exact Nat.le_of_mul_le_mul_right t (by decide)

theorem windows {i : Nat} (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf) :
    ∃ u b, a i ≤ u ∧ TailCorrection.ranges u b ∧ LogTail.Window (a i) b := by
  by_cases h1 : i < 0x4b800000
  · exact ⟨2^24,36,limit hi (Nat.le_of_lt h1) (by decide), .inl ⟨rfl,rfl⟩, .inl rfl⟩
  by_cases h2 : i < 0x4c800000
  · exact ⟨2^26,40,limit hi (Nat.le_of_lt h2) (by decide), .inr (.inl ⟨rfl,rfl⟩),
      .inr (.inl ⟨divisible (b := 1) (by omega),rfl⟩)⟩
  by_cases h3 : i < 0x4d000000
  · exact ⟨2^27,64,limit hi (Nat.le_of_lt h3) (by decide), .inr (.inr (.inl ⟨rfl,rfl⟩)),
      .inr (.inr (.inl ⟨divisible (b := 3) (by omega),rfl⟩))⟩
  exact ⟨2^128,256,limit hi (Nat.le_of_lt hf) (by decide), .inr (.inr (.inr ⟨rfl,rfl⟩)),
    .inr (.inr (.inr ⟨divisible (b := 4) (by omega),rfl⟩))⟩

theorem halved {i j : Nat} (hj : j + 8388608 = i) (hi : 0x4b000000 ≤ i) :
    value binary32.n j * 2 = value binary32.n i := by
  have hn : i / 8388608 ≠ 0 := by omega
  have hp : j / 8388608 ≠ 0 := by omega
  have m : j % 8388608 = i % 8388608 := by omega
  have e : i / 8388608 - 1 = j/8388608 - 1 + 1 := by omega
  simp only [value,spacing,show binary32.n = 8388608 by rfl,ite_eq_right hn,ite_eq_right hp,
    m,e,Nat.pow_succ,Nat.mul_assoc]

theorem read_pos {i : Nat} (hf : i < binary32.inf) :
    Fused.read binary32 i = .finite (value binary32.n i) false := by
  have g := Fused.read_pack false (Nat.lt_trans hf binary32.room)
  simpa [pack,Nat.not_lt_of_ge (Nat.le_of_lt hf),Nat.ne_of_lt hf] using g

theorem read_neg {i : Nat} (hf : i < binary32.inf) :
    Fused.read binary32 (bits true i) = .finite (-↑(value binary32.n i)) true := by
  have g := Fused.read_pack true (Nat.lt_trans hf binary32.room)
  simpa [bits,Nat.not_lt_of_ge (Nat.le_of_lt hf),Nat.ne_of_lt hf] using g

theorem half_mul {i j : Nat} (hj : j + 8388608 = i) (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf) (nan : Nat) :
    IEEE754.fmul binary32 .rn nan 0xbf000000 (bits true i) = j := by
  have hc : Fused.read binary32 0xbf000000 = .finite (-(2^148 : Int)) true := by decide
  have hp : (2^148 : Int) * ↑(value binary32.n i) =
      ↑((2^149 : Nat) * value binary32.n j) := by
    have hh := halved hj hi
    omega
  have hval := monotone binary32.nt hi
  rw [show value binary32.n 0x4b000000 = 2^172 by decide] at hval
  have hn (b : Bool) : Fused.negative (↑((2^149 : Nat) * value binary32.n j)) b = false := by
    have hh := halved hj hi
    have pos : (0:Int) < ↑((2^149 : Nat) * value binary32.n j) := by omega
    simp only [Fused.negative,decide_eq_false (Int.not_lt_of_ge (Int.le_of_lt pos)),
      decide_eq_false (Int.ne_of_gt pos),Bool.false_and,Bool.or_self]
  simp only [IEEE754.fmul,hc,read_neg hf,Fused.Exact.mul,Int.neg_mul_neg,hp,
    IEEE754.writeMode,hn,Int.natAbs_natCast,IEEE754.roundMag,show binary32.q = 149 by rfl]
  rw [round_exact binary32 (by decide) (by omega)]
  rfl

end AsIf.TailInput
