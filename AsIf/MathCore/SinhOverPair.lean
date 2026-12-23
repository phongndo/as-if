import AsIf.MathCore.SinhPair

/-! The quotient of two pairs is a pair: its last step is `FastTwoSum` on ordered words. -/

namespace AsIf.Quot
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid Hyp

set_option exponentiation.threshold 500

variable {X : Rat}

theorem digits_whole {q1 q2 q3 : W} {y : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (x1 : X ≤ 2^21)
    (h1 : Within (y*rv q1) (1001/1000*X)) (big : 999/1000*X < y*rv q1 ∨ y*rv q1 < -(999/1000*X))
    (h2 : Within (y*rv q2) (X/1000)) (h3 : Within (y*rv q3) (X/1000)) :
    let r := asif_df_add_f (asif_df_fast2sum q1 q2) q3
    Exp.Pair r.hi r.lo := by
  have X0 : 0 ≤ X := by unfold Within at h2; grind
  have room : u*2^70 + tiny + X/1000*2^40 ≤ 2^71 := by
    have : u*2^70 + tiny ≤ 2^50 := by decide +kernel
    grind
  have y0 : y ≠ 0 := by rcases away with a | a <;> intro z <;> rw [z] at a <;> exact absurd a (by decide +kernel)
  have hu : u = 8388609 / 140737488355328 := rfl
  have w1 := unscale away h1
  have w2 := unscale away h2
  have w3 := unscale away h3
  have fin {a b : W} (fa : finite a) (fb : finite b) (h : Within (rv a + rv b) (2^70)) :
      finite (fadd a b) := (Tanpi.add_near fa fb h (by decide +kernel)).1
  have p := Alg.pair_fast f1 f2 (fin f1 f2 (by unfold Within at *; constructor <;> grind))
    (.inl (order_of y0 h2 (by grind)))
  have s := pair_scaled p y (A := 1003/1000*X) (by unfold Within at *; constructor <;> grind)
  have fh := p.hi
  have fl := p.lo
  dsimp only [asif_df_add_f]
  generalize asif_df_fast2sum q1 q2 = s1 at *
  obtain ⟨s2, s3, s4⟩ := s
  have w4 := unscale away s3
  have w5 := unscale away s4
  have wide : Within (rv s1.hi + rv q3) (2^70) := by unfold Within at *; constructor <;> grind
  have n := Tanpi.add_near fh f3 wide (by decide +kernel)
  have back := (sub_near (B := 2^71) n.1 fh (by
    rw [show rv (fadd s1.hi q3) - rv s1.hi = (rv (fadd s1.hi q3) - (rv s1.hi + rv q3)) + rv q3 by grind]
    exact (n.2.add w3).mono room) (by decide +kernel)).1
  have p := Alg.pair_2sum fh f3 n.1 back
  have s := pair_scaled p y (A := 1005/1000*X) (by unfold Within at *; constructor <;> grind)
  have gh := p.hi
  have gl := p.lo
  generalize asif_df_2sum s1.hi q3 = t1 at *
  obtain ⟨t2, t3, t4⟩ := s
  have w6 := unscale away t3
  have w7 := unscale away t4
  have fd := fin gl fl (by unfold Within at *; constructor <;> grind)
  have a := add_scaled gl fl fd y (B := 2010/1000*X/2^24) (by unfold Within at *; constructor <;> grind)
  generalize fadd t1.lo s1.lo = d at *
  have w8 := unscale away a.1
  have e1 : y*(rv t1.hi + rv t1.lo) = y*rv s1.hi + y*rv q3 := by rw [t2]; grind
  have e2 : y*(rv s1.hi + rv s1.lo) = y*rv q1 + y*rv q2 := by rw [s2]; grind
  have p := Alg.pair_fast gh fd (fin gh fd (by unfold Within at *; constructor <;> grind))
    (.inl (order_of y0 a.1 (by
      unfold Within at *
      rcases big with b | b
      · left; grind
      · right; grind)))
  refine ⟨p.hi, p.lo, add_congr p.hi p.lo gh fd p.sum ?_⟩
  -- The sum is not 0, because `y*q1` is nearly `±X`.
  rw [p.sum]
  intro z
  have z : y*rv t1.hi + y*rv d = 0 := by
    have := congrArg (fun n : Int => (n:Rat)) z
    push_cast at this
    unfold rv; grind
  have a := a.1
  unfold Within at *
  rcases big with b | b <;> grind

/-- A quotient is a pair, under the conditions of `div_near`. -/
theorem div_pair {a b : DF} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (la : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs) (hx : rv a.hi = X ∨ rv a.hi = -X)
    (x0 : 1/2^40 ≤ X) (x1 : X ≤ 2^20) (hy : Within (rv b.hi) (2^20))
    (away : 1/2^40 ≤ rv b.hi ∨ rv b.hi ≤ -(1/2^40)) :
    Exp.Pair (asif_df_div a b).hi (asif_df_div a b).lo := by
  obtain ⟨ah, al⟩ := a
  obtain ⟨bh, bl⟩ := b
  dsimp only at *
  have hu : u = 8388609 / 140737488355328 := rfl
  have wx : Within (rv ah) X := by unfold Within; constructor <;> grind
  have wl : Within (rv al) (X/2^24) := by
    have := thin_word la 1 (B := X) (by rw [Rat.one_mul]; exact wx)
    rwa [Rat.one_mul] at this
  have s := step_near f1 f2 f3 f4 wx wl (by grind) (by grind) (by grind) (by grind) hy away lb
  dsimp only [asif_df_div]
  dsimp only at s
  generalize fdiv ah bh = q1 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q1 = p1 at *
  generalize asif_df_add ⟨ah, al⟩ ⟨fneg p1.hi, fneg p1.lo⟩ = r1 at *
  obtain ⟨g1, s1, s2, s3, s3', s4, s5, s6⟩ := s
  have s := step_near (X := 82/10*u*X) (L := 247/10*u^2*X) s1 s2 f3 f4
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind) hy away lb
  change let q := fdiv r1.hi bh
    let p := asif_df_mul_f ⟨bh, bl⟩ q
    let r := asif_df_add r1 ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv bh*rv q - rv r1.hi) _ ∧ Within (rv bl*rv q) _ ∧
      Within (rv r.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo + (rv bh*rv q + rv bl*rv q) - (rv r1.hi + rv r1.lo)) _ at s
  dsimp only at s
  generalize fdiv r1.hi bh = q2 at *
  generalize asif_df_mul_f ⟨bh, bl⟩ q2 = p2 at *
  generalize asif_df_add r1 ⟨fneg p2.hi, fneg p2.lo⟩ = r2 at *
  obtain ⟨g2, t1, t2, t3, t3', t4, t5, t6⟩ := s
  have q := quot_near (X := 85*u^2*X) t1 f3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) hy (by rw [hu]; grind) away
  generalize fdiv r2.hi bh = q3 at *
  obtain ⟨g3, n3⟩ := q
  exact digits_whole (X := X) g1 g2 g3 away (by grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      rw [hu] at *; unfold Within at s3
      rcases hx with h | h
      · left; grind
      · right; grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)

end AsIf.Quot
