import AsIf.MathCore.SinhOverPair

/-! The division of pairs of `TanpiDiv.lean` and `SinhOverPair.lean` for operands up to `2^28` in place of `2^20`. -/

namespace AsIf.Tanhf
open MathCore Real32 Model EFT EFT.Lane Alg Grid Hyp
open AsIf.Tanpi (add_near sub_near mulf_near sum_near quot_near unscale order_of add_scaled pair_scaled thin_word)

set_option exponentiation.threshold 500

variable {X : Rat}

/-- One digit of the quotient and the remainder. -/
theorem step_near {ah al bh bl : W} {L : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite bh)
    (f4 : finite bl) (hx : Within (rv ah) X) (hl : Within (rv al) L) (L0 : 0 ≤ L) (LX : L ≤ X)
    (x0 : 1/2^70 ≤ X) (x1 : X ≤ 2^29) (hy : Within (rv bh) (2^28))
    (away : 1/2^40 ≤ rv bh ∨ rv bh ≤ -(1/2^40)) (lb : 2^24*(val bl).natAbs ≤ (val bh).natAbs) :
    let q := fdiv ah bh
    let p := asif_df_mul_f ⟨bh, bl⟩ q
    let r := asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩
    finite q ∧ finite r.hi ∧ finite r.lo ∧
      Within (rv bh*rv q - rv ah) (1001/1000*u*X) ∧ Within (rv bl*rv q) (1001/1000*u*X) ∧
      Within (rv r.hi) (71/10*u*X + 101/100*L) ∧ Within (rv r.lo) (185/10*u^2*X + 61/10*u*L) ∧
      Within (rv r.hi + rv r.lo + (rv bh*rv q + rv bl*rv q) - (rv ah + rv al))
        (92/10*u^2*X + 201/100*u*L) := by
  dsimp only
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^79*(1/2^70) := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨g1, n1⟩ := quot_near f1 f3 hx hy (by grind) away
  generalize fdiv ah bh = q at *
  have prod : Within (rv bh*rv q) (X*(1+1/2^22)) := by unfold Within at *; constructor <;> grind
  have prodl : Within (rv bl*rv q) (X*(1+1/2^22)/2^24) := by
    have := thin_word lb (rv q) (B := X*(1+1/2^22)) (by rw [Rat.mul_comm]; exact prod)
    rwa [Rat.mul_comm] at this
  have m := mulf_near f3 f4 g1 prod prodl (by grind) (by grind)
  dsimp only at m
  generalize asif_df_mul_f ⟨bh, bl⟩ q = p at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := m
  have nh : rv (fneg p.hi) = -rv p.hi := rv_neg _
  have nl : rv (fneg p.lo) = -rv p.lo := rv_neg _
  generalize rv bh*rv q = P at *
  generalize rv bl*rv q = Q at *
  have s := sum_near (Z := 602/100*u*X) (T := L + 102/100*u*X) f1 f2 (finite_neg m1) (finite_neg m2)
    (hx.mono (by grind)) (hl.mono (by grind))
    (by
      change Within (rv (fneg p.hi)) _
      rw [nh]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (rv (fneg p.lo)) _
      rw [nl]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (_ + rv (fneg p.hi)) _
      rw [nh]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      change Within (_ + rv (fneg p.lo)) _
      rw [nl]; rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  change let r := asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩
    finite r.hi ∧ finite r.lo ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv ah + rv al + rv (fneg p.hi) + rv (fneg p.lo))) _ at s
  dsimp only at s
  rw [nh, nl] at s
  generalize asif_df_add ⟨ah, al⟩ ⟨fneg p.hi, fneg p.lo⟩ = r at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  rw [hu] at *
  refine ⟨g1, s1, s2, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold Within at * <;> constructor <;> grind

/-- The sum of the three digits. `y` is the high word of the divisor. -/
theorem digits_near {q1 q2 q3 : W} {y : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (x1 : X ≤ 2^29)
    (h1 : Within (y*rv q1) (1001/1000*X)) (big : 999/1000*X < y*rv q1 ∨ y*rv q1 < -(999/1000*X))
    (h2 : Within (y*rv q2) (X/1000)) (h3 : Within (y*rv q3) (X/1000)) :
    let r := asif_df_add_f (asif_df_fast2sum q1 q2) q3
    finite r.hi ∧ finite r.lo ∧
      Within (y*(rv r.hi + rv r.lo) - (y*rv q1 + y*rv q2 + y*rv q3)) (205/100*(X/2^48)) := by
  have X0 : 0 ≤ X := by unfold Within at h2; grind
  have y0 : y ≠ 0 := by rcases away with a | a <;> intro z <;> rw [z] at a <;> exact absurd a (by decide +kernel)
  have hu : u = 8388609 / 140737488355328 := rfl
  have t1 : tiny ≤ 1 := by decide +kernel
  have w1 := unscale away h1
  have w2 := unscale away h2
  have w3 := unscale away h3
  have fin {a b : W} (fa : finite a) (fb : finite b) (h : Within (rv a + rv b) (2^70)) :
      finite (fadd a b) := (add_near fa fb h (by decide +kernel)).1
  have p := pair_fast f1 f2 (fin f1 f2 (by unfold Within at *; constructor <;> grind))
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
  have n := add_near fh f3 wide (by decide +kernel)
  have back := (sub_near (B := 2^71) n.1 fh (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by decide +kernel)).1
  have p := pair_2sum fh f3 n.1 back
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
  have p := pair_fast gh fd (fin gh fd (by unfold Within at *; constructor <;> grind))
    (.inl (order_of y0 a.1 (by
      have e1 : y*(rv t1.hi + rv t1.lo) = y*rv s1.hi + y*rv q3 := by rw [t2]; grind
      have e2 : y*(rv s1.hi + rv s1.lo) = y*rv q1 + y*rv q2 := by rw [s2]; grind
      unfold Within at *
      rcases big with b | b
      · left; grind
      · right; grind)))
  refine ⟨p.hi, p.lo, ?_⟩
  have s := (pair_scaled p y (A := 2*X) (by unfold Within at *; constructor <;> grind)).1
  generalize asif_df_fast2sum t1.hi d = r at *
  have a := a.2
  have e1 : y*(rv t1.hi + rv t1.lo) = y*rv s1.hi + y*rv q3 := by rw [t2]; grind
  have e2 : y*(rv s1.hi + rv s1.lo) = y*rv q1 + y*rv q2 := by rw [s2]; grind
  have e3 : y*(rv r.hi + rv r.lo) = y*rv t1.hi + y*rv d := by rw [s]; grind
  unfold Within at *
  constructor <;> grind

/-- The quotient of two normalized pairs is within `2^-44` of the exact one, relative to the
numerator. -/
theorem div_near {a b : DF} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (la : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs) (hx : rv a.hi = X ∨ rv a.hi = -X)
    (x0 : 1/2^40 ≤ X) (x1 : X ≤ 2^28) (hy : Within (rv b.hi) (2^28))
    (away : 1/2^40 ≤ rv b.hi ∨ rv b.hi ≤ -(1/2^40)) :
    let r := asif_df_div a b
    finite r.hi ∧ finite r.lo ∧ Within ((rv r.hi + rv r.lo)*(rv b.hi + rv b.lo) -
      (rv a.hi + rv a.lo)) (X/2^44) := by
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
  dsimp only at s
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
  have y1 : Within (rv bh*rv q1) (1001/1000*X) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have y2 : Within (rv bh*rv q2) (X/1000) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have y3 : Within (rv bh*rv q3) (90*u^2*X) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have d := digits_near (X := X) g1 g2 g3 away (by grind) y1
    (by
      rw [hu] at *; unfold Within at s3
      rcases hx with h | h
      · left; grind
      · right; grind) y2 (y3.mono (by rw [hu]; grind))
  dsimp only at d
  generalize asif_df_add_f (asif_df_fast2sum q1 q2) q3 = r at *
  obtain ⟨d1, d2, d3⟩ := d
  refine ⟨d1, d2, ?_⟩
  -- The low word of the divisor times the rest of the quotient.
  have low : Within (((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl) (93*u^2*X/2^24) :=
    thin_word lb _ (by rw [hu] at *; unfold Within at *; constructor <;> grind)
  have e : (rv r.hi + rv r.lo)*(rv bh + rv bl) = rv bh*(rv r.hi + rv r.lo) +
      ((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl + rv bl*rv q1 + rv bl*rv q2 := by grind
  rw [e]
  clear e s3' t3' y1 y2 y3 s4 t4 s3 t3 wx wl hx x1 hy away la lb
  generalize ((rv r.hi + rv r.lo) - (rv q1 + rv q2))*rv bl = W at *
  generalize rv bh*(rv r.hi + rv r.lo) = V at *
  generalize rv bh*rv q1 = P1 at *
  generalize rv bh*rv q2 = P2 at *
  generalize rv bh*rv q3 = P3 at *
  generalize rv bl*rv q1 = Q1 at *
  generalize rv bl*rv q2 = Q2 at *
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

theorem digits_whole {q1 q2 q3 : W} {y : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (x1 : X ≤ 2^29)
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
      finite (fadd a b) := (add_near fa fb h (by decide +kernel)).1
  have p := pair_fast f1 f2 (fin f1 f2 (by unfold Within at *; constructor <;> grind))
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
  have n := add_near fh f3 wide (by decide +kernel)
  have back := (sub_near (B := 2^71) n.1 fh (by
    rw [show rv (fadd s1.hi q3) - rv s1.hi = (rv (fadd s1.hi q3) - (rv s1.hi + rv q3)) + rv q3 by grind]
    exact (n.2.add w3).mono room) (by decide +kernel)).1
  have p := pair_2sum fh f3 n.1 back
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
  have p := pair_fast gh fd (fin gh fd (by unfold Within at *; constructor <;> grind))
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
    (x0 : 1/2^40 ≤ X) (x1 : X ≤ 2^28) (hy : Within (rv b.hi) (2^28))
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

end AsIf.Tanhf
