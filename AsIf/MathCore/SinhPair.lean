import AsIf.MathCore.Expm1Far

/-!
Sums and quotients of pairs for the hyperbolic functions: `coshf`, `sechf` and `tanhf` use the same
steps as `sinhf`. `asif_exp_df_scaled` gives `e^x/2^k`, and `flip` turns that into `e^-x/2^k`.
-/

namespace AsIf.Hyp
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid

set_option exponentiation.threshold 500

variable {A B S T : Rat}

/-- `FastTwoSum` on ordered words is exact and gives a pair. -/
theorem fast_exact {a c : W} (fa : finite a) (fc : finite c) (order : (val c).natAbs < (val a).natAbs)
    (hs : Within (rv a + rv c) S) (hc : Within (rv c) (2^70)) (S0 : 0 ≤ S) (S1 : S ≤ 2^71) :
    let r := asif_df_fast2sum a c
    Exp.Pair r.hi r.lo ∧ rv r.hi + rv r.lo = rv a + rv c ∧
      Within (rv r.hi - (rv a + rv c)) (u*S + tiny) := by
  have hu : u = 8388609 / 140737488355328 := rfl
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have r := fast_near (T := 2^70) fa fc hs hc (by grind) S0 (by grind)
  have pair := fastTwoSum_pair fa fc (Nat.le_of_lt order) (by omega) r.1
    (sub_near (B := 2^74) r.1 fa (by
      have := r.2.2.1
      rw [hu] at *; unfold Within at *
      have e : (asif_df_fast2sum a c).hi = fadd a c := rfl
      rw [e] at this
      constructor <;> grind) (by decide +kernel)).1 r.2.1
  refine ⟨⟨r.1, r.2.1, pair.2⟩, ?_, r.2.2.1⟩
  have := congrArg (fun n : Int => (n:Rat)) pair.1
  push_cast at this
  have h1 : (asif_df_fast2sum a c).hi = add a c := rfl
  have h2 : (asif_df_fast2sum a c).lo = sub c (sub (add a c) a) := rfl
  rw [h1, h2]
  unfold rv
  grind

theorem order_words {a c : W} {A C : Rat} (hc : Within (rv c) C) (ha : A ≤ rv a ∨ rv a ≤ -A) (h : C < A) :
    (val c).natAbs < (val a).natAbs := by
  have a := natAbs_le hc
  have b := le_natAbs ha
  apply Rat.natCast_lt_natCast.mp
  grind

/-- A sum of two pairs whose high words do not cancel. `S` bounds the sum of the high words, and `T`
that of the low words. -/
theorem add_tight {ah al bh bl : W} (f1 : finite ah) (f2 : finite al) (f3 : finite bh) (f4 : finite bl)
    (h1 : Within (rv ah) (2^60)) (h2 : Within (rv bh) (2^60)) (h3 : Within (rv al) (2^60))
    (h4 : Within (rv bl) (2^60)) (hS : Within (rv ah + rv bh) S) (hT : Within (rv al + rv bl) T)
    (S0 : 1/2^60 ≤ S) (S1 : S ≤ 2^60) (T0 : 0 ≤ T) (TS : T ≤ S/2^10)
    (away : S/2^8 ≤ rv ah + rv bh ∨ rv ah + rv bh ≤ -(S/2^8)) :
    let r := asif_df_add ⟨ah, al⟩ ⟨bh, bl⟩
    Exp.Pair r.hi r.lo ∧ Within (rv r.hi + rv r.lo - (rv ah + rv al + rv bh + rv bl))
      (101/100*(2*S/2^48 + T/2^24)) := by
  dsimp only [asif_df_add]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have tS : tiny ≤ S/2^80 := by grind
  have hu : u = 8388609 / 140737488355328 := rfl
  have wide {x : Rat} (h : Within x (2^60)) : Within x (2^90) := h.mono (by decide +kernel)
  have s := two_near f1 f3 (wide h1) (wide h2) hS
  have t := two_near f2 f4 (wide h3) (wide h4) hT
  dsimp only at s t
  generalize asif_df_2sum ah bh = s at *
  generalize asif_df_2sum al bl = t at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨t1', t2, t3, t4⟩ := t
  obtain ⟨g1, n1⟩ := add_near (B := (u*S + tiny) + (T + (u*T + tiny))) s2 t1'
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fadd s.lo t.hi = c at *
  have wc : Within (rv c) (S/2^9) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have ws : S*(255/256)/2^8 ≤ rv s.hi ∨ rv s.hi ≤ -(S*(255/256)/2^8) := by
    rw [hu] at *; unfold Within at *
    rcases away with z | z
    · left; grind
    · right; grind
  have r := fast_exact (S := S*(1003/1000)) s1 g1 (order_words wc ws (by grind))
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (wc.mono (by grind)) (by grind) (by grind)
  dsimp only at r
  generalize asif_df_fast2sum s.hi c = r at *
  obtain ⟨rp, re, rn⟩ := r
  have rh : Within (rv r.hi) (S*(1004/1000)) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have rl : Within (rv r.lo) (S*(1004/1000)/2^24) := by
    have := thin_word rp.ratio 1 (by rw [Rat.one_mul]; exact rh)
    rwa [Rat.one_mul] at this
  have rs : S/2^10 ≤ rv r.hi ∨ rv r.hi ≤ -(S/2^10) := by
    rw [hu] at *; unfold Within at *
    rcases ws with z | z
    · left; grind
    · right; grind
  obtain ⟨g2, n2⟩ := add_near (B := S*(1004/1000)/2^24 + (u*T + tiny)) rp.lo t2 (rl.add t4) (by rw [hu]; grind)
  generalize fadd r.lo t.lo = d at *
  have wd : Within (rv d) (S/2^20) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have q := fast_exact (S := S*(1005/1000)) rp.hi g2 (order_words wd rs (by grind))
    (by unfold Within at *; constructor <;> grind) (wd.mono (by grind)) (by grind) (by grind)
  dsimp only at q
  generalize asif_df_fast2sum r.hi d = q at *
  obtain ⟨qp, qe, -⟩ := q
  refine ⟨qp, ?_⟩
  clear ws rs away wc wd rh rl h1 h2 h3 h4 hS hT rn s4 t4
  rw [qe]
  rw [hu] at *
  unfold Within at *
  constructor <;> grind

/-! The quotient is a pair: its last step is `FastTwoSum` on ordered words. -/

variable {X : Rat}

theorem digits_pair {q1 q2 q3 : W} {y : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (x1 : X ≤ 2^21)
    (h1 : Within (y*rv q1) (1001/1000*X)) (big : 999/1000*X < y*rv q1 ∨ y*rv q1 < -(999/1000*X))
    (h2 : Within (y*rv q2) (X/1000)) (h3 : Within (y*rv q3) (X/1000)) :
    let r := asif_df_add_f (asif_df_fast2sum q1 q2) q3
    2^24*(val r.lo).natAbs ≤ (val r.hi).natAbs := by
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
  exact (Alg.pair_fast gh fd (fin gh fd (by unfold Within at *; constructor <;> grind))
    (.inl (order_of y0 a.1 (by
      have e1 : y*(rv t1.hi + rv t1.lo) = y*rv s1.hi + y*rv q3 := by rw [t2]; grind
      have e2 : y*(rv s1.hi + rv s1.lo) = y*rv q1 + y*rv q2 := by rw [s2]; grind
      unfold Within at *
      rcases big with b | b
      · left; grind
      · right; grind)))).small

/-- The low word of a quotient, under the conditions of `div_near`. -/
theorem div_ratio {a b : DF} (f1 : finite a.hi) (f2 : finite a.lo) (f3 : finite b.hi)
    (f4 : finite b.lo) (la : 2^24*(val a.lo).natAbs ≤ (val a.hi).natAbs)
    (lb : 2^24*(val b.lo).natAbs ≤ (val b.hi).natAbs) (hx : rv a.hi = X ∨ rv a.hi = -X)
    (x0 : 1/2^40 ≤ X) (x1 : X ≤ 2^20) (hy : Within (rv b.hi) (2^20))
    (away : 1/2^40 ≤ rv b.hi ∨ rv b.hi ≤ -(1/2^40)) :
    2^24*(val (asif_df_div a b).lo).natAbs ≤ (val (asif_df_div a b).hi).natAbs := by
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
  exact digits_pair (X := X) g1 g2 g3 away (by grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by
      rw [hu] at *; unfold Within at s3
      rcases hx with h | h
      · left; grind
      · right; grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)

/-! `e^-x` from the core. -/

/-- The word for `2^(-2k)`. -/
def square (k : W) : W := (127#32 - 2#32*k) <<< 23

theorem square_word {k : W} (k1 : 0 ≤ k.toInt) (k2 : k.toInt ≤ 26) :
    finite (square k) ∧ val (square k) = 2^(149 - 2*k.toInt.toNat) := by
  have all : ((List.range 27).all fun i => decide ((square (BitVec.ofNat 32 i)).toNat % 2^31 < F.inf ∧
      val (square (BitVec.ofNat 32 i)) = 2^(149 - 2*i))) = true := by decide +kernel
  have h := of_decide_eq_true (List.all_eq_true.mp all k.toInt.toNat (List.mem_range.mpr (by omega)))
  have e : BitVec.ofNat 32 k.toInt.toNat = k := by
    apply BitVec.eq_of_toNat_eq
    have c := BitVec.toInt_eq_toNat_cond k
    have lt := k.isLt
    rw [BitVec.toNat_ofNat]
    split at c <;> omega
  rwa [e] at h

/-- A pair near 1 times `2^(-2k)`. The high word is exact. -/
theorem scaled_pair {h l : W} {k : W} (fh : finite h) (fl : finite l)
    (ratio : 2^24*(val l).natAbs ≤ (val h).natAbs) (k1 : 0 ≤ k.toInt) (k2 : k.toInt ≤ 26)
    (lo : 1/4 ≤ rv h ∨ rv h ≤ -(1/4)) (hi : Within (rv h) 2) {P : Rat} (hP : P*2^(2*k.toInt.toNat) = 1) :
    finite (fmul h (square k)) ∧ finite (fmul l (square k)) ∧ rv (fmul h (square k)) = rv h*P ∧
      Within (rv (fmul l (square k))) (P*(1001/1000)/2^23) ∧
      Within (rv (fmul l (square k)) - rv l*P) (P*(101/100)/2^47) := by
  obtain ⟨fs, vs⟩ := square_word k1 k2
  generalize square k = w at *
  generalize hn : 2*k.toInt.toNat = n at *
  have n52 : n ≤ 52 := by omega
  have N0 : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have P0 : 0 < P := by
    have := Rat.mul_pos (show (0:Rat) < 1 by decide) (Rat.inv_pos.mpr N0)
    grind
  have split : (2:Int)^149 = 2^(149-n)*2^n := by rw [← Int.pow_add]; congr 1; omega
  have rw_ : rv w = P := by
    have : (2:Rat)^149 = 2^(149-n)*2^n := by
      have := congrArg (fun n : Int => (n : Rat)) split
      push_cast at this; exact this
    unfold rv
    rw [vs]; push_cast
    rw [this]
    have a : (0:Rat) < 2^(149-n) := Rat.pow_pos (by decide)
    grind
  have PN : P ≤ 1 := by
    have : (1:Rat) ≤ 2^n := by
      have := Rat.natCast_le_natCast.mpr (Nat.one_le_two_pow (n := n))
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  have PL : 1/2^52 ≤ P := by
    have : (2:Rat)^n ≤ 2^52 := by
      have := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide) n52)
      push_cast at this; exact this
    have := Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt P0)
    grind
  -- The high word keeps its significand.
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fh
  have big : 2^147 ≤ (val h).natAbs := by
    have := le_natAbs lo
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  have s2 : 52 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have : m*2^s ≤ 2^24*2^51 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have dv : (2:Int)^n ∣ val h := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [e, Int.natAbs_pow]
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (by omega)) m
  obtain ⟨y, hy⟩ := dv
  have ya : y.natAbs = m*2^(s-n) := by
    have : 2^n*y.natAbs = 2^n*(m*2^(s-n)) := by
      have a : (val h).natAbs = 2^n*y.natAbs := by rw [hy, Int.natAbs_mul, Int.natAbs_pow]; rfl
      rw [← a, e, Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) this
  obtain ⟨g1, v1⟩ := mul_exact (y := y) fh fs (by rw [hy, vs, split]; grind)
    (fits_of m (s-n) ya (by omega) (by
      apply Nat.le_of_not_lt
      intro lt
      have hh := natAbs_le hi
      have : (val h).natAbs ≤ 2^150 := by
        apply Rat.natCast_le_natCast.mp
        push_cast; grind
      have : 1*2^253 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      omega))
  have wl : Within (rv l) (2/2^24) := by
    have := thin_word ratio 1 (B := 2) (by rw [Rat.one_mul]; exact hi)
    rwa [Rat.one_mul] at this
  have wp : Within (rv l*rv w) (P*2/2^24) := by
    rw [rw_]
    have a := Rat.mul_le_mul_of_nonneg_right wl.1 (Rat.le_of_lt P0)
    have b := Rat.mul_le_mul_of_nonneg_right wl.2 (Rat.le_of_lt P0)
    constructor <;> grind
  obtain ⟨g2, n2⟩ := mul_near fl fs wp (by grind)
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  rw [rw_] at n2 wp
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · change rv (mul h w) = _
    unfold rv
    rw [v1, hy]; push_cast
    grind
  · clear hi lo ratio hy ya e hP rw_ split wl vs v1
    generalize rv l*P = Z at *
    change Within (rv (mul l w)) _
    change Within (rv (mul l w) - Z) _ at n2
    generalize rv (mul l w) = R at *
    rw [hu] at *; unfold Within at *; constructor <;> grind
  · clear hi lo ratio hy ya e hP rw_ split wl vs v1
    generalize rv l*P = Z at *
    change Within (rv (mul l w) - Z) _
    change Within (rv (mul l w) - Z) _ at n2
    generalize rv (mul l w) = R at *
    rw [hu] at *; unfold Within at *; constructor <;> grind

end AsIf.Hyp
