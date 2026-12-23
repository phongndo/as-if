import AsIf.MathCore.TanhfMain
import AsIf.MathCore.SinhNear

/-!
`as_if_tanhf_cr` has its own copy of the shared core, which multiplies `a` by `2/ln 2`. The shared core multiplies `2a` by
`1/ln 2`, and the two products are the same words.
-/

namespace AsIf.Tanhf
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi

set_option exponentiation.threshold 500

theorem positive_flag {x : Int} (z : Bool) (h : 0 < x) : Fused.negative x z = false := by
  unfold Fused.negative
  rw [decide_eq_false (by omega), decide_eq_false (by omega)]; rfl

/-- Positive factors with the same product give the same exact product. -/
theorem product_same {a b c d : W} (fa : finite a) (fb : finite b) (fc : finite c) (fd : finite d) (pa : 0 < val a)
    (pb : 0 < val b) (pc : 0 < val c) (pd : 0 < val d) (e : val a*val b = val c*val d) :
    (Fused.read F a.toNat).mul (Fused.read F b.toNat) = (Fused.read F c.toNat).mul (Fused.read F d.toNat) := by
  rw [read_val fa, read_val fb, read_val fc, read_val fd]
  show Fused.Exact.finite (val a*val b) (Fused.negative (val a) _ ^^ Fused.negative (val b) _) =
    Fused.Exact.finite (val c*val d) (Fused.negative (val c) _ ^^ Fused.negative (val d) _)
  rw [positive_flag _ pa, positive_flag _ pb, positive_flag _ pc, positive_flag _ pd, e]

/-- Twice a word. -/
theorem double {a : W} (fa : finite a) (hi : (val a).natAbs ≤ 2^160) :
    finite (fmul 0x40000000#32 a) ∧ val (fmul 0x40000000#32 a) = 2*val a := by
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have two : finite 0x40000000#32 ∧ val 0x40000000#32 = 2*2^149 := ⟨by unfold finite; decide, by decide +kernel⟩
  refine mul_exact two.1 fa (by rw [two.2]; grind) (fits_of m (s+1) ?_ (by omega) ?_)
  · rw [Int.natAbs_mul, e, Nat.pow_succ]; change 2*_ = _; grind
  · rcases m2 with h | h
    · omega
    · apply Nat.le_of_not_lt
      intro lt
      have : 1*2^252 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [← e] at this
      exact absurd (Nat.le_trans this hi) (by decide)

/-- The two words of `1/ln 2` have an odd sum of 45 bits, up to a power of 2. -/
theorem rate_words : finite 0x3fb8aa3b#32 ∧ finite 0x32a57060#32 ∧ finite 0x4038aa3b#32 ∧ finite 0x33257060#32 ∧
    val 0x4038aa3b#32 = 2*val 0x3fb8aa3b#32 ∧ val 0x33257060#32 = 2*val 0x32a57060#32 ∧ 0 < val 0x3fb8aa3b#32 ∧
    0 < val 0x32a57060#32 ∧ val 0x3fb8aa3b#32 + val 0x32a57060#32 = ((25380159564675 : Nat) : Int)*2^105 ∧
    1 ≤ rv 0x3fb8aa3b#32 ∧ rv 0x3fb8aa3b#32 ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | (unfold finite; decide) | decide +kernel

/-- The odd factor does not divide the significand of a word. The other factors stay variables. -/
theorem odd_product {m s t K N : Nat} (m1 : m < 2^24) (K0 : 0 < K) (N0 : 0 < N) :
    25380159564675*K*N ≠ m*2^s*2^t := by
  intro h
  have d : 25380159564675 ∣ m*2^(s+t) := ⟨K*N, by rw [Nat.pow_add 2 s t, ← Nat.mul_assoc, ← h, Nat.mul_assoc]⟩
  have c : Nat.Coprime 25380159564675 (2^(s+t)) := Nat.Coprime.pow_right _ (by decide +kernel)
  have z : m = 0 := Nat.eq_zero_of_dvd_of_lt (c.dvd_of_dvd_mul_right d) (by omega)
  rw [z, Nat.zero_mul, Nat.zero_mul] at h
  have := Nat.mul_pos (Nat.mul_pos (show 0 < 25380159564675 by decide +kernel) K0) N0
  omega

/-- The same for integers. The exponents stay variables. -/
theorem odd_integer {x y : Int} {m s j t : Nat} (m1 : m < 2^24) (x0 : 0 < x) (e : y.natAbs = m*2^s) :
    ((25380159564675 : Nat) : Int)*2^j*x ≠ y*2^t := by
  intro h
  have h := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, Int.natAbs_pow, e,
    show (2:Int).natAbs = 2 from rfl] at h
  exact odd_product m1 (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr (by omega)) h

/-- No word is the exact product of a word with `1/ln 2` in this precision. -/
theorem never_exact {n q : W} (fq : finite q) (n0 : 0 < val n) :
    (val 0x3fb8aa3b#32 + val 0x32a57060#32)*val n ≠ val q*2^149 := by
  rw [rate_words.2.2.2.2.2.2.2.2.1]
  obtain ⟨m, s, e, m1, -, -⟩ := mantissa fq
  exact odd_integer m1 n0 e

/-- The exact sum on the grid of the words. -/
theorem on_grid (C x y : Int) : C*2^105*(2^86*x) - 2^86*y*2^149 = (C*x - y*2^44)*2^191 := by
  rw [show (2:Int)^191 = 2^105*2^86 by rw [← Int.pow_add], show (2:Int)^149 = 2^105*2^44 by rw [← Int.pow_add]]
  generalize (2:Int)^105 = A
  generalize (2:Int)^86 = B
  generalize (2:Int)^44 = D
  grind

/-- The same sum as a rational number. -/
theorem grid_value {a b n q k : Int} (h : (a + b)*n - q*2^149 = k*2^191) :
    (b:Rat)/2^149*((n:Rat)/2^149) + ((a:Rat)/2^149*((n:Rat)/2^149) - (q:Rat)/2^149) = (k:Rat)/2^107 := by
  obtain ⟨p, hp⟩ : ∃ p : Int, p = 2^149 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Int, t = 2^191 := ⟨_, rfl⟩
  have cp : (p:Rat) = 2^149 := by rw [hp]; decide +kernel
  have ct : (t:Rat) = 2^191 := by rw [ht]; decide +kernel
  have e : (p:Rat)*p = 2^107*t := by rw [cp, ct]; decide +kernel
  have p0 : (p:Rat) ≠ 0 := by rw [cp]; decide +kernel
  have r0 : (2:Rat)^107 ≠ 0 := by decide +kernel
  rw [← hp, ← ht] at h
  have c : (((a + b)*n - q*p : Int) : Rat) = ((k*t : Int) : Rat) := by rw [h]
  simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add] at c
  rw [← cp]
  clear cp ct hp ht h
  generalize (2:Rat)^107 = R at *
  generalize (p:Rat) = P at *
  generalize (t:Rat) = T at *
  generalize (a:Rat) = a at *
  generalize (b:Rat) = b at *
  generalize (n:Rat) = n at *
  generalize (q:Rat) = q at *
  generalize (k:Rat) = k at *
  grind

/-- The low word of the product is not zero. -/
theorem low_word {n : W} (fn : finite n) (lo : 1/2^10 ≤ rv n) (hi : rv n ≤ 2^10) :
    let z := fmaf 0x32a57060#32 n (fmaf 0x3fb8aa3b#32 n (fneg (fmul 0x3fb8aa3b#32 n)))
    finite z ∧ val z ≠ 0 := by
  obtain ⟨f1, f2, -, -, -, -, -, -, sum, r1, r2⟩ := rate_words
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have p0 : 1/2^10 ≤ rv 0x3fb8aa3b#32*rv n := by
    have := Rat.mul_nonneg (show 0 ≤ rv 0x3fb8aa3b#32 - 1 by grind) (show 0 ≤ rv n by grind); grind
  have p1 : rv 0x3fb8aa3b#32*rv n ≤ 2^11 := by
    have := Rat.mul_nonneg (show 0 ≤ 2 - rv 0x3fb8aa3b#32 by grind) (show 0 ≤ rv n by grind); grind
  obtain ⟨g, near⟩ := mul_near (B := 2^11) f1 fn (by constructor <;> grind) (by decide +kernel)
  obtain ⟨g2, ex⟩ := prodError_exact f1 fn g (by grind) (by grind)
  have n0 : 0 < val n := by
    apply Rat.intCast_lt_intCast.mp
    unfold rv at lo
    have : (0:Rat) < 2^149 := by decide +kernel
    have : (0:Rat) < 1/2^10 := by decide +kernel
    push_cast; grind
  have ne := never_exact g n0
  have big : 1/2^40 ≤ rv (EFT.Lane.mul 0x3fb8aa3b#32 n) := by
    change Within (rv (EFT.Lane.mul 0x3fb8aa3b#32 n) - _) _ at near
    rw [hu] at near; unfold Within at near
    -- The error of the product is relative.
    have r := mul_near (a := 0x3fb8aa3b#32) (b := n) (B := rv 0x3fb8aa3b#32*rv n) f1 fn (by constructor <;> grind) (by grind)
    have r := r.2
    change Within (rv (EFT.Lane.mul 0x3fb8aa3b#32 n) - _) _ at r
    rw [hu] at r; unfold Within at r; grind
  obtain ⟨x, hx⟩ := dvd_of_large (show 1/2^40 ≤ rv n by grind)
  obtain ⟨y, hy⟩ := dvd_of_large big
  change finite (fmaf 0x3fb8aa3b#32 n (fneg (fmul 0x3fb8aa3b#32 n))) at g2
  change rv (fmaf 0x3fb8aa3b#32 n (fneg (fmul 0x3fb8aa3b#32 n))) = _ - rv (fmul 0x3fb8aa3b#32 n) at ex
  change val (fmul 0x3fb8aa3b#32 n) = _ at hy
  generalize fmaf 0x3fb8aa3b#32 n (fneg (fmul 0x3fb8aa3b#32 n)) = e at *
  generalize fmul 0x3fb8aa3b#32 n = q at *
  -- The exact sum is a nonzero multiple of `2^-107`.
  have grid : (val 0x3fb8aa3b#32 + val 0x32a57060#32)*val n - val q*2^149 =
      (((25380159564675 : Nat) : Int)*x - y*2^44)*2^191 := by
    rw [sum, hx, hy]; exact on_grid _ x y
  have nz : ((25380159564675 : Nat) : Int)*x - y*2^44 ≠ 0 := by
    intro z; rw [z, Int.zero_mul] at grid; exact ne (Int.sub_eq_zero.mp grid)
  have value : rv 0x32a57060#32*rv n + rv e = ((((25380159564675 : Nat) : Int)*x - y*2^44 : Int) : Rat)/2^107 := by
    rw [ex]; unfold rv; exact grid_value grid
  have away : 1/2^107 ≤ rv 0x32a57060#32*rv n + rv e ∨ rv 0x32a57060#32*rv n + rv e ≤ -(1/2^107) := by
    rw [value]
    generalize ((25380159564675 : Nat) : Int)*x - y*2^44 = k at *
    rcases Int.lt_or_gt_of_ne nz with h | h
    · right
      have : ((k:Int):Rat) ≤ ((-1:Int):Rat) := Rat.intCast_le_intCast.mpr (by omega)
      push_cast at this; grind
    · left
      have : ((1:Int):Rat) ≤ ((k:Int):Rat) := Rat.intCast_le_intCast.mpr (by omega)
      push_cast at this; grind
  have small : Within (rv 0x32a57060#32*rv n + rv e) (2^12) := by
    have l1 : 0 ≤ rv 0x32a57060#32 := by decide +kernel
    have l2 : rv 0x32a57060#32 ≤ 1 := by decide +kernel
    have := Rat.mul_nonneg l1 (show 0 ≤ rv n by grind)
    have := Rat.mul_nonneg (show 0 ≤ 1 - rv 0x32a57060#32 by grind) (show 0 ≤ rv n by grind)
    rw [ex]
    rw [hu] at near; unfold Within at *; constructor <;> grind
  have zero {z : W} (h : val z = 0) : rv z = 0 := by unfold rv; rw [h]; decide +kernel
  rcases away with a | a
  · obtain ⟨h1, h2⟩ := fma_near (B := rv 0x32a57060#32*rv n + rv e) f2 fn g2 (by constructor <;> grind)
      (by unfold Within at small; grind)
    refine ⟨h1, fun h => ?_⟩
    rw [zero h, hu] at h2; unfold Within at h2; grind
  · obtain ⟨h1, h2⟩ := fma_near (B := -(rv 0x32a57060#32*rv n + rv e)) f2 fn g2 (by constructor <;> grind)
      (by unfold Within at small; grind)
    refine ⟨h1, fun h => ?_⟩
    rw [zero h, hu] at h2; unfold Within at h2; grind

/-- **The two products are the same pair.** -/
theorem product_two {a : W} (fa : finite a) (lo : 1/2^10 ≤ rv a) (hi : rv a ≤ 2^8) :
    asif_df_mul_f ⟨0x4038aa3b#32, 0x33257060#32⟩ a =
      asif_df_mul ⟨0x3fb8aa3b#32, 0x32a57060#32⟩ ⟨fmul 0x40000000#32 a, 0x00000000#32⟩ := by
  have a0 : 0 < val a := by
    apply Rat.intCast_lt_intCast.mp
    unfold rv at lo
    have : (0:Rat) < 2^149 := by decide +kernel
    have : (0:Rat) < 1/2^10 := by decide +kernel
    push_cast; grind
  have size : (val a).natAbs ≤ 2^160 := by
    have := natAbs_le (B := 2^8) (w := a) (by constructor <;> grind)
    apply Rat.natCast_le_natCast.mp
    push_cast; grind
  obtain ⟨fn, vn⟩ := double fa size
  have rn : rv (fmul 0x40000000#32 a) = 2*rv a := by unfold rv; rw [vn]; push_cast; grind
  obtain ⟨f1, f2, f3, f4, e1, e2, p1, p2, -⟩ := rate_words
  obtain ⟨fz, nz⟩ := low_word fn (by rw [rn]; grind) (by rw [rn]; grind)
  have r1 := product_same f3 fa f1 fn (by omega) a0 p1 (by omega) (by rw [e1, vn]; grind)
  have r2 := product_same f4 fa f2 fn (by omega) a0 p2 (by omega) (by rw [e2, vn]; grind)
  dsimp only [asif_df_mul_f, asif_df_mul, asif_df_2prod]
  generalize fmul 0x40000000#32 a = n at *
  have h1 : fmul 0x4038aa3b#32 a = fmul 0x3fb8aa3b#32 n := by
    unfold fmul EFT.Lane.mul; rw [r1]
  have h2 (c : W) : fmaf 0x4038aa3b#32 a c = fmaf 0x3fb8aa3b#32 n c := by
    unfold fmaf EFT.Lane.fused Fused.fma; rw [r1]
  have h3 (c : W) : fmaf 0x33257060#32 a c = fmaf 0x32a57060#32 n c := by
    unfold fmaf EFT.Lane.fused Fused.fma; rw [r2]
  rw [h1, h2, h3]
  generalize fmaf 0x32a57060#32 n (fmaf 0x3fb8aa3b#32 n (fneg (fmul 0x3fb8aa3b#32 n))) = z at *
  have h4 : fmaf 0x3fb8aa3b#32 0x00000000#32 z = z := by
    have o : finite 0x00000000#32 ∧ val 0x00000000#32 = 0 := ⟨by unfold finite; decide, by decide +kernel⟩
    obtain ⟨g, v⟩ := fused_exact (y := val z) f1 o.1 fz (by rw [o.2]; grind) (fits fz)
    exact word_eq g fz v fun h => nz (v.symm.trans h)
  rw [h4]

/-- The magnitude of a word from `1/8` to 10. -/
theorem range {a : W} (h1 : 0x3e000000 ≤ a.toNat) (h2 : a.toNat < 0x41102cb4) : 1/8 ≤ rv a ∧ rv a ≤ 10 := by
  have v := val_code a
  rw [Nat.mod_eq_of_lt (by omega)] at v
  have lo : value F.n 0x3e000000 ≤ value F.n a.toNat := value_le.mpr h1
  have hi : value F.n a.toNat ≤ value F.n 0x41200000 := value_le.mpr (by omega)
  rw [show value F.n 0x3e000000 = 2^146 by decide +kernel] at lo
  rw [show value F.n 0x41200000 = 10*2^149 by decide +kernel] at hi
  have p := v.2.1 (by omega)
  have c1 := Rat.intCast_le_intCast.mpr (show (2^146 : Int) ≤ val a by omega)
  have c2 := Rat.intCast_le_intCast.mpr (show val a ≤ (10*2^149 : Int) by omega)
  rw [show ((2^146 : Int) : Rat) = 1/8*2^149 by decide +kernel] at c1
  rw [show ((10*2^149 : Int) : Rat) = 10*2^149 by decide +kernel] at c2
  unfold rv
  constructor <;> grind

/-- **The branch for ordinary inputs**, with the shared core. -/
theorem ordinary {x : W} (h1 : 0x39800000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x41102cb4)
    (soft : (x &&& 0x7fffffff#32) ∉ hardWords) :
    as_if_tanhf_cr x = (x &&& 0x80000000#32) ||| outcome (x &&& 0x7fffffff#32) := by
  rw [source h1 h2 soft]
  have m := mag_eq x
  generalize x &&& 0x7fffffff#32 = a at *
  unfold outcome
  by_cases c : a.toNat < 0x3e000000
  · rw [BitVec.ult, decide_eq_true (by exact c), cond_t, cond_t]
  · rw [BitVec.ult, decide_eq_false (by exact c), cond_f, cond_f]
    obtain ⟨r1, r2⟩ := range (a := a) (by omega) (by omega)
    have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
    unfold direct middle
    rw [core_rest, product_two fa (by grind) (by grind)]

end AsIf.Tanhf
