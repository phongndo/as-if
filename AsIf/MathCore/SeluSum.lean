import AsIf.MathCore.LogNormPdfMain
import AsIf.MathCore.Expm1Far

/-!
The product of a constant of three words with a binary32 number, rounded once: `asif_selu_mul3_rto`.
Values are in units of `2^-149`.
-/

namespace AsIf.Selu
open MathCore EFT EFT.Lane Alg Grid Fused
open LogNormPdf (two pair_bound add_bound rto_wide round_scaled low_bound)

set_option exponentiation.threshold 700
set_option maxRecDepth 100000

/-- Numbers up to the largest finite one do not overflow. -/
theorem no_overflow_wide {x : Int} (h : x.natAbs ≤ 2^277 - 2^253) : ¬Overflow F x := by
  have top : value F.n (F.inf-1) = 2^277 - 2^253 := by decide +kernel
  have := round_mono F (d := 1) (e := 1) (a := x.natAbs) (b := value F.n (F.inf-1)) (by decide)
    (by decide) (by rw [top]; omega)
  have e := round_exact F (d := 1) (by decide) (show F.inf-1 ≤ F.inf by decide)
  rw [Nat.one_mul] at e
  rw [e] at this
  unfold Overflow
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt this (by decide))

/-- A product that is a multiple of the smallest number is the exact sum of its two words. -/
theorem product {c x : W} {y : Int} (fc : finite c) (fx : finite x) (e : val c*val x = 2^149*y)
    (h : y.natAbs ≤ 2^277 - 2^253) : Pair y (asif_df_2prod c x) := by
  have sc : Product.scale F = 2^149 := by decide
  have rd : round F (Product.scale F) (val c * val x).natAbs = round F 1 y.natAbs := by
    rw [e, Int.natAbs_mul, sc]; exact round_scaled _
  have safe : round F 1 y.natAbs < F.inf := by
    have n := no_overflow_wide h
    unfold Overflow at n
    have := (round_correct F (show 0 < 1 by decide) y.natAbs).1
    omega
  have fp : finite (fmul c x) := (mul_result fc fx).iff.mpr (by rw [rd]; exact safe)
  have r := product_result fc fx fp
  have ex := r.exact.mpr ⟨y, by rw [e, sc]; rfl⟩
  refine ⟨fp, r.low, ?_, ?_⟩
  · rw [e, sc] at ex
    exact (Int.eq_of_mul_eq_mul_left (by decide) ex).symm
  · obtain ⟨-, mag, pos, neg⟩ := r.product
    rw [rd] at mag
    exact ⟨safe, mag, fun _ => pos (by rw [e]; omega), fun _ => neg (by rw [e]; omega)⟩

/-- `c0 + c1 + c2` is a constant between 1 and 2 with 75 bits or so. -/
structure Words (c0 c1 c2 : W) : Prop where
  f0 : finite c0
  f1 : finite c1
  f2 : finite c2
  h0 : ∃ m : Int, val c0 = m*2^126 ∧ 2^23 ≤ m ∧ m < 2^24
  h1 : ∃ m : Int, val c1 = m*2^100 ∧ m.natAbs ≤ 2^25
  h2 : (val c2).natAbs ≤ 2^99

/-- The two leading words of the product, and the third. -/
def top (c0 c1 x : W) : DF :=
  asif_df_2sum (asif_df_2prod c0 x).hi (asif_df_2sum (asif_df_2prod c0 x).lo (asif_df_2prod c1 x).hi).hi
def tail (c0 c1 c2 x : W) : W :=
  fadd (fmaf c2 x (asif_df_2prod c1 x).lo) (asif_df_2sum (asif_df_2prod c0 x).lo (asif_df_2prod c1 x).hi).lo

/-- The sum that `asif_selu_mul3_rto` rounds. -/
def total (c0 c1 c2 x : W) : Int := val (top c0 c1 x).hi + val (top c0 c1 x).lo + val (tail c0 c1 c2 x)

theorem fused_near {a b c : W} (ha : finite a) (hb : finite b) (hc : finite c)
    (h : (val a * val b + val c * 2^149).natAbs ≤ 2^425) : finite (fmaf a b c) ∧
      2^24*(val a * val b + val c * 2^149 - 2^149*val (fmaf a b c)).natAbs ≤ 2^149*(val (fmaf a b c)).natAbs + 2^172 := by
  have sc : (Product.scale F : Int) = 2^149 := by decide
  obtain ⟨f, r⟩ := fused_close ha hb hc (by rw [sc]; exact h)
  refine ⟨f, ?_⟩
  have bd := r.bound
  have m := r.mag
  rw [sc] at bd m
  rw [show Product.scale F = 2^149 by decide] at bd m
  rcases Real32.spacing_le (round F (2^149) (val a * val b + val c * 2^149).natAbs) with one | le
  · rw [one] at bd; omega
  · omega

/-- The three words, for `|x| ≥ 2^-71`. -/
structure Front (c0 c1 c2 x : W) : Prop where
  pair : Pair (val (top c0 c1 x).hi + val (top c0 c1 x).lo) (top c0 c1 x)
  size : (val x).natAbs ≤ 2*(val (top c0 c1 x).hi + val (top c0 c1 x).lo).natAbs
  size' : (val (top c0 c1 x).hi + val (top c0 c1 x).lo).natAbs ≤ 3*(val x).natAbs
  fin : finite (tail c0 c1 c2 x)
  thin : 2^43*(val (tail c0 c1 c2 x)).natAbs ≤ (val x).natAbs
  near : 2^66*(2^149*total c0 c1 c2 x - val x*(val c0 + val c1 + val c2)).natAbs ≤ 2^149*(val x).natAbs

theorem front {c0 c1 c2 x : W} (w : Words c0 c1 c2) (fx : finite x) (low : 2^78 ≤ (val x).natAbs)
    (hi : (val c0).natAbs*(val x).natAbs ≤ 2^149*(2^277 - 2^270)) : Front c0 c1 c2 x := by
  obtain ⟨f0, f1, f2, ⟨m0, h0, m0a, m0b⟩, ⟨m1, h1, m1b⟩, h2⟩ := w
  -- `x` is a multiple of `2^55`.
  obtain ⟨Z, hZ⟩ : ∃ Z, val x = 2^55*Z := by
    obtain ⟨n, s, e, n24, -, -⟩ := mantissa fx
    have s55 : 55 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have p := Nat.pow_le_pow_right (show 0 < 2 by decide) (show s ≤ 54 by omega)
      have := Nat.mul_le_mul (show n ≤ 2^24-1 by omega) p
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le s55
    have e' : (val x).natAbs = 2^55*(n*2^k) := by
      rw [e, Nat.pow_add]; generalize 2^k = K; grind
    rcases Int.natAbs_eq (val x) with c | c
    · exact ⟨(n*2^k : Nat), by omega⟩
    · exact ⟨-(n*2^k : Nat), by omega⟩
  have xb : (val x).natAbs ≤ 2^278 := by
    have : 2^149 ≤ (val c0).natAbs := by rw [h0]; omega
    have := Nat.mul_le_mul_right (val x).natAbs this
    omega
  have e0 : val c0*val x = 2^149*(m0*2^32*Z) := by rw [h0, hZ]; grind
  have e1 : val c1*val x = 2^149*(m1*2^6*Z) := by rw [h1, hZ]; grind
  have a0 : 2^149*(m0*2^32*Z).natAbs = (val c0).natAbs*(val x).natAbs := by
    rw [← Int.natAbs_mul, e0, Int.natAbs_mul (2^149)]; rfl
  have a1 : 2^149*(m1*2^6*Z).natAbs = (val c1).natAbs*(val x).natAbs := by
    rw [← Int.natAbs_mul, e1, Int.natAbs_mul (2^149)]; rfl
  have a2 : (val c2*val x).natAbs ≤ 2^99*(val x).natAbs := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ h2
  have b0 : 2^149*(val x).natAbs ≤ (val c0).natAbs*(val x).natAbs ∧
      (val c0).natAbs*(val x).natAbs ≤ 2^150*(val x).natAbs :=
    ⟨Nat.mul_le_mul_right _ (by rw [h0]; omega), Nat.mul_le_mul_right _ (by rw [h0]; omega)⟩
  have b1 : (val c1).natAbs*(val x).natAbs ≤ 2^125*(val x).natAbs :=
    Nat.mul_le_mul_right _ (by rw [h1]; omega)
  rw [← a0] at hi b0
  rw [← a1] at b1
  have goal : val x*(val c0 + val c1 + val c2) = 2^149*(m0*2^32*Z) + 2^149*(m1*2^6*Z) + val c2*val x := by
    rw [← e0, ← e1]; grind
  have p := product f0 fx e0 (by omega)
  have q := product f1 fx e1 (by omega)
  clear e0 e1 a0 a1 h0 h1 m0a m0b m1b hZ
  generalize m0*2^32*Z = T0 at *
  generalize m1*2^6*Z = T1 at *
  have t0 : (val x).natAbs ≤ T0.natAbs ∧ T0.natAbs ≤ 2*(val x).natAbs ∧ T0.natAbs ≤ 2^277 - 2^270 := by
    clear b1 a2 xb low h2; omega
  have t1 : 2^24*T1.natAbs ≤ (val x).natAbs := by clear b0 a2 hi xb low t0 h2; omega
  clear b0 b1 hi h2
  suffices h : Pair (val (top c0 c1 x).hi + val (top c0 c1 x).lo) (top c0 c1 x) ∧
      (val x).natAbs ≤ 2*(val (top c0 c1 x).hi + val (top c0 c1 x).lo).natAbs ∧
      (val (top c0 c1 x).hi + val (top c0 c1 x).lo).natAbs ≤ 3*(val x).natAbs ∧
      finite (tail c0 c1 c2 x) ∧ 2^43*(val (tail c0 c1 c2 x)).natAbs ≤ (val x).natAbs ∧
      2^66*(2^149*(val (top c0 c1 x).hi + val (top c0 c1 x).lo + val (tail c0 c1 c2 x)) -
        (2^149*T0 + 2^149*T1 + val c2*val x)).natAbs ≤ 2^149*(val x).natAbs by
    obtain ⟨h1, h2, h6, h3, h4, h5⟩ := h
    exact ⟨h1, h2, h6, h3, h4, by rw [goal]; exact h5⟩
  clear goal
  unfold top tail
  generalize asif_df_2prod c0 x = p' at *
  generalize asif_df_2prod c1 x = q' at *
  have psum := p.sum
  have qsum := q.sum
  have ps := p.small
  have qs := q.small
  have pl : 2^22*(val p'.lo).natAbs ≤ (val x).natAbs := by clear q qsum qs a2 low xb t1 p; omega
  have ql : 2^47*(val q'.lo).natAbs ≤ (val x).natAbs ∧ 2^23*(val q'.hi).natAbs ≤ (val x).natAbs := by
    clear p psum ps a2 low xb t0 pl q; omega
  have s := two p.lo q.hi (by clear psum qsum ps qs a2 low t0 t1; omega)
  generalize asif_df_2sum p'.lo q'.hi = s' at *
  have ssum := s.sum
  have ss := s.small
  have sl : 2^45*(val s'.lo).natAbs ≤ (val x).natAbs ∧ 2^21*(val s'.hi).natAbs ≤ (val x).natAbs := by
    clear psum qsum ps qs a2 low t0 t1 xb p q s; omega
  obtain ⟨ff, fe⟩ := fused_near f2 fx q.lo (by
    clear psum qsum ps qs low t0 t1 p q s ss ssum sl pl; omega)
  generalize fmaf c2 x q'.lo = f at *
  have fb : 2^46*(val f).natAbs ≤ (val x).natAbs ∧
      2^67*(val c2*val x + val q'.lo*2^149 - 2^149*val f).natAbs ≤ 2^149*(val x).natAbs := by
    clear psum qsum ps qs t0 t1 p q s ss ssum sl pl xb
    generalize val c2*val x = N at *
    constructor <;> omega
  clear fe a2
  obtain ⟨fw, w1, w2⟩ := add_bound ff s.lo (by clear psum qsum ps qs low t0 t1 p q s ss ssum pl; omega) rfl
  generalize fadd f s'.lo = w at *
  have wb : 2^43*(val w).natAbs ≤ (val x).natAbs ∧ 2^67*(val f + val s'.lo - val w).natAbs ≤ (val x).natAbs := by
    clear psum qsum ps qs low t0 t1 p q s ss ssum pl xb ql; omega
  clear w1 w2
  -- The sum of the two high words.
  have big : (val p'.hi + val s'.hi).natAbs ≤ 2^277 - 2^253 ∧ (val x).natAbs ≤ 2*(val p'.hi + val s'.hi).natAbs ∧
      (val p'.hi + val s'.hi).natAbs ≤ 3*(val x).natAbs := by
    clear qsum ps qs low t1 p q s ss ssum fb wb ql; omega
  have ft : finite (fadd p'.hi s'.hi) := (add_result p.hi s.hi).iff.mpr (no_overflow_wide big.1)
  have er := rn_error (fadd_rn p.hi s.hi ft)
  have ft' : finite (fadd (fadd p'.hi s'.hi) (fneg p'.hi)) := fadd_finite ft (finite_neg p.hi) (by
    rw [show val (fneg p'.hi) = -val p'.hi from neg_val _]
    clear psum qsum ps qs low t0 t1 p q s ss ssum fb wb ql pl; omega)
  have t := pair_2sum p.hi s.hi ft ft'
  clear er ft ft'
  generalize asif_df_2sum p'.hi s'.hi = t' at *
  have tsum := t.sum
  refine ⟨by rw [tsum]; exact t, by rw [tsum]; exact big.2.1, by rw [tsum]; exact big.2.2, fw, wb.1, ?_⟩
  generalize val c2*val x = N at *
  have d : 2^149*(val t'.hi + val t'.lo + val w) - (2^149*T0 + 2^149*T1 + N) =
      -((N + val q'.lo*2^149 - 2^149*val f) + 2^149*(val f + val s'.lo - val w)) := by
    clear ps qs t0 t1 p q s ss fb ql pl sl t wb big low xb; omega
  rw [d, Int.natAbs_neg]
  have := Int.natAbs_add_le (N + val q'.lo*2^149 - 2^149*val f) (2^149*(val f + val s'.lo - val w))
  have e : (2^149*(val f + val s'.lo - val w)).natAbs = 2^149*(val f + val s'.lo - val w).natAbs := by
    rw [Int.natAbs_mul]; rfl
  rw [e] at this
  replace fb := fb.2
  replace wb := wb.2
  clear ps qs t0 t1 p q s ss ql pl sl t big low xb d e psum qsum ssum tsum
  omega

/-- **One rounding of the product.** -/
theorem total_round {c0 c1 c2 x : W} (f : Front c0 c1 c2 x) (low : 2^78 ≤ (val x).natAbs) (hx : (val x).natAbs ≤ 2^278) :
    (asif_selu_mul3_rto c0 c1 c2 x).toNat = round F 1 (total c0 c1 c2 x).natAbs +
      (if total c0 c1 c2 x < 0 then 2^31 else 0) ∧ total c0 c1 c2 x ≠ 0 := by
  obtain ⟨p, size, size', fw, thin, -⟩ := f
  have s := p.small
  have r := rto_wide (a := (top c0 c1 x).hi) (b := (top c0 c1 x).lo) (c := tail c0 c1 c2 x) p.hi p.lo fw
    (by clear p; omega) (by clear p; omega) (by clear p; omega)
  exact ⟨r.2.1, r.1⟩

end AsIf.Selu
