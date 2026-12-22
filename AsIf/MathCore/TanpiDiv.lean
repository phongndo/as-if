import AsIf.MathCore.AlgTools
import AsIf.MathCore.SincosNear

/-!
The error of the division of two pairs, relative to the numerator. `u` is about `2^-24`.
-/

namespace AsIf.Tanpi
open MathCore Real32 Model EFT.Lane Alg

set_option exponentiation.threshold 500

variable {a b c q x : W} {A B S T X e : Rat}

theorem add_near (fa : finite a) (fb : finite b) (h : Within (rv a + rv b) B) (hB : B ≤ 2^100) :
    finite (fadd a b) ∧ Within (rv (fadd a b) - (rv a + rv b)) (u*B + tiny) := by
  have := add_close fa fb hB h.1 h.2
  have c : Close (rv a + rv b) (rv (fadd a b)) B := this.2
  exact ⟨this.1, by constructor <;> unfold Close at c <;> grind⟩

theorem sub_near (fa : finite a) (fb : finite b) (h : Within (rv a - rv b) B) (hB : B ≤ 2^100) :
    finite (fsub a b) ∧ Within (rv (fsub a b) - (rv a - rv b)) (u*B + tiny) := by
  have := sub_close fa fb hB h.1 h.2
  have c : Close (rv a - rv b) (rv (fsub a b)) B := this.2
  exact ⟨this.1, by constructor <;> unfold Close at c <;> grind⟩

theorem mul_near (fa : finite a) (fb : finite b) (h : Within (rv a * rv b) B) (hB : B ≤ 2^100) :
    finite (fmul a b) ∧ Within (rv (fmul a b) - rv a * rv b) (u*B + tiny) := by
  have := mul_close fa fb hB h.1 h.2
  have c : Close (rv a * rv b) (rv (fmul a b)) B := this.2
  exact ⟨this.1, by constructor <;> unfold Close at c <;> grind⟩

theorem fma_near (fa : finite a) (fb : finite b) (fc : finite c)
    (h : Within (rv a * rv b + rv c) B) (hB : B ≤ 2^100) :
    finite (fmaf a b c) ∧ Within (rv (fmaf a b c) - (rv a * rv b + rv c)) (u*B + tiny) := by
  have := fused_close fa fb fc hB h.1 h.2
  have c : Close (rv a * rv b + rv c) (rv (fmaf a b c)) B := this.2
  exact ⟨this.1, by constructor <;> unfold Close at c <;> grind⟩

/-- `FastTwoSum` without a condition on the order: `T` bounds the second operand and `S` the sum. -/
theorem fast_near (fa : finite a) (fb : finite b) (hs : Within (rv a + rv b) S)
    (ht : Within (rv b) T) (big : S + 2*T + tiny ≤ 2^90) (S0 : 0 ≤ S) (T0 : 0 ≤ T) :
    let r := asif_df_fast2sum a b
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - (rv a + rv b)) (u*S + tiny) ∧
      Within (rv r.hi + rv r.lo - (rv a + rv b)) (u*T + (2+1/2^20)*u^2*S + 2*u^2*T + 3*tiny) ∧
      Within (rv r.lo) (u*S + 2*u*T + 3*u^2*S + 4*tiny) := by
  dsimp only [asif_df_fast2sum]
  have t0 : 0 ≤ tiny := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨f1, n1⟩ := add_near fa fb hs (by grind)
  generalize fadd a b = s at *
  obtain ⟨f2, n2⟩ := sub_near (B := T + (u*S + tiny)) f1 fa
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fsub s a = w at *
  obtain ⟨f3, n3⟩ := sub_near (B := (u*S + tiny) + (u*(T + (u*S + tiny)) + tiny)) fb f2
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fsub b w = e at *
  rw [hu] at *
  unfold Within at *
  refine ⟨f1, f3, n1, ?_, ?_⟩ <;> constructor <;> grind

/-- A product of a pair and a word. -/
theorem mulf_near {h l : W} (fh : finite h) (fl : finite l) (fq : finite q)
    (hp : Within (rv h * rv q) X) (hl : Within (rv l * rv q) (X/2^24)) (t : tiny ≤ X/2^70)
    (big : X ≤ 2^80) :
    let r := asif_df_mul_f ⟨h, l⟩ q
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv h * rv q) (5*u*X) ∧
      Within (rv r.lo) (101/100*u*X) ∧
      Within (rv r.hi + rv r.lo - (rv h * rv q + rv l * rv q)) (71/10*u^2*X) := by
  dsimp only [asif_df_mul_f, asif_df_2prod]
  have t0 : 0 ≤ tiny := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  obtain ⟨f1, n1⟩ := mul_near fh fq hp (by grind)
  generalize fmul h q = p at *
  have vn : rv (fneg p) = -rv p := rv_neg p
  obtain ⟨f2, n2⟩ := fma_near (c := fneg p) (B := u*X + tiny) fh fq (finite_neg f1)
    (by rw [vn]; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  rw [vn] at n2
  generalize fmaf h q (fneg p) = e at *
  obtain ⟨f3, n3⟩ := fma_near (c := e) (B := X/2^24 + (u*X + tiny) + (u*(u*X+tiny) + tiny)) fl fq f2
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fmaf l q e = d at *
  have r := fast_near (S := X + 5*u*X) (T := 201/100*u*X) f1 f3
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  dsimp only at r
  generalize asif_df_fast2sum p d = r at *
  generalize rv h * rv q = P at *
  generalize rv l * rv q = L at *
  obtain ⟨g1, g2, r1, r2, r3⟩ := r
  rw [hu] at *
  unfold Within at *
  refine ⟨g1, g2, ?_, ?_, ?_⟩ <;> constructor <;> grind

/-- `TwoSum` is exact. -/
theorem two_near (fa : finite a) (fb : finite b) (ha : Within (rv a) (2^90)) (hb : Within (rv b) (2^90))
    (hs : Within (rv a + rv b) S) :
    let r := asif_df_2sum a b
    finite r.hi ∧ finite r.lo ∧ rv r.hi + rv r.lo = rv a + rv b ∧ Within (rv r.lo) (u*S + tiny) := by
  have s := add_near (B := 2^91) fa fb (by unfold Within at *; constructor <;> grind) (by decide +kernel)
  have n := add_close (B := 2^91) fa fb (by decide +kernel) (by unfold Within at *; grind)
    (by unfold Within at *; grind)
  have e := Program.residual_exact fa fb (by unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind)
  have lo : (asif_df_2sum a b).lo = residual a b := rfl
  have hi : (asif_df_2sum a b).hi = add a b := rfl
  dsimp only
  rw [lo, hi]
  refine ⟨n.1, e.1, by rw [e.2]; grind, ?_⟩
  rw [e.2]
  by_cases big : S ≤ 2^100
  · have := (add_near fa fb hs big).2
    change Within (rv (add a b) - _) _ at this
    unfold Within at *
    constructor <;> grind
  · have := s.2
    change Within (rv (add a b) - _) _ at this
    have hu : u*2^91 ≤ u*S := Rat.mul_le_mul_of_nonneg_left (by grind) (by decide +kernel)
    unfold Within at *
    constructor <;> grind

/-- A sum of two pairs, when the high words may cancel. -/
theorem sum_near {ah al ch cl : W} {Z T : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite ch)
    (f4 : finite cl) (b1 : Within (rv ah) (2^80)) (b2 : Within (rv al) (2^80))
    (b3 : Within (rv ch) (2^80)) (b4 : Within (rv cl) (2^80))
    (hz : Within (rv ah + rv ch) Z) (ht : Within (rv al + rv cl) T) (Z0 : 0 ≤ Z) (T0 : 0 ≤ T)
    (Z1 : Z ≤ 2^82) (T1 : T ≤ 2^82) :
    let r := asif_df_add ⟨ah, al⟩ ⟨ch, cl⟩
    finite r.hi ∧ finite r.lo ∧ Within (rv r.lo) (2*u*Z + 6*u*T + 20*tiny) ∧
      Within (rv r.hi + rv r.lo - (rv ah + rv al + rv ch + rv cl))
        (2*u*T + 30*u^2*(Z+T) + 20*tiny) := by
  dsimp only [asif_df_add]
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have wide {x : Rat} (h : Within x (2^80)) : Within x (2^90) := h.mono (by decide +kernel)
  have s := two_near f1 f3 (wide b1) (wide b3) hz
  have t := two_near f2 f4 (wide b2) (wide b4) ht
  dsimp only at s t
  generalize asif_df_2sum ah ch = s at *
  generalize asif_df_2sum al cl = t at *
  obtain ⟨s1, s2, s3, s4⟩ := s
  obtain ⟨t1', t2, t3, t4⟩ := t
  obtain ⟨g1, n1⟩ := add_near (B := u*Z + tiny + (T + (u*T + tiny))) s2 t1'
    (by unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fadd s.lo t.hi = l1 at *
  have r := fast_near (S := Z + (u*Z+tiny) + (T + 3*u*T + 2*u*Z + 4*tiny))
    (T := T + 3*u*T + 2*u*Z + 4*tiny) s1 g1
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by rw [hu]; grind) (by rw [hu]; grind)
  dsimp only at r
  generalize asif_df_fast2sum s.hi l1 = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  obtain ⟨g2, n2⟩ := add_near (B := 5/4*u*Z + 5*u*T + 6*tiny) r2 t2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind) (by rw [hu]; grind)
  generalize fadd r.lo t.lo = l2 at *
  have q := fast_near (S := 3/2*(Z + T) + 8*tiny) (T := 3/2*u*Z + 6*u*T + 8*tiny) r1 g2
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu] at *; unfold Within at *; constructor <;> grind)
    (by rw [hu]; grind) (by grind) (by rw [hu]; grind)
  dsimp only at q
  generalize asif_df_fast2sum r.hi l2 = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := q
  rw [hu] at *
  unfold Within at *
  refine ⟨q1, q2, ?_, ?_⟩ <;> constructor <;> grind

/-! ### Bounds relative to a word, scaled by `y` -/

theorem thin {p r : Int} (h : 2^24*p.natAbs ≤ r.natAbs) (y : Rat) {B : Rat}
    (w : Within (y*(r:Rat)) B) : Within (y*(p:Rat)) (B/2^24) := by
  have c {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  have key : ((2^24:Int) : Rat) = 2^24 := by decide +kernel
  have k : (∀ x : Int, ((2^24*x : Int) : Rat) = 2^24*(x:Rat)) := fun x => by
    rw [Rat.intCast_mul, key]
  unfold Within at *
  rcases Int.le_total 0 r with pos | neg
  · have a := c (show 2^24*p ≤ r by omega)
    have b := c (show -r ≤ 2^24*p by omega)
    rw [k] at a b
    rw [Rat.intCast_neg] at b
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
    · have := Rat.mul_le_mul_of_nonneg_left a hy
      have := Rat.mul_le_mul_of_nonneg_left b hy
      constructor <;> grind
    · have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ -y by grind)
      have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ -y by grind)
      constructor <;> grind
  · have a := c (show 2^24*p ≤ -r by omega)
    have b := c (show r ≤ 2^24*p by omega)
    rw [k] at a b
    rw [Rat.intCast_neg] at a
    rcases Rat.le_total (a := 0) (b := y) with hy | hy
    · have := Rat.mul_le_mul_of_nonneg_left a hy
      have := Rat.mul_le_mul_of_nonneg_left b hy
      constructor <;> grind
    · have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ -y by grind)
      have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ -y by grind)
      constructor <;> grind

theorem scaled (y : Rat) (w : W) : y*rv w = y/2^149*(val w : Rat) := by unfold rv; grind

theorem thin_word {l h : W} (s : 2^24*(val l).natAbs ≤ (val h).natAbs) (y : Rat) {B : Rat}
    (w : Within (y*rv h) B) : Within (y*rv l) (B/2^24) := by
  rw [scaled] at w ⊢; exact thin s _ w

/-- `|r| ≤ |p|` for two words, from bounds after scaling. -/
theorem order_of {p r : W} {y : Rat} (y0 : y ≠ 0) (small : Within (y*rv p) e)
    (big : e < y*rv r ∨ y*rv r < -e) : (val p).natAbs ≤ (val r).natAbs := by
  apply Nat.le_of_not_lt
  intro lt
  simp only [scaled] at small big
  have z0 : y/2^149 ≠ 0 := by grind
  generalize y/2^149 = z at *
  have c {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  unfold Within at small
  rcases Int.le_total 0 (val p) with pos | neg
  · have a := c (show val r ≤ val p by omega)
    have b := c (show -val p ≤ val r by omega)
    rw [Rat.intCast_neg] at b
    rcases Rat.le_total (a := 0) (b := z) with hy | hy
    · have := Rat.mul_le_mul_of_nonneg_left a hy
      have := Rat.mul_le_mul_of_nonneg_left b hy
      grind
    · have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ -z by grind)
      have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ -z by grind)
      grind
  · have a := c (show val r ≤ -val p by omega)
    have b := c (show val p ≤ val r by omega)
    rw [Rat.intCast_neg] at a
    rcases Rat.le_total (a := 0) (b := z) with hy | hy
    · have := Rat.mul_le_mul_of_nonneg_left a hy
      have := Rat.mul_le_mul_of_nonneg_left b hy
      grind
    · have := Rat.mul_le_mul_of_nonneg_left a (show 0 ≤ -z by grind)
      have := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ -z by grind)
      grind

/-- An addition, relative to its result. -/
theorem add_scaled (fa : finite a) (fb : finite b) (hs : finite (fadd a b)) (y : Rat)
    (w : Within (y*rv a + y*rv b) B) :
    Within (y*rv (fadd a b)) (B*(1+1/2^23)) ∧
      Within (y*rv (fadd a b) - (y*rv a + y*rv b)) (B*(1+1/2^23)/2^24) := by
  have r := rn_error (fadd_rn fa fb hs)
  generalize fadd a b = s at *
  -- The error relative to the sum itself.
  have r' : (2^24-1)*(val a + val b - val s).natAbs ≤ (val a + val b).natAbs := by omega
  have B0 : 0 ≤ B := by unfold Within at w; grind
  have w' : Within (y/2^149*((val a + val b : Int):Rat)) B := by
    rw [Rat.intCast_add]; rw [scaled, scaled] at w; unfold Within at *; constructor <;> grind
  have half : Within (y/2^149*((val a + val b - val s : Int):Rat)) (B/2^23) := by
    have := thin (p := (val a + val b - val s)) (r := 2*(val a + val b)) (by omega) (y/2^149) (B := 2*B)
      (by rw [Rat.intCast_mul, show ((2:Int):Rat) = 2 from rfl]; unfold Within at *; constructor <;> grind)
    exact this.mono (by grind)
  have e : y*rv s = (y*rv a + y*rv b) - y/2^149*((val a + val b - val s : Int):Rat) := by
    rw [scaled, scaled, scaled, Rat.intCast_sub, Rat.intCast_add]; grind
  have top : Within (y*rv s) (B*(1+1/2^23)) := by
    rw [e]; unfold Within at *; constructor <;> grind
  refine ⟨top, ?_⟩
  have t := thin (p := (val a + val b - val s)) (r := val s) r (y/2^149) (by rw [← scaled]; exact top)
  have e2 : y*rv s - (y*rv a + y*rv b) = -(y/2^149*((val a + val b - val s : Int):Rat)) := by
    rw [e]; grind
  rw [e2]
  exact t.neg

/-- `TwoSum` and `FastTwoSum`, relative to the result. -/
theorem pair_scaled {r : DF} {A : Rat} (p : Pair (val a + val b) r) (y : Rat)
    (w : Within (y*rv a + y*rv b) A) :
    rv r.hi + rv r.lo = rv a + rv b ∧ Within (y*rv r.hi) (A*(1+1/2^23)) ∧
      Within (y*rv r.lo) (A*(1+1/2^23)/2^24) := by
  have s : rv r.hi + rv r.lo = rv a + rv b := by
    have := congrArg (fun z : Int => (z:Rat)) p.sum
    rw [Rat.intCast_add, Rat.intCast_add] at this
    unfold rv
    grind
  have small := p.small
  have A0 : 0 ≤ A := by unfold Within at w; grind
  have lo : Within (y*rv r.lo) (A/2^23) := by
    have := thin (p := val r.lo) (r := 2*(val r.hi + val r.lo)) (by omega) (y/2^149) (B := 2*A) (by
      rw [Rat.intCast_mul, Rat.intCast_add, show ((2:Int):Rat) = 2 from rfl]
      have : y*(rv r.hi + rv r.lo) = y*rv a + y*rv b := by rw [s]; grind
      unfold rv at this w
      unfold Within at *; constructor <;> grind)
    rw [scaled]
    exact this.mono (by grind)
  have hi : Within (y*rv r.hi) (A*(1+1/2^23)) := by
    have : y*(rv r.hi + rv r.lo) = y*rv a + y*rv b := by rw [s]; grind
    unfold Within at *; constructor <;> grind
  exact ⟨s, hi, thin_word small y hi⟩

/-! ### Division -/

theorem nat_of_rv {n m k : Nat} {x : Int} {y : Int} (hx : Within ((x:Rat)/2^149) (2^n))
    (hy : 1/2^m ≤ (y:Rat)/2^149 ∨ (y:Rat)/2^149 ≤ -(1/2^m)) (h : n + m ≤ k) :
    x.natAbs ≤ y.natAbs*2^k := by
  have p : (0:Rat) < 2^149 := by decide +kernel
  have pm : (0:Rat) < 2^m := Rat.pow_pos (by decide)
  have pn : (0:Rat) < 2^n := Rat.pow_pos (by decide)
  have a1 : (x.natAbs:Rat) ≤ 2^n*2^149 := by
    unfold Within at hx
    have e : ((x.natAbs : Nat) : Rat) = x ∨ ((x.natAbs : Nat) : Rat) = -x := by
      rcases Int.le_total 0 x with h | h
      · left; rw [← Rat.intCast_natCast]; congr 1; omega
      · right; rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega
    generalize (2:Rat)^149 = Q at *
    generalize (2:Rat)^n = N at *
    have c : Q*((x:Rat)/Q) = x := by grind
    have h1 := Rat.mul_le_mul_of_nonneg_left hx.1 (Rat.le_of_lt p)
    have h2 := Rat.mul_le_mul_of_nonneg_left hx.2 (Rat.le_of_lt p)
    rcases e with e | e <;> rw [e] <;> grind
  have a2 : 2^149 ≤ (y.natAbs:Rat)*2^m := by
    have e : ((y.natAbs : Nat) : Rat) = y ∨ ((y.natAbs : Nat) : Rat) = -y := by
      rcases Int.le_total 0 y with h | h
      · left; rw [← Rat.intCast_natCast]; congr 1; omega
      · right; rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega
    have pos : (0:Rat) ≤ (y.natAbs:Nat) := Rat.natCast_nonneg
    generalize ((y.natAbs:Nat):Rat) = W at *
    generalize (2:Rat)^149 = Q at *
    generalize (2:Rat)^m = M at *
    have c : Q*M*((y:Rat)/Q) = y*M := by grind
    have d : Q*M*(1/M) = Q := by grind
    have qm := Rat.mul_pos p pm
    rcases hy with h | h
    · have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt qm)
      rw [c, d] at this
      have ym : W*M = y*M ∨ W*M = -(y*M) := by rcases e with e | e <;> rw [e] <;> grind
      have := Rat.mul_nonneg pos (Rat.le_of_lt pm)
      grind
    · have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt qm)
      rw [c, Rat.mul_neg, d] at this
      have ym : W*M = y*M ∨ W*M = -(y*M) := by rcases e with e | e <;> rw [e] <;> grind
      have := Rat.mul_nonneg pos (Rat.le_of_lt pm)
      grind
  have a3 := Rat.mul_le_mul_of_nonneg_left a2 (Rat.le_of_lt pn)
  have a4 : (x.natAbs:Rat) ≤ ((y.natAbs*2^(n+m) : Nat):Rat) := by
    rw [Rat.natCast_mul, Rat.natCast_pow, show ((2:Nat):Rat) = 2 from rfl, Sincos.two_pow]
    grind
  exact Nat.le_trans (Rat.natCast_le_natCast.mp a4)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

theorem quot_near {Y : Rat} (fa : finite a) (fb : finite b) (hx : Within (rv a) X)
    (hy : Within (rv b) Y) (xs : X ≤ 2^40) (away : 1/2^40 ≤ rv b ∨ rv b ≤ -(1/2^40)) :
    finite (fdiv a b) ∧
      Within (rv b*rv (fdiv a b) - rv a) ((X + Y/2^126)/(2^24-1)) := by
  have nb : val b ≠ 0 := fun h => by
    unfold rv at away
    rw [h, show ((0:Int):Rat)/2^149 = 0 by decide +kernel] at away
    rcases away with h | h
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
  have n := fdiv_near fa fb nb (nat_of_rv (n := 40) (m := 40) (hx.mono xs) away (by decide))
  refine ⟨n.1, ?_⟩
  have n := n.2
  generalize fdiv a b = q at *
  have e : ((2^149 : Nat) : Int) = 2^149 := by decide
  rw [e] at n
  have m : (val b).natAbs*(val q).natAbs = (val b*val q).natAbs := (Int.natAbs_mul _ _).symm
  rw [Nat.mul_add, m] at n
  have c {a b : Int} (h : a ≤ b) : (a:Rat) ≤ b := Rat.intCast_le_intCast.mpr h
  have k : ((2^149:Int) : Rat) = 2^149 := by decide +kernel
  have k' : ((2^24-1:Int) : Rat) = 2^24-1 := by decide +kernel
  have k2 : ((2^23:Int) : Rat) = 2^23 := by decide +kernel
  generalize hD : val b*val q - val a*2^149 = D at n
  generalize hP : val b*val q = P at n hD
  have hPr : rv b*rv q = (P:Rat)/2^298 := by rw [← hP, Rat.intCast_mul]; unfold rv; grind
  have hDr : rv b*rv q - rv a = (D:Rat)/2^298 := by
    rw [hPr, ← hD, Rat.intCast_sub, Rat.intCast_mul, k]; unfold rv; grind
  rw [hDr]
  -- `A` and `B` are the magnitudes.
  have key : (2^24-1)*D.natAbs ≤ (val a).natAbs*2^149 + (val b).natAbs*2^23 := by omega
  have ax : ∃ A : Int, (val a).natAbs = A ∧ (A:Rat)/2^149 ≤ X := by
    unfold Within rv at hx
    rcases Int.le_total 0 (val a) with h | h
    · exact ⟨val a, by omega, hx.2⟩
    · exact ⟨-val a, by omega, by rw [Rat.intCast_neg]; grind⟩
  have bx : ∃ A : Int, (val b).natAbs = A ∧ (A:Rat)/2^149 ≤ Y := by
    unfold Within rv at hy
    rcases Int.le_total 0 (val b) with h | h
    · exact ⟨val b, by omega, hy.2⟩
    · exact ⟨-val b, by omega, by rw [Rat.intCast_neg]; grind⟩
  obtain ⟨A, a1, a2⟩ := ax
  obtain ⟨B, b1, b2⟩ := bx
  have h1 := c (show (2^24-1)*D ≤ A*2^149 + B*2^23 by omega)
  have h2 := c (show (2^24-1)*(-D) ≤ A*2^149 + B*2^23 by omega)
  rw [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, k, k', k2] at h1 h2
  rw [Rat.intCast_neg] at h2
  unfold Within
  constructor <;> grind

/-- One digit of the quotient and the remainder. -/
theorem step_near {ah al bh bl : W} {L : Rat} (f1 : finite ah) (f2 : finite al) (f3 : finite bh)
    (f4 : finite bl) (hx : Within (rv ah) X) (hl : Within (rv al) L) (L0 : 0 ≤ L) (LX : L ≤ X)
    (x0 : 1/2^70 ≤ X) (x1 : X ≤ 2^21) (hy : Within (rv bh) (2^20))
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

theorem unscale {y x B : Rat} (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (h : Within (y*x) B) :
    Within x (B*2^40) := by
  unfold Within at *
  rcases Rat.le_total (a := 0) (b := x) with hx | hx
  · have B0 : 0 ≤ B := by grind
    rcases away with a | a
    · have := Rat.mul_le_mul_of_nonneg_right a hx
      constructor <;> grind
    · have := Rat.mul_le_mul_of_nonneg_right a hx
      constructor <;> grind
  · have B0 : 0 ≤ B := by grind
    rcases away with a | a
    · have := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ -x by grind)
      constructor <;> grind
    · have := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ -x by grind)
      constructor <;> grind

/-- The sum of the three digits. `y` is the high word of the divisor. -/
theorem digits_near {q1 q2 q3 : W} {y : Rat} (f1 : finite q1) (f2 : finite q2) (f3 : finite q3)
    (away : 1/2^40 ≤ y ∨ y ≤ -(1/2^40)) (x1 : X ≤ 2^21)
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
    (x0 : 1/2^40 ≤ X) (x1 : X ≤ 2^20) (hy : Within (rv b.hi) (2^20))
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

end AsIf.Tanpi
