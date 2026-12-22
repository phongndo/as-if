import AsIf.MathCore.Log2Link
import AsIf.MathCore.Log2Points

/-! The reduced argument is exact, and the unrounded result is close to the polynomial. -/

namespace AsIf.Log2
open Program MathCore EFT EFT.Lane EFT.Product Real32 Model Model.Model LogTools Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- All registers are finite for a significand in `[1,2]` and a reciprocal in `[1/2,1]`. -/
theorem reduction_analysis : analyze (2^90) reduction [(3*2^159, 2^159), (3*2^158, 2^158)]
    (fun _ => true) = true := by decide +kernel

theorem rv_unit (w : W) : rv w*unit = ((val w*2^11 : Int) : Rat) := by
  unfold rv unit; push_cast; grind

theorem within_int {n : Int} {r : Nat} (h : n.natAbs ≤ r) : Within (n:Rat) r := by
  have a := Rat.intCast_le_intCast.mpr (show -(r:Int) ≤ n by omega)
  have b := Rat.intCast_le_intCast.mpr (show n ≤ (r:Int) by omega)
  rw [Rat.intCast_neg, Rat.intCast_natCast] at a
  rw [Rat.intCast_natCast] at b
  exact ⟨a, b⟩

theorem inside_of {w : W} (fw : finite w) {c : Int} {r : Nat} (h : (val w*2^11 - c).natAbs ≤ r) :
    finite w ∧ Within (rv w*unit - c) r := by
  refine ⟨fw, ?_⟩
  rw [rv_unit, ← Rat.intCast_sub]
  exact within_int h

theorem scale_F : ((scale F : Nat) : Int) = 2^149 := by decide +kernel

/-- `z = s*c - 1` is a sum of two words, when it is small and has at most 32 bits. -/
theorem reduce_exact {s c : W} (fs : finite s) (fc : finite c) {M I : Nat} (hs : val s = M*2^126)
    (hc : val c = I*2^141) (M1 : 2^23 ≤ M) (M2 : M ≤ 2^24) (I1 : 128 ≤ I) (I2 : I ≤ 256)
    (near : ((M*I : Nat) - 2^31 : Int).natAbs ≤ 77*2^18) :
    let R := run reduction [s, c]
    finite (get R 8) ∧ finite (get R 10) ∧
      val (get R 8) + val (get R 10) = ((M*I : Nat) - 2^31 : Int)*2^118 ∧
      (val (get R 8)).natAbs ≤ 77*2^136 ∧ (val (get R 10)).natAbs ≤ 2^119 := by
  have ins : Inside [s, c] [(3*2^159, 2^159), (3*2^158, 2^158)] :=
    ⟨inside_of fs (by rw [hs]; omega), inside_of fc (by rw [hc]; omega), trivial⟩
  obtain ⟨ρ, ms, bd, f, -⟩ := analyze_sound reduction_analysis (by decide) ins
  have fin (i : Nat) : finite (get (run reduction [s, c]) i) := (f.2 i).1
  clear f ins bd
  -- The registers.
  obtain ⟨m, em⟩ : ∃ m : W, m = 0xbf800000#32 := ⟨_, rfl⟩
  obtain ⟨p, e3⟩ : ∃ p, p = mul s c := ⟨_, rfl⟩
  obtain ⟨d, e4⟩ : ∃ d, d = prodError s c := ⟨_, rfl⟩
  obtain ⟨a, e5⟩ : ∃ a, a = add p m := ⟨_, rfl⟩
  obtain ⟨r, e6⟩ : ∃ r, r = residual p m := ⟨_, rfl⟩
  obtain ⟨b, e7⟩ : ∃ b, b = add r d := ⟨_, rfl⟩
  obtain ⟨h, e8⟩ : ∃ h, h = add a b := ⟨_, rfl⟩
  obtain ⟨t, e9⟩ : ∃ t, t = sub h a := ⟨_, rfl⟩
  obtain ⟨l, e10⟩ : ∃ l, l = sub b t := ⟨_, rfl⟩
  have regs : run reduction [s, c] = [s, c, m, p, d, a, r, b, h, t, l] := by
    rw [e10, e9, e8, e7, e6, e5, e4, e3, em]; rfl
  dsimp only
  rw [regs] at fin ⊢
  change finite h ∧ finite l ∧ val h + val l = _ ∧ (val h).natAbs ≤ _ ∧ (val l).natAbs ≤ _
  have fp : finite p := fin 3
  have fd : finite d := fin 4
  have fa : finite a := fin 5
  have fr : finite r := fin 6
  have fb : finite b := fin 7
  have fh : finite h := fin 8
  have ft : finite t := fin 9
  have fl : finite l := fin 10
  have fm : finite m := fin 2
  have vm : val m = -2^149 := by rw [em]; decide +kernel
  clear fin regs em
  have ra : RN F (val p + val m) (val a) := by rw [e5]; exact (add_result fp fm).spec (e5 ▸ fa)
  have rb : RN F (val r + val d) (val b) := by rw [e7]; exact (add_result fr fd).spec (e7 ▸ fb)
  have hh : RN F (val a + val b) (val h) := by rw [e8]; exact (add_result fa fb).spec (e8 ▸ fh)
  have rt : RN F (val h - val a) (val t) := by rw [e9]; exact (sub_result fh fa).spec (e9 ▸ ft)
  have rl : RN F (val b - val t) (val l) := by rw [e10]; exact (sub_result fb ft).spec (e10 ▸ fl)
  have x0 : val s*val c = (scale F : Int)*(((M*I : Nat) : Int)*2^118) := by
    rw [hs, hc, scale_F]; push_cast; grind
  -- The product.
  have hp := (mul_result fs fc).spec (e3 ▸ fp)
  have sum := (product_result fs fc (e3 ▸ fp)).exact.mpr ⟨_, x0⟩
  rw [← e3] at hp
  rw [← e3, ← e4] at sum
  have gap := hp.bound
  have pos := hp.pos (by rw [x0]; exact Int.mul_nonneg (by omega) (by omega))
  have mag := hp.mag
  have eq : val p + val d = ((M*I : Nat) : Int)*2^118 := by
    rw [x0] at sum
    exact (Int.eq_of_mul_eq_mul_left (by rw [scale_F]; decide) sum).symm
  have gap : 2*(val d).natAbs ≤ spacing F.n (round F (scale F) (val s*val c).natAbs) := by
    have part : val s*val c - (scale F : Int)*val p = (scale F : Int)*val d := by rw [sum]; grind
    rw [part, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_left_comm] at gap
    exact Nat.le_of_mul_le_mul_left gap (positive F)
  generalize round F (scale F) (val s*val c).natAbs = i at *
  generalize M*I = X at *
  clear hp sum hs hc x0
  have mag : value F.n i = (val p).natAbs := mag
  have big : 2^23 ≤ i := by
    apply Nat.le_of_not_lt
    intro lt
    rw [value_low (by omega)] at mag
    rw [show spacing F.n i = 1 by
      unfold spacing; rw [F_n, Nat.div_eq_of_lt lt]] at gap
    omega
  have grid : ∃ E k : Nat, spacing F.n i = 2^E ∧ val p = k*2^E ∧ 2^23 ≤ k ∧ k < 2^24 := by
    refine ⟨i/2^23-1, 2^23 + i%2^23, rfl, ?_, by omega, by omega⟩
    rw [value_fields big] at mag
    have pos : 0 ≤ val p := pos
    have : ((2^23 + i % 2^23 : Nat) : Int)*2^(i/2^23-1) =
        (((2^23 + i%2^23)*2^(i/2^23-1) : Nat) : Int) := by
      rw [Int.natCast_mul, Int.natCast_pow]; rfl
    omega
  obtain ⟨E, k, eS, ep, k1, k2⟩ := grid
  rw [eS] at gap
  have E1 : 120 ≤ E := by
    apply Nat.le_of_not_lt
    intro lt
    have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show E ≤ 119 by omega)
    have b := Nat.mul_le_mul (Nat.le_of_lt k2) a
    have : val p = ((k*2^E : Nat) : Int) := by rw [ep, Int.natCast_mul, Int.natCast_pow]; rfl
    omega
  have E2 : E ≤ 130 := by
    apply Nat.le_of_not_lt
    intro lt
    have a := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 131 ≤ E by omega)
    have b := Nat.mul_le_mul k1 a
    have c := Nat.mul_le_mul_right (2^E) k1
    have : val p = ((k*2^E : Nat) : Int) := by rw [ep, Int.natCast_mul, Int.natCast_pow]; rfl
    omega
  have P1 := Nat.pow_le_pow_right (show 0 < 2 by decide) E1
  have P2 := Nat.pow_le_pow_right (show 0 < 2 by decide) E2
  have dvd : ((2^E : Nat) : Int) ∣ val p + val m := by
    rw [vm]
    refine Int.dvd_add ⟨k, by rw [ep]; push_cast; grind⟩ ?_
    refine (Int.dvd_neg).mpr ?_
    exact_mod_cast Nat.pow_dvd_pow 2 (show E ≤ 149 by omega)
  clear ep k1 k2 E1 E2 mag big pos
  have top : value F.n (F.inf-1) = (2^24-1)*2^253 := by decide +kernel
  -- The difference is exact, so the residual is zero.
  have va : val a = val p + val m := ra.exact
    (fits_of_multiple (i := i) (by rw [eS]; exact dvd) (by rw [eS, F_n, vm]; omega)
      (by rw [top, vm]; omega))
  rw [← va] at dvd
  clear eS
  generalize 2^E = P at *
  have vr : val r = 0 := by
    have b (w : W) (h : (val w).natAbs ≤ 2^150) : -2^98 ≤ rv w ∧ rv w ≤ 2^98 := by
      have l : ((-2^150 : Int) : Rat) ≤ val w := Rat.intCast_le_intCast.mpr (by omega)
      have u : (val w : Rat) ≤ ((2^150 : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
      unfold rv; push_cast at l u
      constructor <;> grind
    have := (residual_exact fp fm (b p (by omega)) (b m (by omega))).2
    rw [← e6, ← e5] at this
    unfold rv at this
    have z : ((val r : Int) : Rat) = ((val p + val m - val a : Int) : Rat) := by push_cast; grind
    have := Rat.intCast_inj.mp z
    omega
  have vb : val b = val d := by
    have := rb.exact (by rw [vr, Int.zero_add]; exact fits fd)
    rw [vr, Int.zero_add] at this
    exact this
  have total : val a + val b = ((X : Int) - 2^149/2^118)*2^118 := by omega
  -- The last sum.
  have done : val h + val l = val a + val b := by
    by_cases z : val a = 0
    · have h1 : val h = val a + val b := hh.exact (by rw [z, Int.zero_add]; exact fits fb)
      have h2 : val t = val h - val a := rt.exact (by
        rw [z, Int.sub_zero]; exact fits fh)
      have h3 : val l = val b - val t := rl.exact (by
        rw [show val b - val t = 0 by omega]; exact Fits.zero F)
      omega
    · obtain ⟨q, hq⟩ := dvd
      have : (P : Int) ≤ (val a).natAbs := by
        have q0 : 1 ≤ q.natAbs := by
          apply Nat.one_le_iff_ne_zero.mpr
          intro h; rw [Int.natAbs_eq_zero.mp h, Int.mul_zero] at hq; exact z hq
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        exact_mod_cast Nat.le_mul_of_pos_right P q0
      exact (fastTwoSum (fits fa) (fits fb) (by omega) hh rt rl).2
  have cap : (val h).natAbs ≤ 77*2^136 := hh.cap (m := 77) (w := 136) (by decide) (by omega)
  refine ⟨fh, fl, by omega, cap, ?_⟩
  have err := hh.error
  have hm := hh.mag
  have hm : value F.n (round F 1 (val a + val b).natAbs) = (val h).natAbs := hm
  have err : 2*(val a + val b - val h).natAbs ≤ spacing F.n (round F 1 (val a + val b).natAbs) := err
  rcases spacing_le (round F 1 (val a + val b).natAbs) with s | s <;> omega

/-! The tables. -/

/-- The table entries are finite and in range, the sum of both words of `-log2(I/256)` has an error
of at most `2^-50`, and the cell keeps `z` small. -/
def tableOk (j : Nat) : Bool :=
  let c := ASIF_LOG2_INVC.getD j 0
  let hi := ASIF_LOG2_HI.getD j 0
  let lo := ASIF_LOG2_LO.getD j 0
  let I := reciprocals.getD j 0
  decide (c.toNat % F.sign < F.inf) && decide (hi.toNat % F.sign < F.inf) &&
    decide (lo.toNat % F.sign < F.inf) && decide (val c = I*2^141) && decide (128 ≤ I ∧ I ≤ 256) &&
    decide ((val hi*2^11 - 2^159).natAbs ≤ 2^159) && decide ((val lo*2^11 - 0).natAbs ≤ 2^135) &&
    decide (((val hi + val lo)*2^11 - table.getD j 0*2^60).natAbs ≤ 2^110) &&
    decide (2^31 ≤ (2^23+cellLo j)*I + 77*2^18) && decide ((2^23+cellHi j)*I ≤ 2^31 + 77*2^18)

theorem tables : (List.range 65).all tableOk = true := by decide +kernel

/-- `t` and `I` are the exact table entries of cell `j`. -/
structure Cell (j : Nat) (c hi lo : W) (I : Nat) (t : Int) : Prop where
  fc : finite c
  fhi : finite hi
  flo : finite lo
  vc : val c = I*2^141
  I1 : 128 ≤ I
  I2 : I ≤ 256
  hi_in : (val hi*2^11 - 2^159).natAbs ≤ 2^159
  lo_in : (val lo*2^11 - 0).natAbs ≤ 2^135
  sum : ((val hi + val lo)*2^11 - t*2^60).natAbs ≤ 2^110
  left : 2^31 ≤ (2^23+cellLo j)*I + 77*2^18
  right : (2^23+cellHi j)*I ≤ 2^31 + 77*2^18

theorem cell {j : Nat} (h : j < 65) : Cell j (ASIF_LOG2_INVC.getD j 0) (ASIF_LOG2_HI.getD j 0)
    (ASIF_LOG2_LO.getD j 0) (reciprocals.getD j 0) (table.getD j 0) := by
  have := List.all_eq_true.mp tables j (List.mem_range.mpr h)
  simp only [tableOk, Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, h⟩, i⟩, k⟩ := this
  exact ⟨a, b, c, d, e.1, e.2, f, g, h, i, k⟩

/-! The polynomial. -/

theorem raised_series (X : Int) (l : List Int) (i : Nat) (h : i + l.length ≤ 12) :
    (Poly.eval (raised i l) X : Rat) = 2^(448-31*i)*series l ((X:Rat)/2^31) := by
  induction l generalizing i with
  | nil => simp [raised, Poly.eval, series]
  | cons c l ih =>
    rw [List.length_cons] at h
    simp only [raised, Poly.eval, series]
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ih (i+1) (by omega), Rat.intCast_pow]
    have a : (2:Rat)^(448-31*i) = 2^(348-31*i)*2^100 := by rw [← rat_pow_add]; congr 1; omega
    have b : (2:Rat)^(448-31*i) = 2^(448-31*(i+1))*2^31 := by rw [← rat_pow_add]; congr 1; omega
    rw [Rat.mul_add]
    congr 1
    · rw [a]; push_cast; grind
    · rw [b]; grind

theorem eval_line (j : Nat) (m : Nat) : Poly.eval (line j) m = table.getD j 0*2^348 +
    Poly.eval (raised 0 coeffs) ((((2^23+m)*reciprocals.getD j 0 : Nat) : Int) - 2^31) := by
  unfold line
  rw [Poly.eval_add, Sweep.eval_move, eval_stretch, Sweep.eval_move]
  have e : ((reciprocals.getD j 0 : Nat) : Int)*((m : Int) + 2^23) + -2^31 =
      (((2^23+m)*reciprocals.getD j 0 : Nat) : Int) - 2^31 := by
    rw [Int.natCast_mul, Int.natCast_add]; grind
  rw [e, Poly.eval, Poly.eval, Int.mul_zero, Int.add_zero]

/-! The C code between the decoding and the last addition. -/

/-- The reduced argument for the significand `s` and the reciprocal `c`. -/
def reduceC (s c : W) : DF := asif_df_add_f (asif_df_2prod s c) (fneg 0x3f800000#32)

def significand (m : Nat) : W := BitVec.ofNat 32 (0x3f800000+m)

/-- The unrounded result. -/
def sumC (j m : Nat) (e : W) : DF :=
  tailC (bodyC (reduceC (significand m) (ASIF_LOG2_INVC.getD j 0)))
    ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ e

theorem reduce_eq (s c : W) :
    reduceC s c = ⟨get (run reduction [s, c]) 8, get (run reduction [s, c]) 10⟩ := rfl

theorem significand_val {m : Nat} (h : m < 2^23) :
    finite (significand m) ∧ val (significand m) = ((2^23+m : Nat) : Int)*2^126 := by
  have t : (significand m).toNat = 0x3f800000+m := toNat_small (by omega)
  refine ⟨by unfold finite; rw [t, F_sign, F_inf]; omega, ?_⟩
  have c := val_code (significand m)
  rw [t, Nat.mod_eq_of_lt (by omega), value_fields (by omega),
    show (0x3f800000+m)/2^23-1 = 126 by omega, show (0x3f800000+m)%2^23 = m by omega] at c
  have := c.2.1 (by omega)
  omega

theorem near_center {j m : Nat} (hj : j < 65) (lo : cellLo j ≤ m) (hi : m < cellHi j) :
    (((2^23+m)*reciprocals.getD j 0 : Nat) - 2^31 : Int).natAbs ≤ 77*2^18 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, left, right⟩ := cell hj
  generalize reciprocals.getD j 0 = I at *
  have a := Nat.mul_le_mul_right I (show 2^23+cellLo j ≤ 2^23+m by omega)
  have b := Nat.mul_le_mul_right I (show 2^23+m ≤ 2^23+cellHi j by omega)
  omega

/-- **The unrounded result is close to the polynomial.** -/
theorem sum_near {j m a : Nat} (hj : j < 65) (ha : 17 ≤ a) (lo : cellLo j ≤ m) (hi : m < cellHi j) {e : Int} {w : W}
    (fw : finite w) (vw : val w = e*2^149) {x : Int × Nat} (hx : x ∈ exponents (25-a))
    (he : (e*2^160 - x.1).natAbs ≤ x.2) :
    let s := sumC j m w
    finite s.hi ∧ finite s.lo ∧ ((val s.hi + val s.lo)*((2^299 : Nat) : Int) -
      (Poly.eval (line j) m + e*2^448)).natAbs + 2^368 < margin a := by
  have m23 : m < 2^23 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  have near := near_center hj lo hi
  obtain ⟨fc, fhi, flo, vc, I1, I2, hi_in, lo_in, sum, left, right⟩ := cell hj
  obtain ⟨fs, vs⟩ := significand_val m23
  rw [eval_line]
  unfold sumC margin
  rw [reduce_eq]
  generalize significand m = s at *
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize ASIF_LOG2_HI.getD j 0 = h at *
  generalize ASIF_LOG2_LO.getD j 0 = l at *
  generalize reciprocals.getD j 0 = I at *
  generalize table.getD j 0 = t at *
  obtain ⟨f8, f10, zs, z1, z2⟩ := reduce_exact fs fc vs vc (by omega) (by omega) I1 I2 near
  generalize get (run reduction [s, c]) 8 = u at *
  generalize get (run reduction [s, c]) 10 = v at *
  generalize (((2^23+m)*I : Nat) - 2^31 : Int) = X at *
  obtain ⟨g1, g2, p1, p2, pn⟩ := body_near (a := u) (b := v)
    ⟨inside_of f8 (by omega), inside_of f10 (by omega), trivial⟩
  rw [body_eq]
  dsimp only
  generalize get (run body [u, v]) 107 = p at *
  generalize get (run body [u, v]) 109 = q at *
  have ins : Inside [p, q, h, l, w] (wide x.1 x.2) := by
    refine ⟨⟨g1, ?_⟩, ⟨g2, ?_⟩, inside_of fhi hi_in, inside_of flo lo_in, inside_of fw ?_, trivial⟩
    · rwa [show rv p*unit - ((0:Int) : Rat) = rv p*unit by rw [Rat.intCast_zero]; grind]
    · rwa [show rv q*unit - ((0:Int) : Rat) = rv q*unit by rw [Rat.intCast_zero]; grind]
    · rw [vw]; omega
  obtain ⟨k1, k2, tn⟩ := tail_near (by omega) hx ins
  rw [tail_eq]
  dsimp only
  generalize get (run tail [p, q, h, l, w]) 20 = y at *
  generalize get (run tail [p, q, h, l, w]) 22 = z at *
  refine ⟨k1, k2, ?_⟩
  -- Collect the errors as rational numbers.
  have arg : rv u + rv v = (X:Rat)/2^31 := by
    have : ((val u + val v : Int) : Rat) = ((X*2^118 : Int) : Rat) := congrArg _ zs
    unfold rv
    push_cast at this
    grind
  rw [arg] at pn
  have tab : Within ((rv h + rv l - (t:Rat)/2^100)*unit) (2^110 : Nat) := by
    have w := within_int sum
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_pow,
      Rat.intCast_pow] at w
    rwa [show (rv h + rv l - (t:Rat)/2^100)*unit =
      ((val h : Rat) + val l)*((2:Int) : Rat)^11 - t*((2:Int) : Rat)^60 by
        unfold rv unit; rw [show ((2:Int) : Rat) = 2 from rfl]; grind]
  have ser := raised_series X coeffs 0 (by decide)
  have ev : rv w = e := by unfold rv; rw [vw]; push_cast; grind
  rw [ev] at tn
  have all := (tn.add pn).add tab
  generalize series coeffs ((X:Rat)/2^31) = f at *
  generalize Poly.eval (raised 0 coeffs) X = P at *
  generalize gaps.getD (25-a) 0 = g at *
  clear tn pn tab arg zs z1 z2 near k1 k2 ins p1 p2 g1 g2 f8 f10 he hx sum left right hi_in lo_in vs vc
  have K : ((((val y + val z)*((2^299 : Nat) : Int) - (t*2^348 + P + e*2^448) : Int)) : Rat) =
      2^288*((rv y + rv z - (rv p + rv q + (rv h + rv l) + e))*unit + (rv p + rv q - f)*unit +
        (rv h + rv l - (t:Rat)/2^100)*unit) := by
    have a1 : (2:Rat)^299 = 2^288*2^11 := rat_pow_add 2 288 11
    have a2 : (2:Rat)^348 = 2^288*2^60 := rat_pow_add 2 288 60
    have a3 : (2:Rat)^448 = 2^288*2^160 := rat_pow_add 2 288 160
    rw [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_add, Rat.intCast_add, Rat.intCast_add,
      Rat.intCast_mul, Rat.intCast_mul, ser, Rat.intCast_natCast, Rat.natCast_pow, Rat.intCast_pow,
      Rat.intCast_pow]
    change _*(2:Rat)^299 - (_*(2:Rat)^348 + (2:Rat)^448*_ + _*(2:Rat)^448) = _
    rw [a1, a2, a3]
    unfold rv unit
    generalize (2:Rat)^288 = K
    grind
  -- Back to integers.
  generalize (val y + val z)*((2^299 : Nat) : Int) - (t*2^348 + P + e*2^448) = d at *
  have bound : Within (d:Rat) (((g + 3*2^109 + 2^110)*2^288 : Nat) : Rat) := by
    rw [K, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_add, Rat.natCast_add]
    have k0 := pow_two_pos 288
    change Within _ (_*(2:Rat)^288)
    generalize (2:Rat)^288 = k at *
    have a := Rat.mul_le_mul_of_nonneg_left all.1 (Rat.le_of_lt k0)
    have b := Rat.mul_le_mul_of_nonneg_left all.2 (Rat.le_of_lt k0)
    constructor <;> grind
  obtain ⟨N, hN⟩ : ∃ N, N = (g + 3*2^109 + 2^110)*2^288 := ⟨_, rfl⟩
  rw [← hN] at bound
  have low : -(N : Int) ≤ d := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_neg, Rat.intCast_natCast]; exact bound.1
  have high : d ≤ (N : Int) := by
    apply Rat.intCast_le_intCast.mp
    rw [Rat.intCast_natCast]; exact bound.2
  omega

end AsIf.Log2
