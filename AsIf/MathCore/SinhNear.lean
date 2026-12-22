import AsIf.MathCore.SinhMain

/-! The error of `as_if_sinhf_cr` for `|x| ≤ 1/2`. -/

namespace AsIf.Hyp
open MathCore Real32 Model EFT EFT.Lane Tanpi Grid

set_option exponentiation.threshold 500

/-- The exact square of a word with `2^-20 ≤ |a| ≤ 2^-n`, as a normalized pair. -/
theorem square_pair {a : W} (fa : finite a) (lo : 2^129 ≤ (val a).natAbs) {n : Nat} (n4 : n ≤ 10)
    (hi : (val a).natAbs ≤ 2^(149-n)) :
    finite (fmul a a) ∧ finite (fmaf a a (fneg (fmul a a))) ∧
      rv (fmul a a) + rv (fmaf a a (fneg (fmul a a))) = rv a*rv a ∧
      2^24*(val (fmaf a a (fneg (fmul a a)))).natAbs ≤ (val (fmul a a)).natAbs ∧
      (val (fmul a a)).natAbs ≤ 2^(149-2*n) := by
  have sz : (val a*val a).natAbs ≤ 2^149*2^(149-2*n) := by
    rw [Int.natAbs_mul, ← Nat.pow_add, show 149 + (149-2*n) = (149-n) + (149-n) by omega, Nat.pow_add]
    exact Nat.mul_le_mul hi hi
  have code : ∃ i, i < F.inf ∧ value F.n i = 2^(149-2*n) := by
    have all : ((List.range 11).all fun n => decide (((127-2*n)*2^23 < F.inf) ∧
        value F.n ((127-2*n)*2^23) = 2^(149-2*n))) = true := by decide +kernel
    exact ⟨_, of_decide_eq_true (List.all_eq_true.mp all n (List.mem_range.mpr (by omega)))⟩
  obtain ⟨i, i1, i2⟩ := code
  have r := mul_result fa fa
  have top : round F (Product.scale F) (val a*val a).natAbs ≤ i := by
    rw [← round_exact F (d := Product.scale F) (by decide) (Nat.le_of_lt i1)]
    exact round_mono F (by decide) (by decide) (Nat.mul_le_mul_left _ (by rw [i2]; exact sz))
  have fp : finite (mul a a) := r.iff.mpr (by omega)
  have q := r.spec fp
  have hiB : (val (mul a a)).natAbs ≤ 2^(149-2*n) := by
    rw [← q.mag, ← i2]; exact value_le.mpr top
  have res := product_result fa fa fp
  have big : (2^86 : Int) ∣ val a := by
    obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
    apply Int.natAbs_dvd_natAbs.mp
    rw [e]
    have : 86 ≤ s := by
      apply Nat.le_of_not_lt
      intro lt
      have : m*2^s ≤ 2^24*2^85 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 this) m
  obtain ⟨x, hx⟩ := big
  have eq := res.exact.mpr ⟨2^23*x*x, by
    rw [hx]
    change _ = (2^149 : Int)*_
    grind⟩
  refine ⟨fp, res.low, ?_, ?_, hiB⟩
  · have eq : ((val a * val a : Int) : Rat) = ((2^149 * (val (mul a a) + val (prodError a a)) : Int) : Rat) :=
      congrArg _ eq
    change rv (mul a a) + rv (prodError a a) = _
    unfold rv
    push_cast at eq
    grind
  · have b := q.bound
    have m := q.mag
    generalize round F (Product.scale F) _ = j at b m
    rw [eq, show ((Product.scale F : Nat) : Int) = 2^149 by decide,
      show (2:Int)^149*(val (mul a a) + val (prodError a a)) - 2^149*val (mul a a) = 2^149*val (prodError a a) by grind,
      Int.natAbs_mul, show ((2:Int)^149).natAbs = 2^149 by decide, show Product.scale F = 2^149 by decide] at b
    have large : 2^109*2^149 ≤ (val a*val a).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.le_trans (by decide) (Nat.mul_le_mul lo lo)
    rw [eq, show ((Product.scale F : Nat) : Int) = 2^149 by decide, Int.natAbs_mul,
      show ((2:Int)^149).natAbs = 2^149 by decide] at large
    change 2^24*(val (prodError a a)).natAbs ≤ (val (mul a a)).natAbs
    by_cases small : j < 2^23
    · rw [value_low (by omega)] at m
      rw [spacing, F_n, Nat.div_eq_of_lt small] at b
      omega
    · rw [value_fields (by omega)] at m
      rw [spacing, F_n] at b
      generalize 2^(j/2^23 - 1) = P at *
      have : 2^23*P ≤ (2^23 + j%2^23)*P := Nat.mul_le_mul_right _ (by omega)
      omega

end AsIf.Hyp

namespace AsIf.Sinh
open MathCore Real32 Model Program EFT EFT.Lane Grid Hyp Tanpi
open AsIf.Exp2 (series)

/-- The operations of `tail`. The square is in registers 0 and 1, the result in registers 57 and 59. -/
def program : List Op := [
  .const 0x2f309231#32, .const 0x32d7322b#32, .fused 0 2 3, .const 0x3638ef1d#32, .fused 0 4 5,
  .const 0x39500d01#32, .const 0xac3fcbfd#32, .mul 0 6, .twoSum 7 9, .add 11 8, .add 10 12,
  .sub 13 10, .sub 12 14, .const 0x3c088889#32, .const 0xafeeeeef#32, .mul 13 0, .neg 18,
  .fused 13 0 19, .fused 15 0 20, .fused 13 1 21, .add 18 22, .sub 23 18, .sub 22 24,
  .twoSum 16 23, .twoSum 17 25, .add 27 28, .add 26 30, .sub 31 26, .sub 30 32, .add 33 29,
  .add 31 34, .sub 35 31, .sub 34 36, .const 0x3e2aaaab#32, .const 0xb1aaaaab#32, .mul 35 0,
  .neg 40, .fused 35 0 41, .fused 37 0 42, .fused 35 1 43, .add 40 44, .sub 45 40, .sub 44 46,
  .twoSum 38 45, .twoSum 39 47, .add 49 50, .add 48 52, .sub 53 48, .sub 52 54, .add 55 51,
  .add 53 56, .sub 57 53, .sub 56 58]

/-- `1/(2i+3)!` in units of `2^-100`. -/
def coeffs : List Nat := [211275100038038233582783867563, 10563755001901911679139193378,
  251517976235759801884266509, 3493305225496663915059257, 31757320231787853773266, 203572565588383678034]

theorem analysis : check (2^90) program (start 158 134)
    (close (2^90) (320*2^106) (2^160*18/100) 53 56 57 coeffs) = true := by decide +kernel

/-- The same for squares of at most `1/16`. -/
theorem analysis' : check (2^90) program (start 156 132)
    (close (2^90) (70*2^106) (2^160*18/100) 53 56 57 coeffs) = true := by decide +kernel

theorem tail_eq (y : DF) : tail y =
    ⟨get (run program [y.hi, y.lo]) 57, get (run program [y.hi, y.lo]) 59⟩ := by
  obtain ⟨h, l⟩ := y
  dsimp only
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  have h0 : h = get (run program [h, l]) 0 := (get_run program (l := [h, l]) (show 0 < 2 by decide)).symm
  have h1 : l = get (run program [h, l]) 1 := (get_run program (l := [h, l]) (show 1 < 2 by decide)).symm
  have c := consts_run (p := program) (l := [h, l])
  rw [show [h, l].length = 2 from rfl] at s c
  generalize run program [h, l] = R at *
  subst h0 h1
  simp only [program, Consts, width, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at s
  simp only [tail, asif_df_add, asif_df_mul, asif_df_add_f, asif_df_fast2sum, asif_df_2prod, s]

theorem tail_bound {y : DF} (fh : finite y.hi) (fl : finite y.lo) {E e gap : Nat}
    (hh : Within (rv y.hi) (2^E/2^160)) (hl : Within (rv y.lo) (2^e/2^160))
    (ok : check (2^90) program (start E e) (close (2^90) gap (2^160*18/100) 53 56 57 coeffs) = true) :
    Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (18/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - series coeffs (rv y.hi + rv y.lo)) ((gap : Rat)/2^160) := by
  obtain ⟨h, l⟩ := y
  dsimp only at *
  have s := steps_run (p := program) (l := [h, l])
    (by rw [show [h, l].length = 2 from rfl]; decide)
  rw [show [h, l].length = 2 from rfl] at s
  have key := tail_sound (E := E) (e := e) (b := 58) (c := 59) fh fl hh hl ok
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
    (by generalize run program [h, l] = R at *
        simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and] at s; simp only [s])
  rw [tail_eq]
  dsimp only
  clear s
  generalize get (run program [h, l]) 57 = a at *
  generalize get (run program [h, l]) 59 = c at *
  exact ⟨key.1, key.2.1.mono (by decide +kernel), key.2.2⟩

/-- The error of the tail in units of `2^-48`. -/
def tailError (a : W) : Rat := if (val a).natAbs ≤ 2^147 then 110/100 else 5

/-- The square and the tail. -/
theorem tail_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148) :
    let y := asif_df_2prod a a
    (finite y.hi ∧ finite y.lo ∧ rv y.hi + rv y.lo = rv a*rv a ∧ 2^24*(val y.lo).natAbs ≤ (val y.hi).natAbs) ∧
      Exp.Pair (tail y).hi (tail y).lo ∧ Within (rv (tail y).hi) (18/100) ∧
      Within (rv (tail y).hi + rv (tail y).lo - series coeffs (rv a*rv a)) (tailError a/2^48) := by
  dsimp only
  have lo' : 2^129 ≤ (val a).natAbs := Nat.le_trans (by decide) lo
  have go {n E gap : Nat} (n4 : n ≤ 10) (hi : (val a).natAbs ≤ 2^(149-n)) (hE : E = 160 - 2*n)
      (ok : check (2^90) program (start E (E-24)) (close (2^90) gap (2^160*18/100) 53 56 57 coeffs) = true)
      (room : (gap:Rat)/2^160 ≤ tailError a/2^48) :
      (finite (asif_df_2prod a a).hi ∧ finite (asif_df_2prod a a).lo ∧
        rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a ∧
        2^24*(val (asif_df_2prod a a).lo).natAbs ≤ (val (asif_df_2prod a a).hi).natAbs) ∧
      Exp.Pair (tail (asif_df_2prod a a)).hi (tail (asif_df_2prod a a)).lo ∧
      Within (rv (tail (asif_df_2prod a a)).hi) (18/100) ∧
      Within (rv (tail (asif_df_2prod a a)).hi + rv (tail (asif_df_2prod a a)).lo - series coeffs (rv a*rv a))
        (tailError a/2^48) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := square_pair fa lo' n4 hi
    have b1 := Exp.rv_bound s5
    have b2 := Exp.rv_bound (w := fmaf a a (fneg (fmul a a))) (e := 125-2*n) (by
      have c := Nat.pow_add 2 24 (125-2*n)
      rw [show 24 + (125-2*n) = 149-2*n by omega] at c
      omega)
    have k {i : Nat} : (2:Rat)^(i+11)/2^160 = 2^i/2^149 := by
      have e := congrArg (fun n : Nat => (n : Rat)) (Nat.pow_add 2 i 11)
      push_cast at e
      rw [e]
      have : (2:Rat)^160 = 2^149*2^11 := by decide +kernel
      rw [this]
      generalize (2:Rat)^i = z
      have : (0:Rat) < 2^149 := by decide +kernel
      grind
    have t := tail_bound (y := asif_df_2prod a a) (E := E) (e := E-24) s1 s2
      (by rw [show E = (149-2*n)+11 by omega, k]; exact b1)
      (by rw [show E-24 = (125-2*n)+11 by omega, k]; exact b2) ok
    refine ⟨⟨s1, s2, s3, s4⟩, t.1, t.2.1, ?_⟩
    have t := t.2.2
    rw [show rv (asif_df_2prod a a).hi + rv (asif_df_2prod a a).lo = rv a*rv a from s3] at t
    exact t.mono room
  by_cases h : (val a).natAbs ≤ 2^147
  · exact go (n := 2) (E := 156) (by decide) h rfl analysis'
      (by unfold tailError; rw [ite_eq_left h]; decide +kernel)
  · exact go (n := 1) (E := 158) (by decide) hi rfl analysis
      (by unfold tailError; rw [ite_eq_right h]; decide +kernel)

/-- `delta a` is `a^3` times the series, up to `(3.7 + tailError a)/2^48` of `a^3`. -/
theorem delta_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 ≤ rv a) :
    finite (delta a).hi ∧ finite (delta a).lo ∧ Within (rv (delta a).hi) (19/100*(rv a*rv a*rv a)) ∧
      Within (rv (delta a).lo) (22/100*(rv a*rv a*rv a)/2^24) ∧
      Within (rv (delta a).hi + rv (delta a).lo - rv a*rv a*rv a*series coeffs (rv a*rv a))
        ((37/10 + tailError a)/2^48*(rv a*rv a*rv a)) := by
  obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
  have eA : rv a = A := by rcases sign with e | e <;> grind
  obtain ⟨⟨s1, s2, s3, s4⟩, p, ph, ps⟩ := tail_near fa lo hi
  have T1 : tailError a ≤ 5 := by unfold tailError; split <;> decide +kernel
  have T0 : 0 ≤ tailError a := by unfold tailError; split <;> decide +kernel
  unfold delta
  rw [eA] at ps ⊢
  rw [eA] at s3
  generalize tailError a = E at *
  generalize asif_df_2prod a a = y at *
  generalize series coeffs (A*A) = q at *
  generalize tail y = t at *
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have AA : 1/2^26 ≤ A*A := by
    have := Rat.mul_nonneg (show 0 ≤ A - 1/2^13 by grind) (show 0 ≤ A + 1/2^13 by grind)
    grind
  have A3 : 1/2^39 ≤ A*A*A := by
    have := Rat.mul_nonneg (show 0 ≤ A*A - 1/2^26 by grind) (show 0 ≤ A by grind)
    grind
  have A4 : A*A*A ≤ 1 := by
    have := Rat.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ 1/2 - A by grind)
    have := Rat.mul_nonneg (show 0 ≤ A*A by grind) (show 0 ≤ 1/2 - A by grind)
    grind
  have Y0 : 0 ≤ A*A := by grind
  -- The words of the square.
  have r24 : Within (rv y.lo) (10001/10000*(A*A)/2^24) ∧ Within (rv y.hi) (10001/10000*(A*A)) := by
    have h := natAbs_cases (val y.lo)
    have k := natAbs_cases (val y.hi)
    have c := Rat.natCast_le_natCast.mpr s4
    push_cast at c
    have l0 : (0:Rat) ≤ ((val y.lo).natAbs : Nat) := Rat.natCast_nonneg
    have h0 : (0:Rat) ≤ ((val y.hi).natAbs : Nat) := Rat.natCast_nonneg
    unfold rv at s3 ⊢
    unfold Within
    rcases h with h | h <;> rcases k with k | k <;> rw [h] at c l0 <;> rw [k] at c h0 <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> grind
  obtain ⟨wl, wh⟩ := r24
  have up {z B : Rat} (h : Within z B) : Within (z*A) (B*A) := by
    have a := Rat.mul_le_mul_of_nonneg_right h.1 (show 0 ≤ A by grind)
    have b := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ A by grind)
    constructor <;> grind
  have m := mulf_near (X := 10001/10000*(A*A*A)) s1 s2 fa (by rw [eA]; exact (up wh).mono (by grind))
    (by rw [eA]; exact (up wl).mono (by grind)) (by grind) (by grind)
  rw [eA] at m
  dsimp only at m
  change let r := asif_df_mul_f y a
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv y.hi*A) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv y.hi*A + rv y.lo*A)) _ at m
  dsimp only at m
  generalize asif_df_mul_f y a = z at *
  obtain ⟨m1, m2, m3, m4, m5⟩ := m
  have pl : Within (rv t.lo) (18/100/2^24) := by
    have := thin_word p.ratio 1 (B := 18/100) (by rwa [Rat.one_mul])
    rwa [Rat.one_mul] at this
  have uh := up wh
  have e3 : rv y.hi*A + rv y.lo*A = A*A*A := by rw [← s3]; grind
  rw [e3] at m5
  clear e3 s3 s4 wl wh up sign lo hi AA Y0 A1 A2 pos
  generalize A*A*A = Y at *
  have wz : Within (rv z.hi) (10002/10000*Y) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have wzl : Within (rv z.lo) (102/100*Y/2^24) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have r := dfmul_near (X := 19/100*Y) m1 m2 p.hi p.lo ((wz.mul ph).mono (by grind))
    ((wzl.mul ph).mono (by grind)) ((wz.mul pl).mono (by grind)) ((wzl.mul pl).mono (by grind))
    (by grind) (by grind)
  dsimp only at r
  change let r := asif_df_mul z t
    finite r.hi ∧ finite r.lo ∧ Within (rv r.hi - rv z.hi*rv t.hi) _ ∧ Within (rv r.lo) _ ∧
      Within (rv r.hi + rv r.lo - (rv z.hi + rv z.lo)*(rv t.hi + rv t.lo)) _ at r
  dsimp only at r
  generalize asif_df_mul z t = r at *
  obtain ⟨r1, r2, r3, r4, r5⟩ := r
  have whp := wz.mul ph
  have wq : Within (rv t.hi + rv t.lo) (1801/10000) := by
    unfold Within at ph pl ⊢; constructor <;> grind
  have e1 := m5.mul wq
  have e2 := (show Within Y Y by unfold Within; constructor <;> grind).mul ps
  refine ⟨r1, r2, ?_, ?_, ?_⟩
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · rw [hu] at *; unfold Within at *; constructor <;> grind
  · have split : rv r.hi + rv r.lo - Y*q = (rv r.hi + rv r.lo - (rv z.hi + rv z.lo)*(rv t.hi + rv t.lo)) +
        ((rv z.hi + rv z.lo - Y)*(rv t.hi + rv t.lo) + Y*(rv t.hi + rv t.lo - q)) := by grind
    rw [split]
    refine (r5.add (e1.add e2)).mono ?_
    rw [hu]; grind

/-- The error of the sum in units of `2^-48*a`. -/
def sumError (a : W) : Rat := if (val a).natAbs ≤ 2^147 then 24/10 else 44/10

/-- **The result near 0 is one rounding** of a number close to `a + a^3*(1/6 + a^2/120 + ...)`. -/
theorem sum_near {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 ≤ rv a) : Exp.Pair (sum a).hi (sum a).lo ∧
      Within (rv (sum a).hi + rv (sum a).lo - (rv a + rv a*rv a*rv a*series coeffs (rv a*rv a)))
        (sumError a/2^48*rv a) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := delta_near fa lo hi pos
  have cases : ∃ y : Rat, rv a*rv a ≤ y ∧ y ≤ 1/4 ∧ 0 ≤ y ∧ (37/10 + tailError a + 7/10)*y + 203/100 ≤ sumError a ∧
      tailError a ≤ 5 := by
    obtain ⟨A, sign, -, A2, eA⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
    have e : rv a = A := by rcases sign with e | e <;> grind
    unfold tailError sumError
    split
    · next h =>
      refine ⟨1/16, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      have h := Rat.natCast_le_natCast.mpr h
      push_cast at h
      have : A ≤ 1/4 := by rw [← eA] at h; grind
      have := Rat.mul_nonneg (show 0 ≤ 1/4 - A by grind) (show 0 ≤ 1/4 + A by grind)
      rw [e]; grind
    · refine ⟨1/4, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
      have := Rat.mul_nonneg (show 0 ≤ 1/2 - A by grind) (show 0 ≤ 1/2 + A by grind)
      rw [e]; grind
  obtain ⟨y, y1, y2, y3, budget, E1⟩ := cases
  have E0 : 0 ≤ tailError a := by unfold tailError; split <;> decide +kernel
  have big : 1/2^13 ≤ rv a := by
    obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
    rcases sign with e | e <;> grind
  have top : rv a ≤ 1/2 := by
    obtain ⟨A, sign, A1, A2, -⟩ := magnitude (n := 13) (m := 1) lo hi (by decide) (by decide)
    rcases sign with e | e <;> grind
  unfold sum
  generalize series coeffs (rv a*rv a) = q at *
  generalize delta a = d at *
  obtain ⟨dh, dl⟩ := d
  dsimp only at *
  -- `a^3` is at most `y*a`.
  have cube : rv a*rv a*rv a ≤ y*rv a := Rat.mul_le_mul_of_nonneg_right y1 pos
  have cube0 : 0 ≤ rv a*rv a*rv a := Rat.mul_nonneg (Rat.mul_nonneg pos pos) pos
  have ya : y*rv a ≤ 1/4*rv a := Rat.mul_le_mul_of_nonneg_right y2 pos
  have small := Rat.mul_le_mul_of_nonneg_right budget pos
  have err := Rat.mul_le_mul_of_nonneg_left cube (show 0 ≤ 37/10 + tailError a by grind)
  have z : rv 0#32 = 0 := by decide +kernel
  have f0 : finite 0#32 := by unfold finite; decide
  have ye0 : 0 ≤ y*rv a := Rat.mul_nonneg y3 pos
  generalize hC : rv a*rv a*rv a*q = C at *
  generalize rv a*rv a*rv a = Y at *
  clear hC budget lo hi y1
  have s := add_tight (S := rv a + 19/100*Y) (T := 22/100*Y/2^24) fa f0 d1 d2
    (by unfold Within; constructor <;> grind) (by unfold Within at *; constructor <;> grind)
    (by rw [z]; constructor <;> decide +kernel) (by unfold Within at *; constructor <;> grind)
    (by unfold Within at *; constructor <;> grind) (by rw [z]; unfold Within at *; constructor <;> grind)
    (by grind) (by grind) (by grind) (by grind) (by left; unfold Within at d3; grind)
  dsimp only at s
  refine ⟨s.1, ?_⟩
  have s := s.2
  rw [z] at s
  generalize asif_df_add ⟨a, 0#32⟩ ⟨dh, dl⟩ = r at *
  have e : (37/10 + tailError a + 7/10)*y*rv a = (37/10 + tailError a)*(y*rv a) + 7/10*(y*rv a) := by grind
  have small : (37/10 + tailError a)*(y*rv a) + 7/10*(y*rv a) + 203/100*rv a ≤ sumError a*rv a := by
    grind
  have d5 : Within (rv dh + rv dl - C) (1/2^48*((37/10 + tailError a)*(y*rv a))) := d5.mono (by grind)
  clear e err d3 d4
  generalize (37/10 + tailError a)*(y*rv a) = P at *
  generalize hQ : sumError a*rv a = Q at *
  rw [show sumError a/2^48*rv a = 1/2^48*Q by rw [← hQ]; grind]
  unfold Within at *
  constructor <;> grind

end AsIf.Sinh
