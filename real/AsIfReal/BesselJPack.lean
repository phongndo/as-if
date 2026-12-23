import AsIf.MathCore.BesselJPack
import AsIfReal.Pi
import AsIfReal.ErfTools
import Mathlib.Analysis.Complex.Trigonometric

/-!
What the vectors of `AsIf/MathCore/BesselJPack.lean` hold: the numbers `(c/2^14)^k*e^(i*c*h)` for
`c = -2^14, ..., 2^14-1` and `k < 5`, with an error below `2^-49` for `k = 0`.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed Complex

open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Rotations -/

/-- The complex number in units of `2^-g`. -/
noncomputable def cx (g : ℕ) (z : ℤ × ℤ) : ℂ := ((z.1:ℂ) + z.2*I)/2^g

/-- `e^(iθ)`. -/
noncomputable def rotor (θ : ℝ) : ℂ := Complex.exp (θ*I)

theorem rotor_norm (θ : ℝ) : ‖rotor θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem rotor_add (a b : ℝ) : rotor (a+b) = rotor a*rotor b := by
  unfold rotor; rw [← Complex.exp_add]; push_cast; ring_nf

theorem rotor_eq (θ : ℝ) : rotor θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ)*I := by
  unfold rotor; rw [Complex.exp_mul_I]; push_cast; rfl

theorem norm_le_parts (a b : ℝ) : ‖(a:ℂ) + b*I‖ ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]; rfl

theorem norm_pow2 (g : ℕ) : ‖(2:ℂ)^g‖ = 2^g := by rw [norm_pow]; norm_num

theorem floor_shift (m : ℤ) (g : ℕ) : |((m >>> g : ℤ) : ℝ) - m/2^g| ≤ 1 := by
  rw [Int.shiftRight_eq_div_pow]
  have := Erf.floor_near m (M := 2^g) (by positivity)
  push_cast at this ⊢
  exact this

theorem cut_near (g r : ℕ) (m n : ℤ) : ‖cx g (m >>> r, n >>> r) - cx (g+r) (m, n)‖ ≤ 2/2^g := by
  have h1 := floor_shift m r
  have h2 := floor_shift n r
  have e : cx g (m >>> r, n >>> r) - cx (g+r) (m, n) =
      ((((m >>> r : ℤ) : ℝ) - m/2^r : ℝ) + (((n >>> r : ℤ) : ℝ) - n/2^r : ℝ)*I)/2^g := by
    unfold cx; push_cast; rw [pow_add]; field_simp; ring
  rw [e, norm_div, norm_pow2]
  gcongr
  exact (norm_le_parts _ _).trans (by linarith)

/-- `z*w/2^g`, rounded down. -/
def mulP (g : ℕ) (z w : ℤ × ℤ) : ℤ × ℤ := ((z.1*w.1 - z.2*w.2) >>> g, (z.1*w.2 + z.2*w.1) >>> g)

theorem mulF_eq {α : Type} (g : ℕ) (z w : ℤ × ℤ) (f : ℤ × ℤ → α) : mulF g z w f = f (mulP g z w) := by
  simp only [mulF, forceInt_eq, mulP]

theorem mul_near {g : ℕ} {z w : ℤ × ℤ} {a b : ℂ} {d e : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hz : ‖cx g z - a‖ ≤ d)
    (hw : ‖cx g w - b‖ ≤ e) : ‖cx g (mulP g z w) - a*b‖ ≤ d + e + d*e + 2/2^g := by
  have c := cut_near g g (z.1*w.1 - z.2*w.2) (z.1*w.2 + z.2*w.1)
  have p : cx (g+g) (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1) = cx g z*cx g w := by
    unfold cx; push_cast; rw [pow_add]
    field_simp
    linear_combination -(z.2:ℂ)*w.2*I_sq
  rw [p] at c
  have d0 := (norm_nonneg _).trans hz
  have e0 := (norm_nonneg _).trans hw
  rw [show cx g (mulP g z w) - a*b = (cx g (mulP g z w) - cx g z*cx g w) +
    ((cx g z - a)*b + a*(cx g w - b) + (cx g z - a)*(cx g w - b)) by ring]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(cx g z - a)*b‖ ≤ d*1 := by rw [norm_mul]; gcongr
  have h2 : ‖a*(cx g w - b)‖ ≤ 1*e := by rw [norm_mul]; gcongr
  have h3 : ‖(cx g z - a)*(cx g w - b)‖ ≤ d*e := by rw [norm_mul]; gcongr
  have := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)
  unfold mulP
  linarith

/-- The `n`-th square. -/
def sqIter : ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, z => z
  | n+1, z => sqIter n (mulP 400 z z)

theorem squaresF_eq {α : Type} (n : ℕ) (z : ℤ × ℤ) (f : ℤ × ℤ → α) : squaresF n z f = f (sqIter n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    show mulF 400 z z (fun z => squaresF n z f) = _
    rw [mulF_eq, ih]; rfl

theorem sqIter_succ (n : ℕ) (z : ℤ × ℤ) : sqIter (n+1) z = mulP 400 (sqIter n z) (sqIter n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (mulP 400 z z)

theorem sqIter_add (m n : ℕ) (z : ℤ × ℤ) : sqIter m (sqIter n z) = sqIter (n+m) z := by
  induction n generalizing z with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [show n+1+m = (n+m)+1 by omega]; exact ih _

theorem sqIter_near {n : ℕ} (hn : n ≤ 190) {z : ℤ × ℤ} {θ : ℝ} (h : ‖cx 400 z - rotor θ‖ ≤ 5/2^400) :
    ‖cx 400 (sqIter n z) - rotor (2^n*θ)‖ ≤ 2^n*(8/2^400) - 3/2^400 := by
  induction n with
  | zero => simp only [sqIter, pow_zero, one_mul]; exact h.trans (by norm_num)
  | succ n ih =>
    have := ih (by omega)
    have m := mul_near (rotor_norm _).le (rotor_norm _).le this this
    rw [← rotor_add, ← sqIter_succ, show 2^n*θ + 2^n*θ = 2^(n+1)*θ by ring] at m
    refine m.trans ?_
    have p : (2:ℝ)^n ≤ 2^189 := pow_le_pow_right₀ (by norm_num) (by omega)
    have p1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have q0 : 0 ≤ 2^n*(8/2^400) - (3:ℝ)/2^400 := by
      rw [show 2^n*(8/2^400) - (3:ℝ)/2^400 = (2^n*8-3)/2^400 by ring]
      apply div_nonneg <;> [linarith; positivity]
    have q : 2^n*(8/2^400) - (3:ℝ)/2^400 ≤ 1/2^208 := by
      have : (2:ℝ)^n*(8/2^400) ≤ 2^189*(8/2^400) := by gcongr
      have t : (0:ℝ) ≤ 3/2^400 := by positivity
      calc _ ≤ (2:ℝ)^189*(8/2^400) := by linarith
        _ = _ := by norm_num
    have := mul_le_mul q q q0 (by positivity)
    have t : (1:ℝ)/2^208*(1/2^208) ≤ 1/2^400 := by norm_num
    rw [pow_succ (2:ℝ) n]
    have u : (3:ℝ)/2^400 = 3*(1/2^400) := by ring
    have u2 : (2:ℝ)/2^400 = 2*(1/2^400) := by ring
    linarith

/-- The first `n` squares in units of `2^-g`. -/
def sqList (g n : ℕ) (z : ℤ × ℤ) : List (ℤ × ℤ) :=
  (List.range n).map fun k => ((sqIter k z).1 >>> (400-g), (sqIter k z).2 >>> (400-g))

theorem listF_eq {α : Type} (g n : ℕ) (z : ℤ × ℤ) (f : List (ℤ × ℤ) → ℤ × ℤ → α) :
    listF g n z f = f (sqList g n z) (sqIter n z) := by
  induction n generalizing z f with
  | zero => rfl
  | succ n ih =>
    change forceInt (z.1 >>> (400-g)) (fun c => forceInt (z.2 >>> (400-g)) fun s =>
      mulF 400 z z fun z => listF g n z fun l => f ((c, s)::l)) = _
    simp only [forceInt_eq]
    rw [mulF_eq, ih]
    unfold sqList
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem sqList_near {g n k : ℕ} (hg : g ≤ 400) (hk : k < n) (hn : n ≤ 190) {z : ℤ × ℤ} {θ e : ℝ}
    (h : ∀ k ≤ 190, k < n → ‖cx 400 (sqIter k z) - rotor (2^k*θ)‖ ≤ e) :
    ‖cx g ((sqList g n z)[k]'(by simp [sqList, hk])) - rotor (2^k*θ)‖ ≤ 2/2^g + e := by
  have c := cut_near g (400-g) (sqIter k z).1 (sqIter k z).2
  rw [show g+(400-g) = 400 by omega] at c
  simp only [sqList, List.getElem_map, List.getElem_range]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add c (h k (by omega) hk))

theorem base_near : ‖cx 400 base - rotor (1/2^20)‖ ≤ 5/2^400 := by
  have q : |∑ i ∈ Finset.range 24, coeff true i*(1/2^20)^i - (base.1:ℚ)/2^400| ≤ 1/2^400 ∧
      |∑ i ∈ Finset.range 24, coeff false i*(1/2^20)^i - (base.2:ℚ)/2^400| ≤ 1/2^400 := by decide +kernel
  have n (b : Bool) := trig_near b (x := ((1/2^20:ℚ):ℝ)) (n := 24) (by norm_num [abs_of_pos])
  have small : |((1/2^20:ℚ):ℝ)|^24/((24:ℕ).factorial : ℝ)*2 ≤ 1/2^400 := by
    norm_num [Nat.factorial, abs_of_pos]
  have c := (n true).trans small
  have s := (n false).trans small
  rw [series_cast] at c s
  have q1 : |((∑ i ∈ Finset.range 24, coeff true i*(1/2^20)^i : ℚ) : ℝ) - base.1/2^400| ≤ 1/2^400 := by
    have := (Rat.cast_le (K := ℝ)).mpr q.1
    push_cast at this ⊢; exact this
  have q2 : |((∑ i ∈ Finset.range 24, coeff false i*(1/2^20)^i : ℚ) : ℝ) - base.2/2^400| ≤ 1/2^400 := by
    have := (Rat.cast_le (K := ℝ)).mpr q.2
    push_cast at this ⊢; exact this
  simp only [trig, ↓reduceIte, Bool.false_eq_true] at c s
  rw [show ((1/2^20:ℚ):ℝ) = 1/2^20 by push_cast; rfl] at c s
  have c' := (abs_sub_le _ _ _).trans (add_le_add c q1)
  have s' := (abs_sub_le _ _ _).trans (add_le_add s q2)
  rw [rotor_eq, norm_sub_rev, show ((Real.cos (1/2^20) : ℝ) : ℂ) + ((Real.sin (1/2^20) : ℝ) : ℂ)*I - cx 400 base =
    ((Real.cos (1/2^20) - base.1/2^400 : ℝ) : ℂ) + ((Real.sin (1/2^20) - base.2/2^400 : ℝ) : ℂ)*I by
      unfold cx; push_cast; ring]
  refine (norm_le_parts _ _).trans ((add_le_add c' s').trans ?_)
  rw [← add_div, ← add_div]
  gcongr; norm_num

/-! ### Lanes -/

/-- 1 in every lane. -/
def ones (n : ℕ) : ℕ := pack 118 (fun _ => 1) n

/-- `v` holds the values `u`, and their negatives. -/
structure VOk (n : ℕ) (u : ℕ → ℤ) (v : Vec) : Prop where
  pos : (v.1:ℤ) = ipack 118 u n + 2^55*ones n
  neg : (v.2:ℤ) = 2^55*ones n - ipack 118 u n
  small : ∀ i < n, |u i| ≤ 2^55

/-- `g` is the lane sum `Σ a*u` of a list of terms, and `B = Σ |a|`. -/
inductive LComb (n : ℕ) : List (ℤ × Vec) → (ℕ → ℤ) → ℕ → Prop
  | nil : LComb n [] (fun _ => 0) 0
  | cons {a : ℤ} {v : Vec} {u : ℕ → ℤ} {l : List (ℤ × Vec)} {g : ℕ → ℤ} {B : ℕ} (hv : VOk n u v) (h : LComb n l g B) :
      LComb n ((a, v)::l) (fun i => a*u i + g i) (a.natAbs + B)

theorem LComb.le {n : ℕ} {l : List (ℤ × Vec)} {g : ℕ → ℤ} {B : ℕ} (h : LComb n l g B) :
    ∀ i < n, |g i| ≤ B*2^55 := by
  induction h with
  | nil => intro i _; simp
  | @cons a v u l g B hv _ ih =>
    intro i hi
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; push_cast
    have := mul_le_mul_of_nonneg_left (hv.small i hi) (abs_nonneg a)
    have := ih i hi
    linarith

theorem ipack_zero (n : ℕ) : ipack 118 (fun _ => 0) n = 0 := by
  have := ipack_mul (w := 118) (n := n) (f := fun _ => 0) 0
  simpa using this

theorem comb_spec {α : Type} {n : ℕ} {l : List (ℤ × Vec)} {g : ℕ → ℤ} {B : ℕ} (h : LComb n l g B) (acc bias : ℕ)
    (f : ℕ → ℕ → α) : ∃ A : ℕ, comb l acc bias f = f A (bias+B) ∧
      (A:ℤ) = acc + ipack 118 g n + 2^55*ones n*B := by
  induction h generalizing acc bias with
  | nil => exact ⟨acc, rfl, by rw [ipack_zero]; simp⟩
  | @cons a v u l g B hv _ ih =>
    have split : ipack 118 (fun i => a*u i + g i) n = a*ipack 118 u n + ipack 118 g n := by
      rw [ipack_add (f := fun i => a*u i) (g := g), ipack_mul]
    rcases a with a | a
    · obtain ⟨A, e, hA⟩ := ih (acc + a*v.1) (bias+a)
      refine ⟨A, ?_, ?_⟩
      · rw [show bias + ((Int.ofNat a).natAbs + B) = bias+a+B by simp; omega, ← e]; rfl
      · rw [hA, split]; simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]; push_cast [hv.pos]; ring
    · obtain ⟨A, e, hA⟩ := ih (acc + (a+1)*v.2) (bias+(a+1))
      refine ⟨A, ?_, ?_⟩
      · rw [show bias + ((Int.negSucc a).natAbs + B) = bias+(a+1)+B by simp; omega, ← e]; rfl
      · rw [hA, split, Int.natAbs_negSucc, Int.negSucc_eq]; push_cast [hv.neg, Nat.succ_eq_add_one]; ring

/-- `m/2^56`, rounded to nearest. -/
def near56 (m : ℤ) : ℤ := (m + 2^55)/2^56

theorem near56_near (m : ℤ) : |(near56 m : ℝ) - m/2^56| ≤ 1/2 := by
  unfold near56
  have h1 : (m + 2^55)/2^56*2^56 ≤ m + 2^55 := Int.ediv_mul_le _ (by norm_num)
  have h2 : m + 2^55 < ((m + 2^55)/2^56+1)*2^56 := Int.lt_ediv_add_one_mul_self _ (by norm_num)
  have h1 : (((m + 2^55)/2^56 : ℤ) : ℝ)*2^56 ≤ m + 2^55 := by exact_mod_cast h1
  have h2 : (m:ℝ) + 2^55 < ((((m + 2^55)/2^56 : ℤ) : ℝ)+1)*2^56 := by exact_mod_cast h2
  generalize (((m + 2^55)/2^56 : ℤ) : ℝ) = q at *
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', ← sub_nonneg]
    have : q - -(1/2) - (m:ℝ)/2^56 = ((q+1)*2^56 - (m + 2^55))/2^56 := by field_simp; ring
    have h : 0 ≤ ((q+1)*2^56 - ((m:ℝ) + 2^55))/2^56 := div_nonneg (by linarith) (by positivity)
    linarith
  · have : (1:ℝ)/2 - (q - m/2^56) = (m + 2^55 - q*2^56)/2^56 := by field_simp; ring
    have h : 0 ≤ ((m:ℝ) + 2^55 - q*2^56)/2^56 := div_nonneg (by linarith) (by positivity)
    linarith

theorem fits_masked {n q P : ℕ} {y : ℕ → ℕ} {p : ℕ} (h : Fits 118 n y p) (hP : P < 118) (hq : q ≤ 118-P) :
    Fits 118 n (fun i => (y i >>> P) % 2^q) (Nat.land (p >>> P) ((2^q-1)*ones n)) := by
  have hm : Fits 118 n (fun _ => 2^q-1) ((2^q-1)*ones n) := ⟨(pack_const _).symm, fun _ _ => by
    dsimp only
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show q ≤ 118 by omega)
    have := Nat.one_le_two_pow (n := q)
    omega⟩
  have hM : Fits 118 n (fun _ => 2^(118-P)-1) (pack 118 (fun _ => 2^(118-P)-1) n) := ⟨rfl, fun _ _ => by
    dsimp only
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 118-P ≤ 118 by omega)
    have := Nat.one_le_two_pow (n := 118-P)
    omega⟩
  have a := (h.shift hP).and hm (by decide)
  have b := hM.and hm (by decide)
  have e : pack 118 (fun _ => 2^(118-P)-1) n &&& (2^q-1)*ones n = (2^q-1)*ones n := by
    rw [b.1, hm.1]
    refine pack_congr fun i _ => ?_
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hq
    have := Nat.one_le_two_pow (n := q)
    have := Nat.one_le_two_pow (n := 118-P)
    omega
  rw [Nat.and_assoc, e] at a
  refine ⟨?_, fun i hi => ?_⟩
  · show (p >>> P) &&& ((2^q-1)*ones n) = _
    rw [a.1]
    exact pack_congr fun i _ => Nat.and_two_pow_sub_one_eq_mod _ _
  · have : (y i >>> P) &&& (2^q-1) < 2^118 := a.2 i hi
    rw [Nat.and_two_pow_sub_one_eq_mod] at this
    exact this

theorem ones_fits (n : ℕ) : Fits 118 n (fun _ => 1) (ones n) := fits_one (by decide)

/-- A combination plus a constant, as a packed number. -/
theorem fits_shifted {n : ℕ} {g : ℕ → ℤ} {A k : ℕ} (hA : (A:ℤ) = ipack 118 g n + k*ones n)
    (lo : ∀ i < n, 0 ≤ g i + k) (hi : ∀ i < n, g i + k < 2^118) : Fits 118 n (fun i => (g i + k).toNat) A := by
  have one := (ones_fits n).ifits.smul (k:ℤ)
  have a : IFits 118 n (fun i => g i + k) A := by
    have := IFits.add (f := g) (x := ipack 118 g n) rfl one
    rw [← hA] at this
    exact this.congr fun i _ => by simp
  simpa using a.fits lo hi

theorem lineF_spec {n : ℕ} {l : List (ℤ × Vec)} {g : ℕ → ℤ} {B : ℕ} (h : LComb n l g B) (hB : B ≤ 2^61)
    (small : ∀ i < n, |near56 (g i)| ≤ 2^55) : ∃ C : ℕ, (C:ℤ) = ipack 118 (fun i => near56 (g i)) n + 2^55*ones n ∧
      ∀ {α : Type} (f : ℕ → α), lineF (ones n) ((2^57-1)*ones n) l f = f C := by
  obtain ⟨A, _, hA⟩ := comb_spec h 0 0 (fun a _ => a)
  have le := h.le
  have hB' : (B:ℤ)*2^55 ≤ 2^116 := by
    have : (B:ℤ) ≤ 2^61 := by exact_mod_cast hB
    linarith [show (2:ℤ)^116 = 2^61*2^55 by norm_num]
  have K : (((2^116+2^111+2^55 - 2^55*B : ℕ)) : ℤ) = 2^116+2^111+2^55 - 2^55*B := by
    have : 2^55*B ≤ 2^116+2^111+2^55 := by
      have : (2^55*B : ℤ) ≤ 2^116 := by linarith
      have : 2^55*B ≤ 2^116 := by exact_mod_cast this
      omega
    rw [Nat.cast_sub this]; norm_num
  have fit : Fits 118 n (fun i => (g i + ((2^116+2^111+2^55 : ℕ) : ℤ)).toNat) (A + (2^116+2^111+2^55 - 2^55*B)*ones n) := by
    refine fits_shifted ?_ (fun i hi => ?_) (fun i hi => ?_)
    · rw [Nat.cast_add, Nat.cast_mul, K, hA]; push_cast; ring
    · have := (abs_le.mp (le i hi)).1; push_cast; linarith
    · have := (abs_le.mp (le i hi)).2; push_cast; linarith [show (2:ℤ)^116+(2^116+2^111+2^55) < 2^118 by norm_num]
  have m := fits_masked fit (P := 56) (q := 57) (by decide) (by decide)
  refine ⟨Nat.land ((A + (2^116+2^111+2^55 - 2^55*B)*ones n) >>> 56) ((2^57-1)*ones n), ?_, fun f => ?_⟩
  rotate_left
  · unfold lineF
    obtain ⟨A', e, hA'⟩ := comb_spec h 0 0 (fun acc bias =>
      forceNat (Nat.land (Nat.shiftRight (Nat.add acc (Nat.mul (Nat.sub (2^116 + 2^111 + 2^55) (Nat.mul (2^55) bias)) (ones n))) 56)
        ((2^57-1)*ones n)) f)
    have : A' = A := by exact_mod_cast hA'.trans hA.symm
    rw [e, forceNat_eq, this, Nat.zero_add]
    rfl
  · have i1 := m.ifits
    have i2 := (IFits.add (f := fun i => near56 (g i)) (x := ipack 118 (fun i => near56 (g i)) n) rfl ((ones_fits n).ifits.smul (2^55)))
    have e : ∀ i < n, ((((g i + ((2^116+2^111+2^55 : ℕ) : ℤ)).toNat >>> 56) % 2^57 : ℕ) : ℤ) = near56 (g i) + 2^55*((1:ℕ):ℤ) := by
      intro i hi
      have l1 := (abs_le.mp (le i hi)).1
      have l2 := (abs_le.mp (le i hi)).2
      have s1 := (abs_le.mp (small i hi)).1
      have s2 := (abs_le.mp (small i hi)).2
      rw [Nat.shiftRight_eq_div_pow]
      unfold near56 at *
      clear hA K hB
      generalize g i = z at *
      generalize (B:ℤ)*2^55 = b at *
      omega
    have := i1.congr e
    rw [IFits] at this i2
    rw [this, ← i2]

theorem ipack_append (f g : ℕ → ℤ) (n k : ℕ) :
    ipack 118 (fun i => if i < n then f i else g (i-n)) (n+k) = ipack 118 f n + ipack 118 g k*2^(118*n) := by
  induction k with
  | zero =>
    rw [Nat.add_zero, ipack, zero_mul, add_zero]
    exact ipack_congr fun i hi => by simp [hi]
  | succ k ih =>
    have e : (if n+k < n then f (n+k) else g (n+k-n)) = g k := by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [← Nat.add_assoc, ipack, ih, ipack, e, Nat.mul_add, pow_add]
    ring

theorem ones_double (n : ℕ) : ones (n+n) = ones n + ones n*2^(118*n) := by
  unfold ones; rw [pack_append]; ring

/-- Two halves. -/
theorem VOk.append {n : ℕ} {u w : ℕ → ℤ} {v : Vec} {C : ℕ} (h : VOk n u v) (hC : (C:ℤ) = ipack 118 w n + 2^55*ones n)
    (small : ∀ i < n, |w i| ≤ 2^55) :
    VOk (n+n) (fun i => if i < n then u i else w (i-n))
      (v.1 + C*2^(118*n), 2^56*ones (n+n) - (v.1 + C*2^(118*n))) := by
  have p : ((v.1 + C*2^(118*n) : ℕ) : ℤ) = ipack 118 (fun i => if i < n then u i else w (i-n)) (n+n) + 2^55*ones (n+n) := by
    rw [ipack_append, ones_double]; push_cast; rw [h.pos, hC]; ring
  have b : ∀ i < n+n, |if i < n then u i else w (i-n)| ≤ 2^55 := fun i hi => by
    split
    · exact h.small i ‹_›
    · exact small _ (by omega)
  have q : (0:ℤ) ≤ 2^55*ones (n+n) - ipack 118 (fun i => if i < n then u i else w (i-n)) (n+n) := by
    have e := IFits.sub ((ones_fits (n+n)).ifits.smul (2^55)) (IFits.congr (f := fun i => if i < n then u i else w (i-n)) rfl fun _ _ => rfl)
    rw [IFits] at e
    rw [e]
    have pos : ∀ (f : ℕ → ℤ) (m : ℕ), (∀ i < m, 0 ≤ f i) → 0 ≤ ipack 118 f m := by
      intro f m
      induction m with
      | zero => intro _; exact le_rfl
      | succ m ih => intro h; rw [ipack]; exact add_nonneg (ih fun i hi => h i (by omega)) (mul_nonneg (h m (by omega)) (by positivity))
    exact pos _ _ fun i hi => by have := (abs_le.mp (b i hi)).2; push_cast; linarith
  refine ⟨p, ?_, b⟩
  have le : v.1 + C*2^(118*n) ≤ 2^56*ones (n+n) := by
    zify
    push_cast at p
    rw [p]; linarith [show (2:ℤ)^56*ones (n+n) = 2^55*ones (n+n) + 2^55*ones (n+n) by ring]
  show ((2^56*ones (n+n) - (v.1 + C*2^(118*n)) : ℕ) : ℤ) = _
  rw [Nat.cast_sub le, p]; push_cast; ring

end AsIfReal.BesselJ
