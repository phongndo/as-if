import AsIfReal.BesselJScan
import AsIfReal.TanfPoly

/-!
What the vectors of a box hold: the powers of the angle, built by doublings, and from them the powers of the tangent.
-/

namespace AsIfReal.Tanf
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed AsIf.Tanf AsIfReal.BesselJ
open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-! ### Sums of vectors -/

/-- `v` holds the numbers `u`, `n` lanes. -/
structure Holds (n : ℕ) (u : ℕ → ℤ) (v : ℕ) : Prop where
  val : (v:ℤ) = ipack 118 u n + 2^55*ones n
  small : ∀ i < n, |u i| ≤ 2^55

/-- `acc` is the lane sum `g` of vectors with factors, and `bias` the sum of the factors. -/
structure Lanes (n : ℕ) (g : ℕ → ℤ) (acc bias : ℕ) : Prop where
  val : (acc:ℤ) = ipack 118 g n + 2^55*ones n*bias
  le : ∀ i < n, |g i| ≤ bias*2^55

theorem Lanes.zero (n : ℕ) : Lanes n (fun _ => 0) 0 0 := ⟨by rw [ipack_zero]; simp, by simp⟩

theorem Lanes.add {n : ℕ} {g u : ℕ → ℤ} {acc bias v : ℕ} (h : Lanes n g acc bias) (k : Holds n u v) (a : ℕ) :
    Lanes n (fun i => g i + a*u i) (acc + a*v) (bias + a) := by
  constructor
  · rw [ipack_add (f := g) (g := fun i => a*u i), ipack_mul (f := u) (a:ℤ)]
    push_cast; rw [h.val, k.val]; ring
  · intro i hi
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    have := mul_le_mul_of_nonneg_left (k.small i hi) (Nat.cast_nonneg (α := ℤ) a)
    have := h.le i hi
    push_cast; linarith

theorem roundF_spec {n : ℕ} {g : ℕ → ℤ} {acc bias : ℕ} (h : Lanes n g acc bias) (hB : bias ≤ 2^61)
    (small : ∀ i < n, |near56 (g i)| ≤ 2^55) : ∃ w : ℕ, Holds n (fun i => near56 (g i)) w ∧
      ∀ f : ℕ → Bool, roundF (ones n) ((2^57-1)*ones n) acc bias f = f w := by
  have le := h.le
  have hB' : (bias:ℤ)*2^55 ≤ 2^116 := by
    have : (bias:ℤ) ≤ 2^61 := by exact_mod_cast hB
    linarith [show (2:ℤ)^116 = 2^61*2^55 by norm_num]
  have K : (((2^116+2^111+2^55 - 2^55*bias : ℕ)) : ℤ) = 2^116+2^111+2^55 - 2^55*bias := by
    have : 2^55*bias ≤ 2^116+2^111+2^55 := by
      have : (2^55*bias : ℤ) ≤ 2^116 := by linarith
      have : 2^55*bias ≤ 2^116 := by exact_mod_cast this
      omega
    rw [Nat.cast_sub this]; norm_num
  have fit : Fits 118 n (fun i => (g i + ((2^116+2^111+2^55 : ℕ) : ℤ)).toNat) (acc + (2^116+2^111+2^55 - 2^55*bias)*ones n) := by
    refine fits_shifted ?_ (fun i hi => ?_) (fun i hi => ?_)
    · rw [Nat.cast_add, Nat.cast_mul, K, h.val]; push_cast; ring
    · have := (abs_le.mp (le i hi)).1; push_cast; linarith
    · have := (abs_le.mp (le i hi)).2; push_cast; linarith [show (2:ℤ)^116+(2^116+2^111+2^55) < 2^118 by norm_num]
  have m := fits_masked fit (P := 56) (q := 57) (by decide) (by decide)
  refine ⟨Nat.land ((acc + (2^116+2^111+2^55 - 2^55*bias)*ones n) >>> 56) ((2^57-1)*ones n), ⟨?_, small⟩, fun f => ?_⟩
  rotate_left
  · unfold roundF
    rw [forceNat_eq]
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
      clear h K hB
      generalize g i = z at *
      generalize (bias:ℤ)*2^55 = b at *
      omega
    have := i1.congr e
    rw [IFits] at this i2
    rw [this, ← i2]

/-- Two halves. -/
theorem Holds.append {n : ℕ} {u w : ℕ → ℤ} {v c : ℕ} (h : Holds n u v) (k : Holds n w c) :
    Holds (n+n) (fun i => if i < n then u i else w (i-n)) (v + c*2^(118*n)) := by
  constructor
  · rw [ipack_append, ones_double]; push_cast; rw [h.val, k.val]; ring
  · intro i hi
    split
    · exact h.small i ‹_›
    · exact k.small _ (by omega)

/-! ### Products of numbers -/

/-- The numbers `p`, `p*S/2^g`, ..., rounded down. -/
def pw (g S p : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => pw g S p k * S / 2^g

theorem pw_shift (g S p k : ℕ) : pw g S (p*S/2^g) k = pw g S p (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show pw g S (p*S/2^g) k*S/2^g = pw g S p (k+1)*S/2^g
    rw [ih]

theorem pw_le {g S : ℕ} {x : ℝ} (x0 : 0 ≤ x) (h0 : (S:ℝ) ≤ 2^g*x) (k : ℕ) : (pw g S (2^g) k : ℝ) ≤ 2^g*x^k := by
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    have h := Nat.cast_div_le (α := ℝ) (m := pw g S (2^g) k*S) (n := 2^g)
    rw [pw]
    refine h.trans ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
    calc (pw g S (2^g) k : ℝ)*S ≤ (2^g*x^k)*(2^g*x) := mul_le_mul ih h0 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring

/-- They are the powers of `x`, up to 3 units. -/
theorem pw_ge {g S : ℕ} {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1/4) (h0 : (S:ℝ) ≤ 2^g*x) (h1 : 2^g*x ≤ S+1) (k : ℕ) :
    2^g*x^k ≤ pw g S (2^g) k + 3 := by
  induction k with
  | zero => simp [pw]
  | succ k ih =>
    have up := pw_le x0 h0 k
    have l1 : x^k ≤ 1 := pow_le_one₀ x0 (by linarith)
    have h : ((pw g S (2^g) k*S : ℕ) : ℝ) ≤ ((pw g S (2^g) k*S/2^g*2^g + 2^g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_div_mul_add (a := pw g S (2^g) k*S) (b := 2^g) (by positivity)).le
    rw [pw]
    push_cast at h ⊢
    have p0 : (0:ℝ) ≤ pw g S (2^g) k := Nat.cast_nonneg _
    generalize ((pw g S (2^g) k*S/2^g : ℕ) : ℝ) = q at *
    generalize (pw g S (2^g) k : ℝ) = p at *
    have G : (0:ℝ) < 2^g := by positivity
    generalize (2:ℝ)^g = M at *
    have pM : p ≤ M := up.trans (by nlinarith)
    refine le_of_mul_le_mul_right ?_ G
    have t1 : M*x^(k+1)*M ≤ (p+3)*(M*x) := by
      calc M*x^(k+1)*M = (M*x^k)*(M*x) := by ring
        _ ≤ _ := by gcongr
    have t2 : p*(M*x) ≤ p*(S+1) := mul_le_mul_of_nonneg_left h1 p0
    have t3 : M*x ≤ M*(1/4) := mul_le_mul_of_nonneg_left x1 G.le
    linarith

theorem powsF_spec (S : ℕ) (f : List ℕ → Bool) (n p : ℕ) : powsF S n p f = f ((List.range (n+1)).map (pw 56 S p)) := by
  induction n generalizing p f with
  | zero => rfl
  | succ n ih =>
    change forceNat (Nat.shiftRight (Nat.mul p S) 56) (fun q => powsF S n q fun l => f (p::l)) = _
    rw [forceNat_eq, ih, List.range_succ_eq_map (n := n+1), List.map_cons, List.map_map]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    have e : Nat.shiftRight (Nat.mul p S) 56 = p*S/2^56 := Nat.shiftRight_eq_div_pow _ _
    rw [e, pw_shift]; rfl

/-! ### One doubling -/

theorem termsF_spec (f : ℕ → ℕ → Bool) (m : ℕ) : ∀ (b p V : ℕ → ℕ) (M acc bias : ℕ), m ≤ M →
    termsF ((List.range m).map b) ((List.range M).map p) ((List.range m).map V) acc bias f =
      f (acc + ∑ j ∈ Finset.range m, b j*p j*V j) (bias + ∑ j ∈ Finset.range m, b j*p j) := by
  induction m with
  | zero => intro b p V M acc bias _; rfl
  | succ m ih =>
    intro b p V M acc bias h
    obtain ⟨M, rfl⟩ : ∃ M', M = M'+1 := ⟨M-1, by omega⟩
    rw [List.range_succ_eq_map (n := m), List.range_succ_eq_map (n := M)]
    simp only [List.map_cons, List.map_map]
    change forceNat (b 0*p 0) (fun a => forceNat (acc + a*V 0) fun acc => forceNat (bias + a) fun bias =>
      termsF ((List.range m).map (b ∘ Nat.succ)) ((List.range M).map (p ∘ Nat.succ)) ((List.range m).map (V ∘ Nat.succ)) acc bias f) = _
    simp only [forceNat_eq]
    rw [ih _ _ _ _ _ _ (by omega), Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Function.comp, Nat.succ_eq_add_one]
    congr 1 <;> ring

theorem lanes_sum {n : ℕ} {u : ℕ → ℕ → ℤ} {V a : ℕ → ℕ} (m : ℕ) (h : ∀ j < m, Holds n (u j) (V j)) :
    Lanes n (fun i => ∑ j ∈ Finset.range m, (a j:ℤ)*u j i) (∑ j ∈ Finset.range m, a j*V j) (∑ j ∈ Finset.range m, a j) := by
  induction m with
  | zero => simpa using Lanes.zero n
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj => h j (by omega)).add (h m (by omega)) (a m)

/-- The rows of the binomials. -/
def rowsN (k m : ℕ) : List (List ℕ) := (List.range' k m).map fun k => (List.range (k+1)).map (Nat.choose k)

theorem binom_take : ∀ N ≤ 15, binom.take (N+1) = rowsN 0 (N+1) := by decide +kernel

theorem rev_cons (V : ℕ → ℕ) (k : ℕ) : V k :: (List.range k).map (fun j => V (k-1-j)) = (List.range (k+1)).map fun j => V (k-j) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]; congr 1; omega

theorem doubleF_spec (one mask top N : ℕ) (p V w : ℕ → ℕ) (hw : ∀ k ≤ N, ∀ f : ℕ → Bool, roundF one mask
      (∑ j ∈ Finset.range (k+1), Nat.choose k j*p j*V (k-j)) (∑ j ∈ Finset.range (k+1), Nat.choose k j*p j) f = f (w k)) (m : ℕ) :
    ∀ (k : ℕ) (f : List ℕ → Bool), k + m = N + 1 →
    doubleF one mask top ((List.range (N+1)).map p) (rowsN k m) ((List.range' k m).map V) ((List.range k).map fun j => V (k-1-j)) f =
      f ((List.range' k m).map fun k => V k + w k*top) := by
  induction m with
  | zero => intro k f _; rfl
  | succ m ih =>
    intro k f h
    unfold rowsN
    rw [List.range'_succ, List.map_cons, List.map_cons, List.map_cons]
    change termsF ((List.range (k+1)).map (Nat.choose k)) ((List.range (N+1)).map p) (V k :: (List.range k).map fun j => V (k-1-j)) 0 0
      (fun acc bias => roundF one mask acc bias fun x => forceNat (V k + x*top) fun x =>
        doubleF one mask top ((List.range (N+1)).map p) (rowsN (k+1) m) ((List.range' (k+1) m).map V)
          (V k :: (List.range k).map fun j => V (k-1-j)) fun l => f (x::l)) = _
    rw [rev_cons, termsF_spec _ _ _ _ _ _ _ _ (by omega), Nat.zero_add, Nat.zero_add, hw k (by omega), forceNat_eq]
    exact ih (k+1) _ (by omega)

/-- The vectors `V 0, ..., V N` hold the powers of `X`, in units of `2^-54`. -/
def Pow (n N : ℕ) (X : ℕ → ℝ) (M s : ℝ) (V : ℕ → ℕ) : Prop :=
  ∀ k ≤ N, ∃ u, Holds n u (V k) ∧ ∀ i < n, |(u i : ℝ) - 2^54*X i^k| ≤ M*(1+s)^k

/-- The error of one lane of a doubling. -/
theorem shift_near {k : ℕ} (hk : k ≤ 15) {x σ s M : ℝ} (x1 : |x| ≤ 1/4) (σ0 : 0 ≤ σ) (s0 : 1/4 ≤ s) (s1 : s + σ ≤ 3/4) (M1 : M ≤ 31)
    {p : ℕ → ℕ} {u : ℕ → ℤ} (hp : ∀ j ≤ k, |(p j:ℝ) - 2^56*σ^j| ≤ 3) (hu : ∀ j ≤ k, |(u j : ℝ) - 2^54*x^j| ≤ M*(1+s)^j) :
    |((∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) : ℤ) : ℝ)/2^56 - 2^54*(x+σ)^k| ≤ M*(1+(s+σ))^k + 3/4*(5/4)^k + 1/4 := by
  have e : ((∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) : ℤ) : ℝ)/2^56 - 2^54*(x+σ)^k =
      ∑ j ∈ Finset.range (k+1), (((p j:ℝ)/2^56 - σ^j)*u (k-j) + σ^j*((u (k-j):ℝ) - 2^54*x^(k-j)))*Nat.choose k j := by
    rw [add_comm x σ, add_pow, Finset.mul_sum]
    push_cast
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have b1 : (1+(1+s))^k ≤ 4000000 := by
    calc (1+(1+s))^k ≤ (11/4)^k := by gcongr; linarith
      _ ≤ (11/4)^15 := by gcongr; norm_num
      _ ≤ _ := by norm_num
  have t : ∀ j ∈ Finset.range (k+1), |(((p j:ℝ)/2^56 - σ^j)*u (k-j) + σ^j*((u (k-j):ℝ) - 2^54*x^(k-j)))*Nat.choose k j| ≤
      M*(σ^j*(1+s)^(k-j)*Nat.choose k j) + 3/4*(1^j*(1/4)^(k-j)*Nat.choose k j) + 3/2^56*M*(1^j*(1+s)^(k-j)*Nat.choose k j) := by
    intro j hj
    have hj : j ≤ k := by have := Finset.mem_range.mp hj; omega
    rw [abs_mul, Nat.abs_cast]
    have c0 : (0:ℝ) ≤ Nat.choose k j := Nat.cast_nonneg _
    have h1 : |(p j:ℝ)/2^56 - σ^j| ≤ 3/2^56 := by
      rw [show (p j:ℝ)/2^56 - σ^j = ((p j:ℝ) - 2^56*σ^j)/2^56 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^56)]
      gcongr; exact hp j hj
    have h2 := hu (k-j) (by omega)
    have h3 : |(u (k-j):ℝ)| ≤ 2^54*(1/4)^(k-j) + M*(1+s)^(k-j) := by
      have : (u (k-j):ℝ) = 2^54*x^(k-j) + ((u (k-j):ℝ) - 2^54*x^(k-j)) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add ?_ h2)
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54), abs_pow]
      gcongr
    have h4 : |((p j:ℝ)/2^56 - σ^j)*u (k-j) + σ^j*((u (k-j):ℝ) - 2^54*x^(k-j))| ≤
        3/2^56*(2^54*(1/4)^(k-j) + M*(1+s)^(k-j)) + σ^j*(M*(1+s)^(k-j)) := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_of_nonneg (pow_nonneg σ0 j)]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg σ0 j)
    refine (mul_le_mul_of_nonneg_right h4 c0).trans (le_of_eq ?_)
    rw [one_pow]; ring
  refine (Finset.sum_le_sum t).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← add_pow, ← add_pow, ← add_pow]
  have r1 : σ + (1+s) = 1+(s+σ) := by ring
  have r2 : (1:ℝ)+1/4 = 5/4 := by norm_num
  rw [r1, r2]
  have b2 : 3/2^56*M*(1+(1+s))^k ≤ 1/4 := by
    calc 3/2^56*M*(1+(1+s))^k ≤ 3/2^56*31*4000000 := by gcongr
      _ ≤ _ := by norm_num
  linarith

theorem abs_le_cast {z : ℤ} {n : ℕ} (h : |(z:ℝ)| ≤ (2:ℝ)^n) : |z| ≤ 2^n := by exact_mod_cast h

theorem double_spec {n N : ℕ} (hN : N ≤ 15) {X : ℕ → ℝ} (hX : ∀ i < n, |X i| ≤ 1/4) {σ s M : ℝ} (hX' : ∀ i < n, |X i + σ| ≤ 1/4) (σ0 : 0 ≤ σ)
    (σ1 : σ ≤ 1/4) (s0 : 1/4 ≤ s) (s1 : s + σ ≤ 3/4) (M0 : 0 ≤ M) (M1 : M + 2 ≤ 31) {S : ℕ} (h0 : (S:ℝ) ≤ 2^56*σ) (h1 : 2^56*σ ≤ S+1)
    {V : ℕ → ℕ} (hV : Pow n N X M s V) :
    ∃ W, Pow (n+n) N (fun i => if i < n then X i else X (i-n) + σ) (M+2) (s+σ) W ∧ ∀ f : List ℕ → Bool,
      doubleF (ones n) ((2^57-1)*ones n) (2^(118*n)) ((List.range (N+1)).map (pw 56 S (2^56))) (rowsN 0 (N+1)) ((List.range' 0 (N+1)).map V) [] f =
        f ((List.range' 0 (N+1)).map W) := by
  have hp : ∀ j, |(pw 56 S (2^56) j:ℝ) - 2^56*σ^j| ≤ 3 := fun j => by
    have a := pw_le σ0 h0 j
    have b := pw_ge σ0 σ1 h0 h1 j
    rw [abs_le]; constructor <;> linarith
  have hq : ∀ j, (pw 56 S (2^56) j:ℝ) ≤ 2^56*σ^j := fun j => pw_le σ0 h0 j
  generalize pw 56 S (2^56) = p at *
  have hV' : ∀ k, ∃ u, k ≤ N → Holds n u (V k) ∧ ∀ i < n, |(u i : ℝ) - 2^54*X i^k| ≤ M*(1+s)^k := fun k => by
    by_cases c : k ≤ N
    · obtain ⟨u, h⟩ := hV k c; exact ⟨u, fun _ => h⟩
    · exact ⟨fun _ => 0, fun h => absurd h c⟩
  choose u hu using hV'
  have top : ∀ k ≤ 15, (M+2)*(1+(s+σ))^k ≤ 2^20 := fun k hk => by
    calc (M+2)*(1+(s+σ))^k ≤ 31*(7/4)^k := by gcongr; linarith
      _ ≤ 31*(7/4)^15 := by gcongr; norm_num
      _ ≤ _ := by norm_num
  have near : ∀ k ≤ N, ∀ i < n, |(near56 (∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) i) : ℝ) -
      2^54*(X i+σ)^k| ≤ (M+2)*(1+(s+σ))^k := by
    intro k hk i hi
    have a := shift_near (k := k) (by omega) (hX i hi) σ0 s0 s1 (by linarith) (u := fun j => u j i) (fun j _ => hp j)
      (fun j hj => (hu j (by omega)).2 i hi)
    have b := near56_near (∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) i)
    have c1 : (5/4:ℝ)^k ≤ (1+(s+σ))^k := by gcongr; linarith
    have c2 : 1 ≤ (1+(s+σ))^k := one_le_pow₀ (by linarith)
    have c3 : (M+2)*(1+(s+σ))^k = M*(1+(s+σ))^k + 2*(1+(s+σ))^k := by ring
    refine ((abs_sub_le _ _ _).trans (add_le_add b a)).trans ?_
    clear a b
    rw [c3]; linarith
  have round : ∀ k, ∃ w, k ≤ N → Holds n (fun i => near56 (∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) i)) w ∧
      ∀ f : ℕ → Bool, roundF (ones n) ((2^57-1)*ones n) (∑ j ∈ Finset.range (k+1), Nat.choose k j*p j*V (k-j))
        (∑ j ∈ Finset.range (k+1), Nat.choose k j*p j) f = f w := by
    intro k
    by_cases c : k ≤ N
    · have l := lanes_sum (n := n) (u := fun j => u (k-j)) (V := fun j => V (k-j)) (a := fun j => Nat.choose k j*p j) (k+1)
        (fun j hj => (hu (k-j) (by omega)).1)
      have B : ∑ j ∈ Finset.range (k+1), Nat.choose k j*p j ≤ 2^61 := by
        have : ((∑ j ∈ Finset.range (k+1), Nat.choose k j*p j : ℕ) : ℝ) ≤ 2^56*(σ+1)^k := by
          rw [add_pow, Finset.mul_sum]
          push_cast
          refine Finset.sum_le_sum fun j _ => ?_
          rw [one_pow]
          have := mul_le_mul_of_nonneg_left (hq j) (Nat.cast_nonneg (α := ℝ) (Nat.choose k j))
          linarith
        have h2 : (σ+1)^k ≤ 32 := by
          calc (σ+1)^k ≤ (5/4)^k := by gcongr; linarith
            _ ≤ (5/4)^15 := by gcongr <;> [norm_num; omega]
            _ ≤ _ := by norm_num
        have : ((∑ j ∈ Finset.range (k+1), Nat.choose k j*p j : ℕ) : ℝ) ≤ 2^61 := this.trans (by linarith)
        exact_mod_cast this
      obtain ⟨w, h, hf⟩ := roundF_spec l B (fun i hi => abs_le_cast (by
        have a := near k c i hi
        have b := top k (by omega)
        have d : |2^54*(X i+σ)^k| ≤ (2:ℝ)^54 := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^54), abs_pow]
          have : |X i+σ|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) ((hX' i hi).trans (by norm_num))
          linarith
        have := abs_sub_abs_le_abs_sub ((near56 (∑ j ∈ Finset.range (k+1), ((Nat.choose k j*p j : ℕ) : ℤ)*u (k-j) i) : ℝ)) (2^54*(X i+σ)^k)
        linarith [show (2:ℝ)^54 + 2^20 ≤ 2^55 by norm_num]))
      exact ⟨w, fun _ => ⟨h, hf⟩⟩
    · exact ⟨0, fun h => absurd h c⟩
  choose w hw using round
  refine ⟨fun k => V k + w k*2^(118*n), ?_, fun f => ?_⟩
  · intro k hk
    refine ⟨_, (hu k hk).1.append (hw k hk).1, fun i hi => ?_⟩
    dsimp only
    split
    · rename_i c
      refine ((hu k hk).2 i c).trans ?_
      have : (1+s)^k ≤ (1+(s+σ))^k := by gcongr; linarith
      have p : 0 ≤ (1+s)^k := by positivity
      nlinarith
    · exact near k hk (i-n) (by omega)
  · exact doubleF_spec _ _ _ N _ V w (fun k hk f => (hw k hk).2 f) (N+1) 0 f (by omega)

end AsIfReal.Tanf
