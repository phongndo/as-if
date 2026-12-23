import AsIf.MathCore.E1Poly
import AsIf.MathCore.RsqrtTools

/-!
Walks for the exponential integral. The kernel starts from known values at one end of a cell, builds Taylor
polynomials from the differential equation, bounds the residual, keeps the polynomial away from the rounding
midpoints, and passes the values at the other end to the next cell.

* `Up`: `E_1` on the inputs above 5/4, with `f = e^-x/x`, `x*f' = -(1+x)*f` and `y' = -f`.
* `Lin`: `G = e^x*E_1` on the same side, with `y' = y - 1/x`.
* `Inv`: both functions below 5/4. There the walk is over the midpoints `m` of the results, and `X` is the input that
  belongs to `m`: `E*X' = -X`, where `E = e^-X` for `E_1`, and `E = 1 - m*X` for `G`.

All polynomials are in units of `2^-U`.
-/

namespace AsIf.E1
open Packed Poly Sweep Cell EFT.Lane MathCore Grid
open Erf (total totalN totalN_eq)
open Arc (lineFrom)
set_option exponentiation.threshold 6000

variable {α : Type}

/-! ### One cell of inputs -/

/-- The inputs that are listed with their results, from `lo` up to `hi`. -/
noncomputable def claims (lo hi : Nat) (test : Nat → Nat → Bool) : List (Nat × Nat) → Bool
  | [] => true
  | c::l => cond (Nat.ble lo c.1 && Nat.blt c.1 hi) (test c.1 c.2) true && claims lo hi test l

theorem claims_sound {lo hi : Nat} {test : Nat → Nat → Bool} {l : List (Nat × Nat)} (h : claims lo hi test l = true)
    {n w : Nat} (m : (n, w) ∈ l) (h1 : lo ≤ n) (h2 : n < hi) : test n w = true := by
  induction l with
  | nil => cases m
  | cons c l ih =>
    simp only [claims, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with e | m
    · subst e
      have := h.1
      rwa [Nat.ble_eq.mpr h1, Nat.blt_eq.mpr h2, Bool.and_self, cond_t] at this
    · exact ih h.2 m

/-- The parameters of a walk. The inputs are `n*2^w/2^(g+r)`, with `2^r` of them in a cell. The sweep has one lane of
precision `t` for each input of a cell and uses the first `d` of the `K+1` coefficients. `T/2^52` is the relative
tolerance. -/
structure Par where
  g : Nat
  w : Nat
  r : Nat
  K : Nat
  U : Nat
  d : Nat
  t : Nat
  T : Nat

/-- Half the spacing of the results in `[2^-e, 2^(1-e))` is `2^-half e`. -/
def half (e : Nat) : Nat := min (e+24) 150

/-- The packed powers of the lane number for a sweep. -/
def Par.lanes (P : Par) : List Nat := spec (wide P.r P.t P.d) (2^P.r) 0 P.d

/-- The first `n` coefficients and the others. -/
noncomputable def headI : Nat → List Int → (List Int → List Int → Bool) → Bool
  | 0, l, f => f [] l
  | _+1, [], f => f [] []
  | n+1, a::l, f => headI n l fun h r => f (a::h) r

theorem headI_eq (n : Nat) (l : List Int) (f : List Int → List Int → Bool) :
    headI n l f = f (l.take n) (l.drop n) := by
  induction n generalizing l f with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l => rw [headI, ih]; rfl

/-- A bound of a polynomial at arguments up to `b`. -/
def bulk (b : Nat) : List Int → Nat
  | [] => 0
  | a::l => a.natAbs + b*bulk b l

noncomputable def bulkI (b : Nat) : List Int → (Nat → Bool) → Bool
  | [], f => f 0
  | a::l, f => bulkI b l fun s => forceNat (a.natAbs + b*s) f

theorem bulkI_eq (b : Nat) (l : List Int) (f : Nat → Bool) : bulkI b l f = f (bulk b l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [bulkI, ih, forceNat_eq, bulk]

theorem le_bulk {b : Nat} (l : List Int) {x : Int} (h : x.natAbs ≤ b) : (eval l x).natAbs ≤ bulk b l := by
  induction l with
  | nil => simp [eval, bulk]
  | cons a l ih =>
    simp only [eval, bulk]
    refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ?_ _)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul h ih

theorem eval_split (n : Nat) (l : List Int) (x : Int) : eval l x = eval (l.take n) x + x^n*eval (l.drop n) x := by
  induction n generalizing l with
  | zero => simp [eval]
  | succ n ih =>
    cases l with
    | nil => simp [eval]
    | cons a l =>
      simp only [List.take_succ_cons, List.drop_succ_cons, eval, Int.pow_succ]
      rw [ih l]
      grind

/-- A sweep over the inputs `lo+j` for `j < n`, where the polynomial `p` has the argument `c*j+s`, at most `b`. The high
coefficients of `p` widen the distance `D`. -/
noncomputable def Par.test (P : Par) (m skip : List Nat) (b lo n : Nat) (c s : Int) (p : List Int) (v D : Nat) : Bool :=
  headI P.d p fun h r => bulkI b r fun R => Cell.clearOnce m P.r P.t P.d skip ⟨lo, n, 1, c, s, h, v, D + b^P.d*R⟩

theorem Par.test_sound {P : Par} {m : List Nat} (hm : m = P.lanes) {skip : List Nat} {b lo n : Nat} {c s : Int}
    {p : List Int} {v D : Nat} (h : P.test m skip b lo n c s p v D = true) {j : Nat} (hj : j < n) (hs : lo+j ∉ skip)
    (hb : (c*j + s).natAbs ≤ b) {z : Int} (hz : z % 2 = 1) : D ≤ (eval p (c*j + s) - z*2^(v+P.t)).natAbs := by
  subst hm
  simp only [Par.test, headI_eq, bulkI_eq] at h
  have key := Cell.clearOnce_sound h hj hs hz
  simp only [Int.one_mul] at key
  have e := eval_split P.d p (c*j + s)
  have r : ((c*j + s)^P.d*eval (p.drop P.d) (c*j + s)).natAbs ≤ b^P.d*bulk b (p.drop P.d) := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (le_bulk _ hb)
  generalize z*2^(v+P.t) = Z at *
  omega

/-- The values of `L` stay away from the midpoints by `D` at the inputs `lo+j` for `j < n`. The argument at `lo` is
`s`. -/
noncomputable def Par.clear (P : Par) (m skip : List Nat) (L : List Int) (D e lo n : Nat) (s : Int) : Bool :=
  Nat.beq n 0 || Nat.ble (half e + P.t) (P.r*P.K + P.U) &&
    P.test m skip (2^P.r) lo n 1 s L (P.r*P.K + P.U - half e - P.t) D

theorem Par.clear_sound {P : Par} {m : List Nat} (hm : m = P.lanes) {skip : List Nat} {L : List Int}
    {D e lo n : Nat} {s : Int} (h : P.clear m skip L D e lo n s = true) {j : Nat} (hj : j < n) (hs : lo+j ∉ skip)
    (hb : ((j:Int) + s).natAbs ≤ 2^P.r) {z : Int} (hz : z % 2 = 1) : half e ≤ P.r*P.K + P.U ∧
      D ≤ (eval L (j + s) - z*2^(P.r*P.K + P.U - half e)).natAbs := by
  simp only [Par.clear, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with h | ⟨le, h⟩
  · omega
  have c := Par.test_sound hm h hj hs (by rwa [Int.one_mul]) hz
  rw [Int.one_mul, show P.r*P.K + P.U - half e - P.t + P.t = P.r*P.K + P.U - half e by omega] at c
  exact ⟨by omega, c⟩

/-- The word `w` is the rounded value `V`, up to `d`, in units of `2^-Z`. -/
noncomputable def nearOk (Z : Nat) (V : Int) (d w : Nat) : Bool :=
  Nat.ble 150 Z && Nat.blt 0 w && Nat.blt w 0x7f800000 &&
  decide (((mid (w-1)*2^(Z-150) + d : Nat) : Int) < V) && decide (V + (d:Int) < ((mid w*2^(Z-150) : Nat) : Int))

theorem nearOk_spec {Z d w : Nat} {V : Int} (h : nearOk Z V d w = true) : 150 ≤ Z ∧ 0 < w ∧ w < 0x7f800000 ∧
    ((mid (w-1)*2^(Z-150) + d : Nat) : Int) < V ∧ V + (d:Int) < ((mid w*2^(Z-150) : Nat) : Int) := by
  simp only [nearOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The tolerance of a cell whose largest value is `y1`. -/
def Par.tol (P : Par) (y1 β : Nat) : Nat := P.T*(y1+β)/2^52 + 1 + β

/-- The inputs `X*2^r + j` for `-2^r ≤ j < 0`, whose polynomial `y` has the value `y0` at `j = 0` and `y1` at
`j = -2^r`, up to `β`. The first `c` of them have results at `2^(1-e)` or above, the others below. -/
noncomputable def Par.band (P : Par) (m : List Nat) (list : List (Nat × Nat)) (skip : List Nat) (y : List Int)
    (X e c y0 y1 β : Nat) : Bool :=
  lineI P.r P.K y fun L =>
  forceNat (2^P.r) fun N => forceNat (X*N - N) fun lo => forceNat (2^(P.r*P.K)) fun u =>
  forceNat (u*P.tol y1 β) fun D => forceNat (u*β) fun d => forceNat (2^P.U*(2^40-1)) fun a => forceNat (2^P.U*(2^40+1)) fun b =>
  Nat.ble y.length (P.K+1) && (Nat.ble c N && (Nat.ble 1 e && (Nat.ble (β*2^40) y0 && (Nat.ble a ((y0+β)*2^(e+40)) &&
  (Nat.ble ((y1+β)*2^(e+40)) (cond (Nat.beq c 0) 2 4*b) &&
  ((Nat.beq c 0 || Arc.evalI L ((c:Int) - 1 - (N:Int)) (fun v => decide (((2*(u*a) : Nat) : Int) ≤ (v + (d:Int))*((2^(e+40) : Nat) : Int))) &&
    Arc.evalI L ((c:Int) - (N:Int)) (fun v => decide ((v - (d:Int))*((2^(e+40) : Nat) : Int) ≤ ((2*(u*b) : Nat) : Int)))) &&
  (claims lo (X*N) (fun n w => Arc.evalI L ((n:Int) - ((X*N : Nat) : Int)) fun V => nearOk (P.r*P.K + P.U) V d w) list &&
  (P.clear m skip L D (e-1) lo c (-(N:Int)) && P.clear m skip L D e (lo+c) (N-c) ((c:Int) - (N:Int))))))))))

/-- What a cell proves, for `L = lineFrom r K y`. -/
structure Band (P : Par) (list : List (Nat × Nat)) (skip : List Nat) (y : List Int) (X e c y0 y1 β : Nat) : Prop where
  len : y.length ≤ P.K+1
  le : c ≤ 2^P.r
  e1 : 1 ≤ e
  small : β*2^40 ≤ y0
  low : 2^P.U*(2^40-1) ≤ (y0+β)*2^(e+40)
  high : (y1+β)*2^(e+40) ≤ cond (Nat.beq c 0) 2 4*(2^P.U*(2^40+1))
  cut : c ≠ 0 → ((2*(2^(P.r*P.K)*(2^P.U*(2^40-1))) : Nat) : Int) ≤
      (eval (lineFrom P.r P.K y) ((c:Int) - 1 - ((2^P.r : Nat) : Int)) + ((2^(P.r*P.K)*β : Nat) : Int))*((2^(e+40) : Nat) : Int) ∧
    (eval (lineFrom P.r P.K y) ((c:Int) - ((2^P.r : Nat) : Int)) - ((2^(P.r*P.K)*β : Nat) : Int))*((2^(e+40) : Nat) : Int) ≤
      ((2*(2^(P.r*P.K)*(2^P.U*(2^40+1))) : Nat) : Int)
  listed : ∀ n w, (n, w) ∈ list → X*2^P.r - 2^P.r ≤ n → n < X*2^P.r →
    nearOk (P.r*P.K + P.U) (eval (lineFrom P.r P.K y) ((n:Int) - ((X*2^P.r : Nat) : Int))) (2^(P.r*P.K)*β) w = true
  up : ∀ j < c, X*2^P.r - 2^P.r + j ∉ skip → ∀ z : Int, z % 2 = 1 → half (e-1) ≤ P.r*P.K + P.U ∧
    2^(P.r*P.K)*P.tol y1 β ≤ (eval (lineFrom P.r P.K y) ((j:Int) - ((2^P.r : Nat) : Int)) -
      z*2^(P.r*P.K + P.U - half (e-1))).natAbs
  down : ∀ j, c ≤ j → j < 2^P.r → X*2^P.r - 2^P.r + j ∉ skip → ∀ z : Int, z % 2 = 1 → half e ≤ P.r*P.K + P.U ∧
    2^(P.r*P.K)*P.tol y1 β ≤ (eval (lineFrom P.r P.K y) ((j:Int) - ((2^P.r : Nat) : Int)) -
      z*2^(P.r*P.K + P.U - half e)).natAbs

theorem band_sound {P : Par} {m : List Nat} (hm : m = P.lanes) {list : List (Nat × Nat)}
    {skip : List Nat} {y : List Int} {X e c y0 y1 β : Nat} (h : P.band m list skip y X e c y0 y1 β = true) :
    Band P list skip y X e c y0 y1 β := by
  simp only [Par.band, lineI_eq, forceNat_eq, Arc.evalI_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨len, le, e2, small, low, high, cut, listed, up, down⟩ := h
  refine ⟨len, le, e2, small, low, high, fun ne => cut.resolve_left ne, fun n w m h1 h2 => claims_sound listed m h1 h2,
    fun j hj hs z hz => ?_, fun j h1 h2 hs z hz => ?_⟩
  · have := Par.clear_sound hm up hj hs (by omega) hz
    rwa [← Int.sub_eq_add_neg] at this
  · have := Par.clear_sound hm down (j := j - c) (by omega)
      (by rwa [Nat.add_assoc, show c + (j-c) = j by omega]) (by omega) hz
    rwa [show ((j-c : Nat) : Int) + ((c:Int) - ((2^P.r : Nat) : Int)) = (j:Int) - ((2^P.r : Nat) : Int) by omega] at this

/-- The place of the next binade: it begins `c` inputs above the lower end of the cell. -/
noncomputable def split (lo N : Nat) (cuts : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  match cuts with
  | [] => f 0 []
  | n::l => cond (Nat.blt lo n && Nat.ble n (lo+N)) (forceNat (Nat.sub n lo) fun c => f c l) (f 0 (n::l))

theorem split_sound {lo N : Nat} {cuts : List Nat} {f : Nat → List Nat → Bool} (h : split lo N cuts f = true) :
    ∃ c l, f c l = true := by
  unfold split at h
  cases cuts with
  | nil => exact ⟨_, _, h⟩
  | cons n l =>
    dsimp only at h
    cases t : Nat.blt lo n && Nat.ble n (lo+N) with
    | true => rw [t, cond_t, forceNat_eq] at h; exact ⟨_, _, h⟩
    | false => rw [t, cond_f] at h; exact ⟨_, _, h⟩

/-! ### `E_1` above 5/4 -/

/-- The coefficients of `t^n` and above of `f`, where `x = (X+t)/G`. `p` and `c` are the last two. -/
def grow (G X : Nat) : Nat → Nat → Int → Int → List Int
  | 0, _, _, c => [c]
  | k+1, n, p, c => c :: grow G X k (n+1) c (-(((G*(n+1)+X : Nat) : Int)*c + p)/((G*(n+1)*X : Nat) : Int))

noncomputable def growI (G X : Nat) : Nat → Nat → Int → Int → (List Int → α) → α
  | 0, _, _, c, f => f [c]
  | k+1, n, p, c, f => forceInt (-(((G*(n+1)+X : Nat) : Int)*c + p)/((G*(n+1)*X : Nat) : Int)) fun d =>
    forceNat (n+1) fun n => growI G X k n c d fun l => f (c::l)

theorem growI_eq (G X k n : Nat) (p c : Int) (f : List Int → α) : growI G X k n p c f = f (grow G X k n p c) := by
  induction k generalizing n p c f with
  | zero => rfl
  | succ k ih => simp only [growI, forceInt_eq, forceNat_eq, ih, grow]

/-- `-∫ f dx`, divided by `t^n`. -/
def fallen (G : Nat) : Nat → List Int → List Int
  | _, [] => []
  | n, a::l => -a/((G*(n+1) : Nat) : Int) :: fallen G (n+1) l

noncomputable def fallenI (G : Nat) : Nat → List Int → (List Int → α) → α
  | _, [], f => f []
  | n, a::l, f => forceInt (-a/((G*(n+1) : Nat) : Int)) fun d => forceNat (n+1) fun n => fallenI G n l fun l => f (d::l)

theorem fallenI_eq (G n : Nat) (l : List Int) (f : List Int → α) : fallenI G n l f = f (fallen G n l) := by
  induction l generalizing n f with
  | nil => rfl
  | cons a l ih => simp only [fallenI, forceInt_eq, forceNat_eq, ih, fallen]

/-- The residual of `x*f' + (1+x)*f = 0`, times `G`. -/
def residF (G X : Nat) (F : List Int) : List Int :=
  plus (times [((G*X : Nat) : Int), (G : Int)] (der F)) (times [((G+X : Nat) : Int), 1] F)
/-- The residual of `y' + f = 0`. -/
def residY (G : Nat) (F Y : List Int) : List Int := plus (scaled G (der Y)) F

/-- The state at the upper end `X/G` of a cell: `f` and `y` there, their relative error `κ/2^66`, and the binade of
`y`. -/
structure State where
  X : Nat
  e : Nat
  f : Nat
  y : Nat
  κ : Nat
deriving DecidableEq

/-- The error of a cell with the largest value `y1`. -/
def spread (κ y1 : Nat) : Nat := κ*(y1+1)/2^65 + 1

noncomputable def Par.up (P : Par) (m : List Nat) (list : List (Nat × Nat)) (skip : List Nat) (fin : State → Bool) :
    Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, X, e, f, y, κ, _ => fin ⟨X, e, f, y, κ⟩
  | i+1, X, e, f, y, κ, cuts =>
    forceNat (2^P.g) fun G => growI G X (P.K-1) 0 0 f fun F => fallenI G 0 F fun Y' => forceNat (2^P.r) fun N =>
    lastI F fun f1 => lastI ((y:Int)::Y') fun y1 => forceNat f1.toNat fun f1 => forceNat y1.toNat fun y1 =>
    derI F (fun a => timesI [((G*X : Nat) : Int), (G : Int)] a fun a => timesI [((G+X : Nat) : Int), 1] F fun b =>
      plusI a b fun R => totalN R 0 fun q => Nat.ble (q*2^66) (X*f)) &&
    (derI ((y:Int)::Y') (fun a => scaledI G a fun a => plusI a F fun R => totalN R 0 fun q => Nat.ble (q*2^66) f) &&
    (Nat.ble 2 X && (Nat.ble κ (2^40) && (Nat.ble 1 f && (Nat.ble f f1 && (Nat.ble 1 y1 &&
    split (X*N - N) N cuts fun c cuts => forceNat (κ+2) fun κ => forceNat (spread κ y1) fun β =>
    P.band m list skip ((y:Int)::Y') X e c y y1 β &&
    forceNat (X-1) fun X => forceNat (cond (Nat.beq c 0) e (e-1)) fun e => up P m list skip fin i X e f1 y1 κ cuts))))))

def Par.polyF (P : Par) (X f : Nat) : List Int := grow (2^P.g) X (P.K-1) 0 0 f
def Par.polyY (P : Par) (X f y : Nat) : List Int := (y:Int) :: fallen (2^P.g) 0 (P.polyF X f)

/-- What a step of `up` checks about its polynomials. -/
structure Link (P : Par) (X f y κ f1 y1 : Nat) : Prop where
  X2 : 2 ≤ X
  κ1 : κ ≤ 2^40
  f0 : 1 ≤ f
  resF : total (residF (2^P.g) X (P.polyF X f))*2^66 ≤ X*f
  resY : total (residY (2^P.g) (P.polyF X f) (P.polyY X f y))*2^66 ≤ f
  endF : eval (P.polyF X f) (-1) = f1
  endY : eval (P.polyY X f y) (-1) = y1

theorem up_step {P : Par} {m : List Nat} (hm : m = P.lanes) {list : List (Nat × Nat)}
    {skip : List Nat} {fin : State → Bool} {i X e f y κ : Nat} {cuts : List Nat}
    (h : P.up m list skip fin (i+1) X e f y κ cuts = true) : ∃ f1 y1 c cuts', Link P X f y κ f1 y1 ∧
      Band P list skip (P.polyY X f y) X e c y y1 (spread (κ+2) y1) ∧
      P.up m list skip fin i (X-1) (cond (Nat.beq c 0) e (e-1)) f1 y1 (κ+2) cuts' = true := by
  simp only [Par.up, growI_eq, fallenI_eq, forceNat_eq, lastI_eq, derI_eq, timesI_eq, scaledI_eq, plusI_eq, totalN_eq,
    Nat.add_zero, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨resF, resY, X2, κ1, f0, ff, y0, h⟩ := h
  obtain ⟨c, l, h⟩ := split_sound h
  rw [Bool.and_eq_true] at h
  refine ⟨_, _, c, l, ⟨X2, κ1, f0, resF, resY, ?_, ?_⟩, band_sound hm h.1, h.2⟩
  · exact (Int.toNat_of_nonneg (by
      have : 1 ≤ (eval (grow (2^P.g) X (P.K-1) 0 0 f) (-1)).toNat := Nat.le_trans f0 ff
      change 0 ≤ eval (grow (2^P.g) X (P.K-1) 0 0 f) (-1)
      omega)).symm
  · exact (Int.toNat_of_nonneg (by
      change 0 ≤ eval ((y:Int) :: fallen (2^P.g) 0 (grow (2^P.g) X (P.K-1) 0 0 f)) (-1)
      omega)).symm

/-! ### `e^x*E_1` above 5/4 -/

/-- Forward coefficients for `y' = y - 1/x`, where `x = (X+t)*W/G`. `one` is `G*2^U` at first, then 0. -/
def ahead (G W X : Nat) : Nat → Nat → Int → Int → Int → List Int
  | 0, _, _, _, c => [c]
  | k+1, n, one, p, c => c :: ahead G W X k (n+1) 0 c ((((W*X : Nat) : Int)*c - ((G*n : Nat) : Int)*c + (W:Int)*p - one)/((G*(n+1)*X : Nat) : Int))

noncomputable def aheadI (G W X : Nat) : Nat → Nat → Int → Int → Int → (List Int → α) → α
  | 0, _, _, _, c, f => f [c]
  | k+1, n, one, p, c, f =>
    forceInt ((((W*X : Nat) : Int)*c - ((G*n : Nat) : Int)*c + (W:Int)*p - one)/((G*(n+1)*X : Nat) : Int)) fun d =>
    forceNat (n+1) fun n => aheadI G W X k n 0 c d fun l => f (c::l)

theorem aheadI_eq (G W X k n : Nat) (one p c : Int) (f : List Int → α) :
    aheadI G W X k n one p c f = f (ahead G W X k n one p c) := by
  induction k generalizing n one p c f with
  | zero => rfl
  | succ k ih => simp only [aheadI, forceInt_eq, forceNat_eq, ih, ahead]

/-- Backward coefficients. They are accurate where a cell is wide, because `y` hardly depends on its start there.
`b` is the coefficient of `1/(X+t)`. -/
def behind (G W X : Nat) : Nat → Nat → Int → List Int
  | 0, _, b => [b/(W:Int)]
  | k+1, n, b => (((G*(n+1) : Nat) : Int)*(behind G W X k (n+1) (-b/(X:Int))).headD 0 + b)/(W:Int) ::
      behind G W X k (n+1) (-b/(X:Int))

noncomputable def behindI (G W X : Nat) : Nat → Nat → Int → (List Int → α) → α
  | 0, _, b, f => forceInt (b/(W:Int)) fun c => f [c]
  | k+1, n, b, f => forceInt (-b/(X:Int)) fun d => forceNat (n+1) fun n' => behindI G W X k n' d fun l =>
    forceInt ((((G*(n+1) : Nat) : Int)*l.headD 0 + b)/(W:Int)) fun c => f (c::l)

theorem behindI_eq (G W X k n : Nat) (b : Int) (f : List Int → α) : behindI G W X k n b f = f (behind G W X k n b) := by
  induction k generalizing n b f with
  | zero => simp only [behindI, forceInt_eq, behind]
  | succ k ih => simp only [behindI, forceInt_eq, forceNat_eq, ih, behind]

/-- The coefficients for a cell with the value `y` at its upper end. -/
def Par.polyG (P : Par) (back : Bool) (X y : Nat) : List Int :=
  cond back (behind (2^P.g) (2^P.w) X P.K 0 (((2^P.g*2^P.U : Nat) : Int)/(X:Int)))
    (ahead (2^P.g) (2^P.w) X P.K 0 ((2^P.g*2^P.U : Nat) : Int) 0 y)

/-- The residual of `x*(y' - y) + 1 = 0`, times `G`. -/
def residG (G W X one : Nat) (Y : List Int) : List Int :=
  plus (times [(X:Int), 1] (plus (scaled G (der Y)) (scaled (-(W:Int)) Y))) [(one:Int)]

noncomputable def Par.lin (P : Par) (m : List Nat) (back : Bool) (list : List (Nat × Nat)) (skip : List Nat)
    (fin : State → Bool) : Nat → Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, X, e, y, β, _ => fin ⟨X, e, 0, y, β⟩
  | i+1, X, e, y, β, cuts =>
    forceNat (2^P.g) fun G => forceNat (2^P.w) fun W => forceNat (2^P.r) fun N =>
    cond back (behindI G W X P.K 0 (((2^P.g*2^P.U : Nat) : Int)/(X:Int))) (aheadI G W X P.K 0 ((2^P.g*2^P.U : Nat) : Int) 0 y) fun Y =>
    lastI Y fun y1 => forceNat y1.toNat fun y1 => forceNat (Y.headD 0).toNat fun y0 =>
    derI Y fun a => scaledI G a fun a => scaledI (-(W:Int)) Y fun b => plusI a b fun a => timesI [(X:Int), 1] a fun a =>
    plusI a [((2^P.g*2^P.U : Nat) : Int)] fun R => totalN R 0 fun q =>
    Nat.ble 2 X && (Nat.ble 1 y1 && (Nat.ble 1 y0 &&
    split (X*N - N) N cuts fun c cuts => forceNat (max (β + (Y.headD 0 - (y:Int)).natAbs) (q/((X-1)*W) + 1)) fun β =>
    P.band m list skip Y X e c y0 y1 β &&
    forceNat (X-1) fun X => forceNat (cond (Nat.beq c 0) e (e-1)) fun e => lin P m back list skip fin i X e y1 β cuts))

/-- The error bound of a cell. -/
def Par.nextG (P : Par) (Y : List Int) (X y β : Nat) : Nat :=
  max (β + (Y.headD 0 - (y:Int)).natAbs) (total (residG (2^P.g) (2^P.w) X (2^P.g*2^P.U) Y)/((X-1)*2^P.w) + 1)

theorem lin_step {P : Par} {m : List Nat} (hm : m = P.lanes) {back : Bool} {list : List (Nat × Nat)}
    {skip : List Nat} {fin : State → Bool} {i X e y β : Nat} {cuts : List Nat}
    (h : P.lin m back list skip fin (i+1) X e y β cuts = true) : ∃ y0 y1 c cuts', 2 ≤ X ∧
      eval (P.polyG back X y) (-1) = (y1 : Nat) ∧ eval (P.polyG back X y) 0 = (y0 : Nat) ∧
      Band P list skip (P.polyG back X y) X e c y0 y1 (P.nextG (P.polyG back X y) X y β) ∧
      P.lin m back list skip fin i (X-1) (cond (Nat.beq c 0) e (e-1)) y1 (P.nextG (P.polyG back X y) X y β) cuts' = true := by
  have key (Y : List Int) (hY : Y = P.polyG back X y) (h : lastI Y (fun y1 => forceNat y1.toNat fun y1 =>
      forceNat (Y.headD 0).toNat fun y0 => derI Y fun a => scaledI (2^P.g : Nat) a fun a => scaledI (-((2^P.w : Nat):Int)) Y fun b =>
      plusI a b fun a => timesI [(X:Int), 1] a fun a => plusI a [((2^P.g*2^P.U : Nat) : Int)] fun R => totalN R 0 fun q =>
      Nat.ble 2 X && (Nat.ble 1 y1 && (Nat.ble 1 y0 && split (X*2^P.r - 2^P.r) (2^P.r) cuts fun c cuts =>
        forceNat (max (β + (Y.headD 0 - (y:Int)).natAbs) (q/((X-1)*2^P.w) + 1)) fun β =>
        P.band m list skip Y X e c y0 y1 β && forceNat (X-1) fun X => forceNat (cond (Nat.beq c 0) e (e-1)) fun e =>
          P.lin m back list skip fin i X e y1 β cuts))) = true) : ∃ y0 y1 c cuts', 2 ≤ X ∧
      eval (P.polyG back X y) (-1) = (y1 : Nat) ∧ eval (P.polyG back X y) 0 = (y0 : Nat) ∧
      Band P list skip (P.polyG back X y) X e c y0 y1 (P.nextG (P.polyG back X y) X y β) ∧
      P.lin m back list skip fin i (X-1) (cond (Nat.beq c 0) e (e-1)) y1 (P.nextG (P.polyG back X y) X y β) cuts' = true := by
    simp only [forceNat_eq, lastI_eq, derI_eq, timesI_eq, scaledI_eq, plusI_eq, totalN_eq, Nat.add_zero,
      Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨X2, y1, y0, h⟩ := h
    obtain ⟨c, l, h⟩ := split_sound h
    rw [Bool.and_eq_true] at h
    subst hY
    refine ⟨_, _, c, l, X2, (Int.toNat_of_nonneg (by omega)).symm, ?_, band_sound hm h.1, h.2⟩
    have e : eval (P.polyG back X y) 0 = (P.polyG back X y).headD 0 := by
      cases P.polyG back X y with
      | nil => rfl
      | cons a l => simp [eval]
    rw [e]
    exact (Int.toNat_of_nonneg (by omega)).symm
  cases back with
  | true =>
    simp only [Par.lin, cond_t, behindI_eq] at h
    simp only [forceNat_eq (2^P.g), forceNat_eq (2^P.w), forceNat_eq (2^P.r)] at h
    exact key _ rfl h
  | false =>
    simp only [Par.lin, cond_f, aheadI_eq] at h
    simp only [forceNat_eq (2^P.g), forceNat_eq (2^P.w), forceNat_eq (2^P.r)] at h
    exact key _ rfl h

end AsIf.E1
