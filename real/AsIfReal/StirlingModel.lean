import AsIfReal.Nearest
import AsIf.MathCore.StirlingModel

/-! What the Taylor models of `AsIf.MathCore.StirlingModel` say about real numbers. -/

namespace AsIfReal.Stirling
open AsIf AsIf.Stirling AsIf.Sweep AsIf.Packed AsIf.EFT.Lane
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000

/-- The value of a polynomial with integer coefficients at a real number. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c::l, v => c + v*ev l v

/-- The model holds for the value `y` at `v`. -/
def Near (P : ℕ) (m : Model) (v y : ℝ) : Prop := |y*2^P - ev m.c v| ≤ m.e

variable {P K : ℕ} {a b : Model} {v x y : ℝ}

theorem ev_axpy (s : ℤ) (p q : List ℤ) (v : ℝ) : ev (axpy s p q) v = ev p v + s*ev q v := by
  induction q generalizing p with
  | nil => cases p <;> simp [axpy, ev]
  | cons b q ih => cases p <;> simp only [axpy, ev, ih] <;> push_cast <;> ring

theorem ev_conv (p q : List ℤ) (v : ℝ) : ev (conv p q) v = ev p v*ev q v := by
  induction p with
  | nil => simp [conv, ev]
  | cons a p ih => simp only [conv, ev_axpy, ev, ih]; push_cast; ring

theorem ev_abs (hv : |v| ≤ 1) (l : List ℤ) : |ev l v| ≤ norm l := by
  induction l with
  | nil => simp [ev, AsIf.Stirling.norm]
  | cons a l ih =>
    simp only [ev, AsIf.Stirling.norm]
    have h := abs_add_le (a:ℝ) (v*ev l v)
    have m : |v*ev l v| ≤ norm l := by
      rw [abs_mul]
      calc |v| * |ev l v| ≤ 1*norm l := by gcongr
        _ = _ := one_mul _
    have n : ((a.natAbs : ℕ) : ℝ) = |(a:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    push_cast [n]; linarith

theorem floor_near (a : ℤ) {m : ℕ} (hm : 0 < m) : |(a:ℝ)/m - ((a/(m:ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have d : (m:ℝ)*((a/(m:ℤ) : ℤ) : ℝ) + ((a%(m:ℤ) : ℤ) : ℝ) = a := by exact_mod_cast Int.mul_ediv_add_emod a m
  have r0 : (0:ℝ) ≤ ((a%(m:ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a (by omega)
  have r1 : ((a%(m:ℤ) : ℤ) : ℝ) ≤ m := by exact_mod_cast (Int.emod_lt_of_pos a (by omega)).le
  have e : (a:ℝ)/m - ((a/(m:ℤ) : ℤ) : ℝ) = ((a%(m:ℤ) : ℤ) : ℝ)/m := by
    rw [eq_div_iff m0.ne', sub_mul, div_mul_cancel₀ _ m0.ne']; linarith
  rw [e, abs_of_nonneg (by positivity)]
  exact (div_le_one m0).mpr r1

theorem trim_near {m : ℕ} (hm : 0 < m) (hv : |v| ≤ 1) (n : ℕ) (l : List ℤ) :
    |ev l v/m - ev (trim m n l) v| ≤ n + (norm (l.drop n) : ℝ)/m := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  induction l generalizing n with
  | nil =>
    have : ev (trim m n []) v = 0 := by cases n <;> rfl
    rw [this]; simp only [ev, zero_div, _root_.sub_zero, abs_zero]; positivity
  | cons a l ih =>
    cases n with
    | zero =>
      simp only [trim, ev, List.drop_zero, Nat.cast_zero, zero_add, _root_.sub_zero]
      rw [abs_div, abs_of_pos m0]
      have := ev_abs hv (a::l)
      simp only [ev] at this
      gcongr
    | succ n =>
      simp only [trim, ev, List.drop_succ_cons]
      have e : ((a:ℝ) + v*ev l v)/m - (((a/(m:ℤ) : ℤ) : ℝ) + v*ev (trim m n l) v) =
          ((a:ℝ)/m - ((a/(m:ℤ) : ℤ) : ℝ)) + v*(ev l v/m - ev (trim m n l) v) := by ring
      rw [e]
      have t := abs_add_le ((a:ℝ)/m - ((a/(m:ℤ) : ℤ) : ℝ)) (v*(ev l v/m - ev (trim m n l) v))
      have w : |v*(ev l v/m - ev (trim m n l) v)| ≤ 1*(n + (norm (l.drop n) : ℝ)/m) := by
        rw [abs_mul]; gcongr; exact ih n
      have := floor_near a hm
      push_cast; linarith

theorem Near.add (ha : Near P a v x) (hb : Near P b v y) : Near P (a.add b) v (x+y) := by
  unfold Near Model.add at *
  simp only [ev_axpy]
  have := abs_add_le (x*2^P - ev a.c v) (y*2^P - ev b.c v)
  rw [show (x+y)*2^P - (ev a.c v + ((1:ℤ):ℝ)*ev b.c v) = (x*2^P - ev a.c v) + (y*2^P - ev b.c v) by push_cast; ring]
  push_cast; linarith

theorem Near.axpy (ha : Near P a v x) (s : ℤ) (hb : Near P b v y) : Near P (a.axpy s b) v (x+s*y) := by
  unfold Near Model.axpy at *
  simp only [ev_axpy]
  have t := abs_add_le (x*2^P - ev a.c v) (s*(y*2^P - ev b.c v))
  rw [show (x+s*y)*2^P - (ev a.c v + (s:ℝ)*ev b.c v) = (x*2^P - ev a.c v) + s*(y*2^P - ev b.c v) by ring]
  have n : ((s.natAbs : ℕ) : ℝ) = |(s:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have w : |(s:ℝ)*(y*2^P - ev b.c v)| ≤ |(s:ℝ)| * b.e := by rw [abs_mul]; gcongr
  push_cast [n]; linarith

theorem floor_le' (s m : ℕ) (hm : 0 < m) : (s:ℝ)/m ≤ (s/m : ℕ) + 1 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ m0]
  exact_mod_cast (Nat.lt_mul_div_succ s hm).le.trans (by rw [Nat.mul_comm])

theorem floor_lt' (s m : ℕ) (hm : 0 < m) : (s:ℝ)/m < (s/m : ℕ) + 1 := by
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  rw [div_lt_iff₀ m0]
  have := Nat.lt_mul_div_succ s hm
  have : (s:ℝ) < (m*(s/m + 1) : ℕ) := by exact_mod_cast this
  push_cast at this
  linarith

theorem Near.mul (hv : |v| ≤ 1) (ha : Near P a v x) (hb : Near P b v y) :
    Near P (a.mul (2^P) K b) v (x*y) := by
  unfold Near at *
  have p0 : (0:ℝ) < 2^P := by positivity
  have hm : 0 < 2^P := Nat.pow_pos (by decide)
  have A := ev_abs hv a.c
  have B := ev_abs hv b.c
  have T := trim_near hm hv K (conv a.c b.c)
  have F := floor_le' (norm a.c*b.e + norm b.c*a.e + a.e*b.e + norm ((conv a.c b.c).drop K)) (2^P) hm
  rw [ev_conv] at T
  unfold Model.mul
  dsimp only
  push_cast at T F ⊢
  generalize ev a.c v = p at *
  generalize ev b.c v = q at *
  generalize ev (trim (2^P) K (conv a.c b.c)) v = t at *
  obtain ⟨d, hd⟩ : ∃ d, d = x*2^P - p := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = y*2^P - q := ⟨_, rfl⟩
  rw [← hd] at ha; rw [← hg] at hb
  have e : x*y*2^P - t = (p*g + q*d + d*g)/2^P + (p*q/2^P - t) := by
    rw [hd, hg]; field_simp; ring
  have s1 : |p*g + q*d + d*g| ≤ norm a.c*b.e + norm b.c*a.e + a.e*b.e := by
    have a1 := abs_add_le (p*g + q*d) (d*g)
    have a2 := abs_add_le (p*g) (q*d)
    have m1 : |p*g| ≤ norm a.c*b.e := by rw [abs_mul]; gcongr
    have m2 : |q*d| ≤ norm b.c*a.e := by rw [abs_mul]; gcongr
    have m3 : |d*g| ≤ a.e*b.e := by rw [abs_mul]; gcongr
    linarith
  have s2 : |(p*g + q*d + d*g)/2^P| ≤ (norm a.c*b.e + norm b.c*a.e + a.e*b.e)/2^P := by
    rw [abs_div, abs_of_pos p0]; gcongr
  have s3 := abs_add_le ((p*g + q*d + d*g)/2^P) (p*q/2^P - t)
  rw [e]
  rw [add_div] at F
  linarith

theorem Near.div (hv : |v| ≤ 1) (ha : Near P a v x) {d : ℕ} (hd : 0 < d) : Near P (a.div d) v (x/d) := by
  unfold Near at *
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  have T := trim_near hd hv a.c.length a.c
  have F := floor_le' a.e d hd
  unfold Model.div
  dsimp only
  rw [List.drop_length] at T
  have z : ((norm ([] : List ℤ) : ℕ) : ℝ)/d = 0 := by simp [AsIf.Stirling.norm]
  rw [z, add_zero] at T
  have e : x/d*2^P - ev (trim d a.c.length a.c) v = (x*2^P - ev a.c v)/d + (ev a.c v/d - ev (trim d a.c.length a.c) v) := by ring
  have s := abs_add_le ((x*2^P - ev a.c v)/d) (ev a.c v/d - ev (trim d a.c.length a.c) v)
  have w : |(x*2^P - ev a.c v)/d| ≤ a.e/d := by rw [abs_div, abs_of_pos d0]; gcongr
  rw [e]; push_cast; linarith

theorem near_const {c : ℤ} {y : ℝ} (h : |y*2^P - c| ≤ 1) : Near P ⟨[c], 1⟩ v y := by
  unfold Near; simpa [ev] using h

/-! The reciprocal of a linear function. -/

theorem line_pos {A : ℕ} {H : ℤ} (hA : 0 < A) (hH : 2*|H| ≤ A) (hv : |v| ≤ 1) : 0 < (A:ℝ) + H*v := by
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  have r : (2:ℝ)*|(H:ℝ)| ≤ A := by exact_mod_cast hH
  have m : |(H:ℝ)*v| ≤ |(H:ℝ)| * 1 := by rw [abs_mul]; gcongr
  linarith [(abs_le.mp m).1]

/-- Both geometric series, for a coefficient `c` close to a real number `C`. -/
theorem geo_near {N A : ℕ} {H : ℤ} (hA : 0 < A) (hH : 2*|H| ≤ A) (hv : |v| ≤ 1) (n k : ℕ) {c : ℤ} {C : ℝ}
    (hc : |C - c| ≤ 2) :
    let G := 1/(1 + (H:ℝ)/A*v)
    let q := -((H:ℝ)/A*v)
    let z := (geo N H A n k c).2.2
    |C*G - ev (geo N H A n k c).1 v| ≤ 2*n + 2*((z.natAbs : ℕ) + 2) ∧
    |(N:ℝ)/A*(C*((k+1)*G + q*G^2)) - ev (geo N H A n k c).2.1 v| ≤
      n*(2*(k+n)*((N:ℝ)/A) + 1) + ((z.natAbs : ℕ) + 2)*(2*(k+n)+4)*((N:ℝ)/A) := by
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  have r1 : |(H:ℝ)/A| ≤ 1/2 := by
    have : (2:ℝ)*|(H:ℝ)| ≤ A := by exact_mod_cast hH
    rw [abs_div, abs_of_pos A0, div_le_iff₀ A0]; linarith
  have R : |(H:ℝ)/A*v| ≤ 1/2 := by
    rw [abs_mul]
    calc |(H:ℝ)/A| * |v| ≤ 1/2*1 := by gcongr
      _ = _ := by norm_num
  have t0 : (0:ℝ) ≤ (N:ℝ)/A := by positivity
  intro G q
  have qa : |q| ≤ 1/2 := by change |-((H:ℝ)/A*v)| ≤ _; rwa [abs_neg]
  have den : 0 < 1 + (H:ℝ)/A*v := by have := (abs_le.mp R).1; linarith
  have Gq : G = 1 + q*G := by
    have e : (1 + (H:ℝ)/A*v)*(1/(1 + (H:ℝ)/A*v)) = 1 := mul_one_div_cancel den.ne'
    change 1/(1 + (H:ℝ)/A*v) = 1 + -((H:ℝ)/A*v)*(1/(1 + (H:ℝ)/A*v))
    linear_combination e
  have G0 : 0 < G := by change 0 < 1/(1 + (H:ℝ)/A*v); positivity
  have G2 : G ≤ 2 := by
    change 1/(1 + (H:ℝ)/A*v) ≤ 2
    rw [div_le_iff₀ den]; have := (abs_le.mp R).1; linarith
  have qv : q = -((H:ℝ)/A)*v := by change -((H:ℝ)/A*v) = _; ring
  clear_value G q
  induction n generalizing k c C with
  | zero =>
    simp only [geo, ev, _root_.sub_zero, Nat.cast_zero, mul_zero, zero_add, add_zero, zero_mul]
    have n : ((c.natAbs : ℕ) : ℝ) = |(c:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    have Cz : |C| ≤ (c.natAbs : ℕ) + 2 := by
      rw [n]; have := abs_add_le (C - c) c; rw [sub_add_cancel] at this; linarith
    constructor
    · rw [abs_mul, abs_of_pos G0]
      calc |C| * G ≤ ((c.natAbs : ℕ) + 2)*2 := by gcongr
        _ = _ := by ring
    · have g : |((k:ℝ)+1)*G + q*G^2| ≤ 2*(k:ℝ) + 4 := by
        have s := abs_add_le (((k:ℝ)+1)*G) (q*G^2)
        have s1 : |((k:ℝ)+1)*G| ≤ ((k:ℝ)+1)*2 := by
          rw [abs_mul, abs_of_pos G0, abs_of_nonneg (by positivity)]; gcongr
        have s2 : |q*G^2| ≤ 1/2*(2:ℝ)^2 := by rw [abs_mul, abs_of_pos (pow_pos G0 2)]; gcongr
        linarith
      rw [abs_mul, abs_mul, abs_of_nonneg t0]
      calc (N:ℝ)/A * (|C| * |((k:ℝ)+1)*G + q*G^2|) ≤ (N:ℝ)/A*(((c.natAbs : ℕ) + 2)*(2*k+4)) := by gcongr
        _ = _ := by ring
  | succ n ih =>
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = -(c*H)/(A:ℤ) := ⟨_, rfl⟩
    have near : |C*(-((H:ℝ)/A)) - d| ≤ 2 := by
      have f := floor_near (-(c*H)) hA
      rw [← hd] at f
      have e : C*(-((H:ℝ)/A)) - d = -((C - c)*((H:ℝ)/A)) + (((-(c*H) : ℤ) : ℝ)/A - d) := by push_cast; ring
      have m : |-((C - c)*((H:ℝ)/A))| ≤ 2*(1/2) := by rw [abs_neg, abs_mul]; gcongr
      rw [e]
      have := abs_add_le (-((C - c)*((H:ℝ)/A))) (((-(c*H) : ℤ) : ℝ)/A - d)
      linarith
    obtain ⟨i1, i2⟩ := ih (k+1) near
    simp only [geo, ← hd, ev]
    rw [Nat.cast_add, Nat.cast_one] at i2
    generalize (geo N H A n (k+1) d).1 = l at *
    generalize (geo N H A n (k+1) d).2.1 = s at *
    generalize ((((geo N H A n (k+1) d).2.2).natAbs : ℕ) : ℝ) = z at *
    constructor
    · have e : C*G - (c + v*ev l v) = (C - c) + v*(C*(-((H:ℝ)/A))*G - ev l v) := by
        have : C*G = C + C*(q*G) := by linear_combination C*Gq
        rw [this, qv]; ring
      have t := abs_add_le (C - c) (v*(C*(-((H:ℝ)/A))*G - ev l v))
      have m : |v*(C*(-((H:ℝ)/A))*G - ev l v)| ≤ 1*(2*n + 2*(z+2)) := by rw [abs_mul]; gcongr
      rw [e]; push_cast; linarith
    · obtain ⟨b, hb⟩ : ∃ b : ℤ, b = ((k+1 : ℕ) : ℤ)*(c*(N:ℤ))/(A:ℤ) := ⟨_, rfl⟩
      have f := floor_near (((k+1 : ℕ) : ℤ)*(c*(N:ℤ))) hA
      rw [← hb] at f ⊢
      have near2 : |(N:ℝ)/A*C*(k+1) - b| ≤ (k+1)*2*((N:ℝ)/A) + 1 := by
        have e : (N:ℝ)/A*C*(k+1) - b = (k+1)*(C - c)*((N:ℝ)/A) + (((((k+1 : ℕ) : ℤ)*(c*(N:ℤ)) : ℤ) : ℝ)/A - b) := by
          push_cast; ring
        have m : |((k:ℝ)+1)*(C - c)*((N:ℝ)/A)| ≤ (k+1)*2*((N:ℝ)/A) := by
          rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg (by positivity : (0:ℝ) ≤ k+1)]; gcongr
        rw [e]
        have := abs_add_le (((k:ℝ)+1)*(C - c)*((N:ℝ)/A)) ((((((k+1 : ℕ) : ℤ)*(c*(N:ℤ)) : ℤ) : ℝ)/A - b))
        linarith
      have e : (N:ℝ)/A*(C*((k+1)*G + q*G^2)) - (b + v*ev s v) = ((N:ℝ)/A*C*(k+1) - b) +
          v*((N:ℝ)/A*(C*(-((H:ℝ)/A))*((k+1+1)*G + q*G^2)) - ev s v) := by
        have : ((k:ℝ)+1)*G + q*G^2 = (k+1) + q*((k+1+1)*G + q*G^2) := by linear_combination ((k:ℝ)+1 + q*G)*Gq
        rw [this, qv]; ring
      have t := abs_add_le ((N:ℝ)/A*C*(k+1) - b) (v*((N:ℝ)/A*(C*(-((H:ℝ)/A))*((k+1+1)*G + q*G^2)) - ev s v))
      have m : |v*((N:ℝ)/A*(C*(-((H:ℝ)/A))*((k+1+1)*G + q*G^2)) - ev s v)| ≤
          1*(n*(2*(k+1+n)*((N:ℝ)/A) + 1) + (z+2)*(2*(k+1+n)+4)*((N:ℝ)/A)) := by rw [abs_mul]; gcongr
      have n0 : (0:ℝ) ≤ n*((N:ℝ)/A) := by positivity
      rw [e]; push_cast; nlinarith

/-- The two models of a reciprocal. -/
theorem recip_near {N A : ℕ} {H : ℤ} (hA : 0 < A) (hH : 2*|H| ≤ A) (hv : |v| ≤ 1) :
    Near P (recip (2^P) K N H A).1 v (N/(A+H*v)) ∧ Near P (recip (2^P) K N H A).2 v ((N/(A+H*v))^2) := by
  have A0 : (0:ℝ) < A := by exact_mod_cast hA
  have p0 : (0:ℝ) < 2^P := by positivity
  have C : |(2:ℝ)^P*N/A - (((2^P*N/A : ℕ) : ℤ) : ℝ)| ≤ 2 := by
    have := floor_near ((2^P*N : ℕ) : ℤ) hA
    have c : (((2^P*N : ℕ) : ℤ)/(A:ℤ)) = ((2^P*N/A : ℕ) : ℤ) := by push_cast; rfl
    rw [c] at this
    push_cast at this ⊢
    linarith
  obtain ⟨g1, g2⟩ := geo_near (N := N) hA hH hv K 0 C
  have den : 0 < (A:ℝ) + H*v := line_pos hA hH hv
  have den' : 1 + (H:ℝ)/A*v = (A+H*v)/A := by field_simp
  have T := floor_le' N A hA
  unfold Near recip
  dsimp only at g1 g2 ⊢
  rw [den'] at g1 g2
  generalize geo N H A K 0 ((2^P*N/A : ℕ) : ℤ) = r at *
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((r.2.2.natAbs : ℕ) : ℝ) := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by rw [hz]; positivity
  rw [← hz] at g1 g2
  have e1 : ((2*K + 2*r.2.2.natAbs + 4 : ℕ) : ℝ) = 2*K + 2*z + 4 := by rw [hz]; push_cast; ring
  have e2 : (((2*K*K + (r.2.2.natAbs+2)*(2*K+4))*(N/A+1) + K : ℕ) : ℝ) =
      (2*K*K + (z+2)*(2*K+4))*(((N/A : ℕ) : ℝ)+1) + K := by rw [hz]; push_cast; ring
  constructor
  · rw [show (N:ℝ)/(A+H*v)*2^P = 2^P*N/A*(1/((A+H*v)/A)) by field_simp, e1]
    refine g1.trans ?_
    linarith
  · rw [show ((N:ℝ)/(A+H*v))^2*2^P = (N:ℝ)/A*(2^P*N/A*(((0:ℕ)+1)*(1/((A+H*v)/A)) + -((H:ℝ)/A*v)*(1/((A+H*v)/A))^2)) by
      field_simp; push_cast; ring, e2]
    refine g2.trans ?_
    have c0 : 0 ≤ 2*(K:ℝ)*K + (z+2)*(2*K+4) := by positivity
    have m := mul_le_mul_of_nonneg_left T c0
    simp only [Nat.cast_zero, zero_add]
    linarith [m]

theorem const_near {n : ℤ} {d : ℕ} (hd : 0 < d) : Near P (Model.const (n*((2^P : ℕ) : ℤ)/(d:ℤ))) v (n/d) := by
  refine near_const ?_
  have := floor_near (n*((2^P : ℕ) : ℤ)) hd
  rw [show (n:ℝ)/d*2^P = ((n*((2^P : ℕ) : ℤ) : ℤ) : ℝ)/d by push_cast; ring]
  exact this

/-! The polynomials stay away from the numbers of 25 bits. -/

/-- `y` has a relative distance of more than `ε` from all odd numbers of 25 bits, times powers of two. These
are the midpoints of the words of 24 bits. -/
def Clear (ε y : ℝ) : Prop := ∀ (z : ℕ) (j : ℤ), 2^24 < z → z < 2^25 → z % 2 = 1 → ε*y < |y - z*2^j|

theorem Clear.scale {ε y : ℝ} (h : Clear ε y) (s : ℤ) : Clear ε (y*2^s) := by
  intro z j a b c
  have p : (0:ℝ) < 2^s := by positivity
  have := h z (j-s) a b c
  rw [show y*2^s - z*2^j = (y - z*2^(j-s))*2^s by rw [zpow_sub₀ two_ne_zero]; field_simp, abs_mul, abs_of_pos p,
    ← mul_assoc]
  exact mul_lt_mul_of_pos_right this p

theorem ev_lineFrom (g : ℕ) (l : List ℤ) (n : ℕ) (hn : l.length ≤ n+1) (i : ℤ) :
    ((Poly.eval (Arc.lineFrom g n l) i : ℤ) : ℝ) = 2^(g*n)*ev l (i/2^g) := by
  induction l generalizing n with
  | nil => simp [Arc.lineFrom, Poly.eval, ev]
  | cons c l ih =>
    cases n with
    | zero =>
      have : l = [] := by cases l with
        | nil => rfl
        | cons a l => simp at hn
      subst this; simp [Arc.lineFrom, Poly.eval, ev]
    | succ n =>
      simp only [Arc.lineFrom, Poly.eval, ev, Nat.add_sub_cancel]
      push_cast
      rw [ih n (by simpa using hn), Nat.mul_succ, pow_add]
      field_simp

/-- The sweep of one piece, for a step `2^(h-24)`. -/
theorem sweeps_sound {s : Shape} {S : Moments} (hS : S.Of (Cell.width s.k s.t) (2^s.k)) {a : Model} {start h i : ℕ}
    {skip : List ℕ} (H : s.sweeps S a start h skip = true) (hi : i < 2^s.l) (hs : start + i ∉ skip)
    {y : ℝ} (at1 : |(((i:ℤ) - 2^(s.l-1) : ℤ) : ℝ)/2^(s.l-1)| ≤ 1)
    (near : Near s.P a (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1)) y) {z : ℤ} (hz : z % 2 = 1) :
    24 ≤ h ∧ (s.eps:ℝ)/2^60*(y*2^s.P) < |y*2^s.P - z*2^(h-24)| := by
  unfold Shape.sweeps at H
  simp only [forceNat_eq, forceInts_eq, Bool.and_eq_true, Nat.ble_eq] at H
  obtain ⟨⟨h1, h2⟩, H⟩ := H
  refine ⟨h2, ?_⟩
  have c := Cell.Cell.clear_sound hS H (n := i) hi hs hz
  dsimp only at c
  rw [one_mul, one_mul, ← sub_eq_add_neg] at c
  obtain ⟨j, hj⟩ : ∃ j, j = (s.l-1)*(a.c.length-1) := ⟨_, rfl⟩
  have c : (((s.eps*a.hi/2^60 + a.e + 1)*2^((s.l-1)*(a.c.length-1)) : ℕ) : ℝ) ≤
      |((Poly.eval (Arc.lineFrom (s.l-1) (a.c.length-1) a.c) ((i:ℤ) - 2^(s.l-1)) : ℤ) : ℝ) - z*2^(h-24)*2^j| := by
    have e : (z:ℝ)*2^(h-24)*2^j = ((z*2^(h - 24 + (s.l-1)*(a.c.length-1) - s.t + s.t) : ℤ) : ℝ) := by
      rw [show h - 24 + (s.l-1)*(a.c.length-1) - s.t + s.t = (h-24) + j by omega, pow_add]; push_cast; ring
    rw [e, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast c
  rw [ev_lineFrom _ _ _ (by omega), ← hj] at c
  have p : (0:ℝ) < 2^j := by positivity
  rw [show (2:ℝ)^j*ev a.c (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1)) - z*2^(h-24)*2^j =
    (ev a.c (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1)) - z*2^(h-24))*2^j by ring, abs_mul, abs_of_pos p] at c
  push_cast only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at c
  have c := le_of_mul_le_mul_right c p
  have f := floor_lt' (s.eps*a.hi) (2^60) (by decide)
  have b := ev_abs at1 a.c
  unfold Near at near
  generalize ev a.c (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1)) = q at *
  have up : y*2^s.P ≤ a.hi := by
    unfold Model.hi; push_cast; linarith [(abs_le.mp near).2, (abs_le.mp b).2]
  have g : (s.eps:ℝ)/2^60*(y*2^s.P) ≤ (s.eps:ℝ)/2^60*a.hi := by gcongr
  have tri := abs_add_le (y*2^s.P - z*2^(h-24)) (-(y*2^s.P - q))
  rw [abs_neg, show y*2^s.P - z*2^(h-24) + -(y*2^s.P - q) = q - z*2^(h-24) by ring] at tri
  push_cast at c f
  rw [mul_div_right_comm] at f
  linarith

theorem below_gap {ε Y : ℝ} (hε : ε ≤ 1/2^30) {h : ℕ} (lo : 2^h ≤ Y) {z : ℕ} {j : ℤ} (hz : z < 2^25)
    (hj : j ≤ h - 25) : ε*Y < |Y - z*2^j| := by
  have H : (0:ℝ) < 2^h := by positivity
  have z1 : (z:ℝ) ≤ 2^25 - 1 := by
    have : z + 1 ≤ 2^25 := hz
    have : ((z + 1 : ℕ) : ℝ) ≤ (2^25 : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  have m : (z:ℝ)*2^j ≤ (2^25 - 1)*(2^h/2^25) := by
    have : (2:ℝ)^j ≤ 2^h/2^25 := by
      refine (zpow_le_zpow_right₀ one_le_two hj).trans (le_of_eq ?_)
      rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
    have p0 : (0:ℝ) ≤ 2^j := by positivity
    exact mul_le_mul z1 this p0 (by norm_num)
  have e : ε*Y ≤ 1/2^30*Y := by gcongr; linarith
  have : ε*Y < Y - z*2^j := by
    have : (2^25 - 1)*(2^h/2^25) = (1 - 1/2^25)*(2:ℝ)^h := by ring
    have : (1 - 1/2^25)*(2:ℝ)^h ≤ (1 - 1/2^25)*Y := mul_le_mul_of_nonneg_left lo (by norm_num)
    linarith
  exact this.trans_le (le_abs_self _)

theorem above_gap {ε Y : ℝ} (hε : ε ≤ 1/2^30) {h : ℕ} (Y0 : 0 < Y) (hi : Y < 2^(h+1)) {z : ℕ} {j : ℤ} (hz : 2^24 < z)
    (hj : (h:ℤ) - 23 ≤ j) : ε*Y < |Y - z*2^j| := by
  have z1 : (2:ℝ)^24 + 1 ≤ z := by
    have : ((2^24 + 1 : ℕ) : ℝ) ≤ z := by exact_mod_cast hz
    push_cast at this; linarith
  have m : ((2:ℝ)^24 + 1)*(2^(h+1)/2^24) ≤ z*2^j := by
    have : (2:ℝ)^(h+1)/2^24 ≤ 2^j := by
      refine (le_of_eq ?_).trans (zpow_le_zpow_right₀ one_le_two hj)
      rw [zpow_sub₀ two_ne_zero, zpow_natCast, pow_succ]; norm_num; ring
    gcongr
  have e : ε*Y ≤ 1/2^30*Y := by gcongr
  have : ε*Y < z*2^j - Y := by
    have : ((2:ℝ)^24 + 1)*(2^(h+1)/2^24) = 2^(h+1) + 2^(h+1)/2^24 := by ring
    linarith
  rw [abs_sub_comm]
  exact this.trans_le (le_abs_self _)

theorem Near.lower (hv : |v| ≤ 1) (near : Near P a v y) : (a.lo : ℝ) ≤ y*2^P := by
  unfold Near at near
  have n := (abs_le.mp near).1
  unfold Model.lo
  cases h : a.c with
  | nil => rw [h] at n; simp only [ev, List.headD_nil, List.tail_nil, AsIf.Stirling.norm] at *; push_cast; linarith
  | cons c l =>
    rw [h] at n
    simp only [ev, List.headD_cons, List.tail_cons] at *
    have m : |v*ev l v| ≤ 1*norm l := by rw [abs_mul]; gcongr; exact ev_abs hv l
    push_cast; linarith [(abs_le.mp m).1]

theorem Near.upper (hv : |v| ≤ 1) (near : Near P a v y) : y*2^P ≤ (a.hi : ℝ) := by
  unfold Near at near
  unfold Model.hi; push_cast; linarith [(abs_le.mp near).2, (abs_le.mp (ev_abs hv a.c)).2]

theorem piece_sound {s : Shape} {S : Moments} (hS : S.Of (Cell.width s.k s.t) (2^s.k)) {a : Model} {start h i : ℕ}
    {skip : List ℕ} (H : s.piece S a start h skip = true) (hi : i < 2^s.l) (hs : start + i ∉ skip)
    (hε : s.eps ≤ 2^30) {y : ℝ} (at1 : |(((i:ℤ) - 2^(s.l-1) : ℤ) : ℝ)/2^(s.l-1)| ≤ 1)
    (near : Near s.P a (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1)) y) : Clear ((s.eps:ℝ)/2^60) y := by
  have hε : (s.eps:ℝ)/2^60 ≤ 1/2^30 := by
    have : (s.eps:ℝ) ≤ (2^30 : ℕ) := by exact_mod_cast hε
    push_cast at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (s.eps:ℝ)*2^30 ≤ 2^30*2^30 := mul_le_mul_of_nonneg_right (by norm_num; linarith) (by positivity)
      _ = _ := by norm_num
  have p0 : (0:ℝ) < 2^s.P := by positivity
  suffices C : Clear ((s.eps:ℝ)/2^60) (y*2^s.P) by
    have := C.scale (-(s.P:ℤ))
    rwa [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ p0.ne', mul_one] at this
  have low := near.lower at1
  have up := near.upper at1
  unfold Shape.piece at H
  simp only [forceNat_eq, forceInt_eq, cond_eq_ite, decide_eq_true_eq, modelAxpyF_eq] at H
  intro z j z0 z1 odd
  split at H
  · rename_i h1
    simp only [Bool.and_eq_true, Nat.blt_eq] at H
    have b1 : (2:ℝ)^h ≤ y*2^s.P := le_trans (by exact_mod_cast h1) low
    have b2 : y*2^s.P < 2^(h+1) := up.trans_lt (by exact_mod_cast H.1)
    rcases lt_trichotomy j ((h:ℤ)-24) with lt | rfl | gt
    · exact below_gap hε b1 z1 (by omega)
    · obtain ⟨h24, r⟩ := sweeps_sound hS H.2 hi hs at1 near (z := z) (by omega)
      rw [show (h:ℤ) - 24 = ((h-24 : ℕ) : ℤ) by omega, zpow_natCast]
      exact_mod_cast r
    · exact above_gap hε (lt_of_lt_of_le (by positivity) b1) b2 z0 (by omega)
  · simp only [Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at H
    obtain ⟨⟨h1, h0⟩, H⟩ := H
    have b1 : (2:ℝ)^(h-1) ≤ y*2^s.P := le_trans (by exact_mod_cast h1) low
    have near2 : Near s.P ((Model.mk [2^(h-1-24)] 0).axpy 2 a) (((i:ℤ) - 2^(s.l-1) : ℤ)/2^(s.l-1))
        (2^(h-1-24)/2^s.P + ((2:ℤ):ℝ)*y) := by
      refine Near.axpy (x := 2^(h-1-24)/2^s.P) ?_ 2 near
      unfold Near; simp [ev, div_mul_cancel₀ _ p0.ne']
    have val : (2^(h-1-24)/2^s.P + ((2:ℤ):ℝ)*y)*2^s.P = 2^(h-1-24) + 2*(y*2^s.P) := by field_simp; push_cast; ring
    rcases lt_or_ge j (((h-1 : ℕ) : ℤ)-24) with lt | ge
    · exact below_gap hε b1 z1 (by omega)
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (z:ℝ)*2^j = q*2^(h-1-24) := by
        refine ⟨z*2^(j - (((h-1 : ℕ) : ℤ)-24)).toNat, ?_⟩
        have h24 : 24 ≤ h-1 := (sweeps_sound hS H hi hs at1 near2 (z := 1) (by decide)).1
        push_cast
        rw [mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
        congr 2; omega
      obtain ⟨-, r⟩ := sweeps_sound hS H hi hs at1 near2 (z := 2*q+1) (by omega)
      rw [val] at r
      push_cast at r
      rw [hq, show (2:ℝ)^(h-1-24) + 2*(y*2^s.P) - (2*q+1)*2^(h-1-24) = 2*(y*2^s.P - q*2^(h-1-24)) by ring, abs_mul,
        abs_two] at *
      have : 0 ≤ (s.eps:ℝ)/2^60*2^(h-1-24) := by positivity
      linarith

end AsIfReal.Stirling
