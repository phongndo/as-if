import AsIfReal.Asinh
import AsIfReal.LogNormPdf
import AsIfReal.AtOver
import AsIf.MathCore.LogCauchyTail
import AsIf.MathCore.LogCauchyAll

/-!
`as_if_log_cauchy_pdff_cr` is correctly rounded. The result is `-(log π + log (1+x^2))`. Below 32 its size is swept over
the inputs. From 32 on `1+x^2` is `x^2`, and walks over the midpoints serve all exponents.
-/

namespace AsIfReal.LogCauchy
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Cross
open AsIfReal.Log Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-! ### Walks whose midpoints are shifted -/

/-- The walk `u` has the steps of `v`, and its positions stand for `exp (t*s - o)` in place of `exp (t*s)`. -/
structure Shifted (P : ℕ → Power) (h : ℕ) (u v : Walk) (s o : ℝ) : Prop where
  base : Fits P h v
  factors : u.factors = v.factors
  step : u.step = v.step
  low : u.low = v.low
  low2 : u.low ≤ u.c
  low3 : u.c < 2*u.low
  start : |log u.c + (u.e - 62)*log 2 - ((2^(h+24) + 2^h)*s - o)| ≤ 3*(1/2^60)

namespace Shifted
variable {P : ℕ → Power} {h : ℕ} {u v : Walk} {s o : ℝ} (ok : Shifted P h u v s o)
include ok
theorem size : u.factors.length = 15 := by rw [ok.factors]; exact ok.base.size
theorem facs : factorsOk P (h+1) u.factors = true := by rw [ok.factors]; exact ok.base.facs
theorem bot : 2^59 ≤ bottom u.factors := by rw [ok.factors]; exact ok.base.bot
theorem top1 : top u.factors ≤ 2^61 := by rw [ok.factors]; exact ok.base.top1
theorem low1 : 2^62 ≤ u.low := by rw [ok.low]; exact ok.base.low1
theorem range1 : 2^122 ≤ (u.low - u.low/2^36 - 2)*bottom u.factors := by
  rw [ok.factors, ok.low]; exact ok.base.range1
theorem range2 : 2*u.low*(top u.factors + top u.factors/2^36 + 65) ≤ 2^124 := by
  rw [ok.factors, ok.low]; exact ok.base.range2
theorem next (x : ℕ × ℤ) : u.next x = v.next x := by unfold Walk.next; rw [ok.step, ok.low]
end Shifted

/-- The position at the start of every block. -/
theorem shifted_state {P : ℕ → Power} {h : ℕ} {u v : Walk} {s o : ℝ} (ok : Shifted P h u v s o)
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (b : ℕ) :
    u.low ≤ (u.state b).1 ∧ (u.state b).1 < 2*u.low ∧
      |log (u.state b).1 + ((u.state b).2 - 62)*log 2 - ((2^(h+24) + 2^h + b*2^(h+16))*s - o)| ≤ (b+3)*(1/2^60) := by
  induction b with
  | zero =>
    refine ⟨ok.low2, ok.low3, ?_⟩
    have := ok.start
    rw [Nat.cast_zero, zero_mul, add_zero, zero_add]
    exact this
  | succ b ih =>
    obtain ⟨c1, c2, ih⟩ := ih
    have n := next_near ok.base (hP (h+16) (by omega)) (e := (u.state b).2) (ok.low ▸ c1) (ok.low ▸ c2)
    change _ ≤ (u.next (u.state b)).1 ∧ (u.next (u.state b)).1 < _ ∧
      |log (u.next (u.state b)).1 + ((u.next (u.state b)).2 - 62)*log 2 - _| ≤ _
    rw [ok.next, ok.low]
    refine ⟨n.1, n.2.1, ?_⟩
    have n := n.2.2
    change |log (v.next (u.state b)).1 + ((v.next (u.state b)).2)*log 2 - _| ≤ _ at n
    generalize v.next (u.state b) = y at *
    generalize u.state b = x at *
    rw [Nat.cast_add, Nat.cast_one]
    generalize (2:ℝ)^(h+24) = p at *
    generalize (2:ℝ)^(h+16) = q at *
    generalize (2:ℝ)^h = r at *
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    constructor <;> linarith [n.1, n.2, ih.1, ih.2]

/-- An input close to a midpoint lies between the lane and the raised lane of that midpoint, as in `Log.between`. -/
theorem shifted_between {P : ℕ → Power} {h : ℕ} {u v : Walk} {s o : ℝ} (ok : Shifted P h u v s o)
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) {b i : ℕ} (hb : b < 256) (hi : i < 2^15) {X δ : ℝ}
    (X0 : 0 < X) (hX : |log X + ((u.state b).2 - 23)*log 2 - ((2^24 + 2*(b*2^15+i) + 1)*2^h*s - o)| ≤ δ)
    {g : ℕ} (hg : g ≤ 2^23) (room : δ + 400/2^60 ≤ g/2^60) :
    (shrink g (u.state b).1 : ℝ)*lane u.factors i < X*2^99 ∧
      X*2^99 ≤ shrink g (u.state b).1*(lane u.factors i + gain g (top u.factors)) := by
  obtain ⟨c1, c2, st⟩ := shifted_state ok hP b
  have ln := lane_near (s := 2^(h+1)*s) ok.facs (fun j hj => by
    have := hP (h+1+j) (by rw [ok.size] at hj; omega)
    rwa [pow_add _ (h+1) j, mul_comm ((2:ℝ)^(h+1)), mul_assoc] at this) ok.bot (i := i) (by rw [ok.size]; exact hi)
  rw [ok.size] at ln
  have c62 := ok.low1.trans c1
  have v1 := cast_pow_le (ok.bot.trans (bottom_le u.factors i))
  have v2 : (lane u.factors i : ℝ) ≤ top u.factors := Nat.cast_le.mpr (lane_le _ _)
  have v3 : (top u.factors : ℝ) ≤ 2^61 := by
    have := (Nat.cast_le (α := ℝ)).mpr ok.top1; rwa [cast_two] at this
  obtain ⟨s1, s2, s3⟩ := shrink_near hg c62
  have gn := gain_near g (top u.factors)
  have c0 := cast_pow_le c62
  generalize shrink g (u.state b).1 = S at *
  generalize gain g (top u.factors) = G at *
  generalize lane u.factors i = v at *
  generalize top u.factors = T at *
  generalize u.state b = x at *
  obtain ⟨c, e⟩ := x
  dsimp only at *
  clear ok hP c1 c2 c62
  have γ1 : (g:ℝ)/2^60 ≤ 1/2^37 := by
    have := (Nat.cast_le (α := ℝ)).mpr hg
    rw [cast_two] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (g:ℝ)*2^37 ≤ 2^23*2^37 := by gcongr
      _ = 1*2^60 := by norm_num
  have γ0 : (0:ℝ) ≤ g/2^60 := by positivity
  generalize (g:ℝ)/2^60 = γ at *
  have C0 : (0:ℝ) < c := lt_of_lt_of_le (by positivity) c0
  have V0 : (0:ℝ) < v := lt_of_lt_of_le (by positivity) v1
  have S0 : (0:ℝ) < S := by exact_mod_cast s3
  have n1 : (1:ℝ)/2^37 ≤ 1/2 := by norm_num
  have mid : (2^(h+24) + 2^h + (b:ℝ)*2^(h+16))*s + (i:ℝ)*(2^(h+1)*s) = (2^24 + 2*(b*2^15+i) + 1)*2^h*s := by
    rw [pow_add, pow_add, pow_add]; ring
  rw [← mid] at hX
  have b2 : ((b:ℝ)+3)*(1/2^60) ≤ 258*(1/2^60) := by
    have : (b:ℝ) ≤ 255 := by exact_mod_cast (by omega : b ≤ 255)
    gcongr; linarith
  have st := st.trans b2
  generalize (2^(h+24) + 2^h + (b:ℝ)*2^(h+16))*s = m1 at *
  generalize (i:ℝ)*(2^(h+1)*s) = m2 at *
  have n2 : ((15:ℕ):ℝ)*(1/2^57) = 120*(1/2^60) := by norm_num
  rw [n2] at ln
  have n3 : (400:ℝ)/2^60 = 400*(1/2^60) := by norm_num
  rw [n3] at room
  have lx : log (X*2^99) = log X + 99*log 2 := by
    rw [log_mul X0.ne' (by positivity), log_two_pow, Nat.cast_ofNat]
  clear mid b2 n2 n3 hb hi hg
  constructor
  · -- The lower number.
    rw [← log_lt_log_iff (mul_pos S0 V0) (mul_pos X0 (by positivity)), lx, log_mul S0.ne' V0.ne']
    have a : log S ≤ log c - γ := by
      calc log S ≤ log (c*(1-γ)) := log_le_log S0 s2
        _ = log c + log (1-γ) := log_mul C0.ne' (by linarith)
        _ ≤ log c - γ := by have := log_le_sub_one_of_pos (show 0 < 1-γ by linarith); linarith
    have ε0 : (0:ℝ) < 1/2^60 := by positivity
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    linarith [st.1, st.2, ln.1, ln.2, hX.1, hX.2]
  · -- The upper number.
    have w0 : 0 < v + (G:ℝ) := by positivity
    rw [← log_le_log_iff (mul_pos X0 (by positivity)) (mul_pos S0 w0), lx]
    set w := γ - 1/2^60 with hw
    have n4 : (1:ℝ)/2^60 ≤ 1/2^37 := by norm_num
    have big : c*v*(1+w) ≤ S*(v+G) := by
      have g1 : v*(1+2*γ) + 63 ≤ v + G := by
        have : γ*v ≤ γ*T := by gcongr
        linarith
      have f1 : 0 ≤ c*(1-γ) - 1 := by nlinarith
      calc c*v*(1+w) ≤ (c*(1-γ) - 1)*(v*(1+2*γ) + 63) := by
            have q1 : γ*γ ≤ 1/2^37*(1/2^37) := by gcongr
            have q2 : (1:ℝ)/2^37*(1/2^37)*2 ≤ 1/2^60 := by norm_num
            have q3 : 0 ≤ c*v*(1/2^60 - 2*(γ*γ)) := by
              have : 0 ≤ 1/2^60 - 2*(γ*γ) := by linarith
              positivity
            have q4 : v*(1+2*γ) + 63 ≤ 63*(c*(1-γ)) := by
              have h1 : v*(1+2*γ) ≤ 2^61*2 := by gcongr <;> linarith
              have h2 : (2:ℝ)^62*(1/2) ≤ c*(1-γ) := by gcongr; linarith
              have h3 : (2:ℝ)^61*2 + 63 ≤ 63*(2^62*(1/2)) := by norm_num
              linarith
            have : (c*(1-γ) - 1)*(v*(1+2*γ) + 63) - c*v*(1+w) =
                c*v*(1/2^60 - 2*(γ*γ)) + (63*(c*(1-γ)) - (v*(1+2*γ) + 63)) := by rw [hw]; ring
            linarith
        _ ≤ S*(v+G) := by gcongr
    have w1 : 0 < 1 + w := by linarith
    have a : w - 1/2^60 ≤ log (1+w) := by
      have := one_sub_inv_le_log_of_pos w1
      have e : 1 - (1+w)⁻¹ = w - w*w/(1+w) := by field_simp; ring
      have q : w*w/(1+w) ≤ 1/2^60 := by
        rw [div_le_iff₀ w1]
        have l1 : w ≤ 1/2^37 := by linarith
        have l2 : -(1/2^37) ≤ w := by linarith
        have : w*w ≤ 1/2^37*(1/2^37) := by nlinarith
        have : (1:ℝ)/2^37*(1/2^37) ≤ 1/2^60*(1/2) := by norm_num
        have : (1:ℝ)/2^60*(1/2) ≤ 1/2^60*(1+w) := by gcongr; linarith
        linarith
      linarith
    have l := log_le_log (by positivity) big
    rw [log_mul (by positivity) w1.ne', log_mul C0.ne' V0.ne'] at l
    refine le_trans ?_ l
    clear big l
    have ε0 : (0:ℝ) < 1/2^60 := by positivity
    generalize (1:ℝ)/2^60 = ε at *
    rw [abs_le] at *
    linarith [st.1, st.2, ln.1, ln.2, hX.1, hX.2]

/-- **An input close to a midpoint is in the list of a shifted walk**, as in `Log.walk_lists`. -/
theorem shifted_lists {P : ℕ → Power} {h : ℕ} {u v : Walk} {s o : ℝ} (ok : Shifted P h u v s o) {G : ℤ → ℕ}
    (cl : u.clear G = true)
    (hP : ∀ n < h+25, |plog (P n) - 2^n*s| ≤ 1/2^80) (few : u.blocks ≤ 256) {t : ℕ} (ht : t < u.blocks*2^15)
    {n : ℕ} {e : ℤ} (n1 : 2^23 ≤ n) (n2 : n < 2^24) {δ : ℝ}
    (near : |log (n*2^(e-23)) - ((2^24 + 2*t + 1)*2^h*s - o)| ≤ δ) (big : δ + 400/2^60 ≤ 1/2^37)
    (hG : ∀ d : ℕ, d ≤ 1 → G (e-d) ≤ 2^23 ∧ δ + 400/2^60 ≤ G (e-d)/2^60) :
    ∃ d : ℕ, d ≤ 1 ∧ (t, n*2^d, e-d) ∈ u.hits := by
  have hb : t/2^15 < 256 := by omega
  have hb' : t/2^15 < u.blocks := by omega
  have hi : t%2^15 < 2^15 := Nat.mod_lt _ (by positivity)
  have tt : t/2^15*2^15 + t%2^15 = t := by omega
  have snd := fun {N : ℕ} => u.clear_sound (N := N) cl hb' (i := t%2^15) (by rw [ok.size]; exact hi)
  have btw := fun {X δ : ℝ} (X0 : 0 < X) => shifted_between ok hP hb hi (δ := δ) X0
  obtain ⟨c1, c2, -⟩ := shifted_state ok hP (t/2^15)
  rw [ok.size, tt] at snd
  have ct : ((t/2^15 : ℕ) : ℝ)*2^15 + ((t%2^15 : ℕ) : ℝ) = t := by
    have := congrArg (Nat.cast (R := ℝ)) tt
    rwa [Nat.cast_add, Nat.cast_mul, cast_two] at this
  rw [ct] at btw
  clear hb hb' hi tt ct ht few
  generalize u.state (t/2^15) = x at *
  obtain ⟨c, e'⟩ := x
  dsimp only at *
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have X0 : (0:ℝ) < n*2^(e-e') := by positivity
  have hX : |log ((n:ℝ)*2^(e-e')) + ((e':ℝ) - 23)*log 2 - ((2^24 + 2*t + 1)*2^h*s - o)| ≤ δ := by
    rw [log_mul n0.ne' (by positivity), log_zpow] at near ⊢
    push_cast at near ⊢
    rwa [show log n + ((e:ℝ)-e')*log 2 + ((e':ℝ)-23)*log 2 = log n + ((e:ℝ)-23)*log 2 by ring]
  -- The exponent.
  have r := btw X0 hX (g := 2^23) (le_refl _) (big.trans (by rw [cast_two]; norm_num))
  have e1 : (2:ℝ)^122 < n*2^(e-e')*2^99 := by
    refine lt_of_le_of_lt ?_ r.1
    rw [← Nat.cast_mul]
    refine cast_pow_le (ok.range1.trans (Nat.mul_le_mul ?_ (bottom_le _ _)))
    have := ok.low1
    unfold shrink
    omega
  have e2 : (n:ℝ)*2^(e-e')*2^99 < 2^124 := by
    refine lt_of_le_of_lt r.2 ?_
    rw [← Nat.cast_add, ← Nat.cast_mul, ← cast_two]
    refine Nat.cast_lt.mpr (lt_of_lt_of_le ?_ ok.range2)
    refine Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt ?_ c2) ?_ (by omega)
    · unfold shrink; omega
    · have := lane_le u.factors (t%2^15)
      unfold gain
      rw [show 2*2^23*top u.factors/2^60 = top u.factors/2^36 by omega]
      omega
  clear r
  have n1' := cast_pow_le n1
  have n2' : (n:ℝ) < 2^24 := by
    have := (Nat.cast_lt (α := ℝ)).mpr n2; rwa [cast_two] at this
  have d0 : 0 ≤ e - e' := by
    by_contra c
    have : (2:ℝ)^(e-e') ≤ 2^(-1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (n:ℝ)*2^(e-e')*2^99 ≤ 2^24*2^(-1:ℤ)*2^99 := by gcongr
    have : (2:ℝ)^24*2^(-1:ℤ)*2^99 = 2^122 := by norm_num
    linarith
  have d1 : e - e' ≤ 1 := by
    by_contra c
    have : (2:ℝ)^(2:ℤ) ≤ 2^(e-e') := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2:ℝ)^23*2^(2:ℤ)*2^99 ≤ n*2^(e-e')*2^99 := by gcongr
    have : (2:ℝ)^23*2^(2:ℤ)*2^99 = 2^124 := by norm_num
    linarith
  obtain ⟨d, hd⟩ : ∃ d : ℕ, e - e' = d := ⟨_, (Int.toNat_of_nonneg d0).symm⟩
  obtain rfl : e' = e - d := by omega
  refine ⟨d, by omega, ?_⟩
  obtain ⟨g1, g2⟩ := hG d (by omega)
  have r := btw X0 hX g1 g2
  have cast : (n:ℝ)*2^(e-(e-d))*2^99 = ((n*2^d*2^99 : ℕ) : ℝ) := by
    rw [hd, zpow_natCast, Nat.cast_mul, Nat.cast_mul, cast_two, cast_two]
  rw [cast, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_lt, Nat.cast_le] at r
  exact snd r.1 r.2

/-! ### The number of the kernel -/

open AsIf.LogCauchy

/-- `-log` of the density. -/
noncomputable def T (x : ℝ) : ℝ := log π + log (1+x^2)

theorem div_unit (a b : ℕ) : |((a*b/U : ℕ) : ℝ)/2^100 - a/2^100*(b/2^100)| ≤ 1/2^100 := by
  rw [tables_ok.1]
  have l : (((a*b/2^100 : ℕ)) : ℝ)*2^100 ≤ a*b := by exact_mod_cast Nat.div_mul_le_self (a*b) (2^100)
  have h : (a*b : ℝ) < ((a*b/2^100 : ℕ) : ℝ)*2^100 + 2^100 := by
    exact_mod_cast Nat.lt_div_mul_add (a := a*b) (b := 2^100) (Nat.two_pow_pos _)
  generalize ((a*b/2^100 : ℕ) : ℝ) = q at *
  have p : (0:ℝ) < 2^100 := by positivity
  have e : (a:ℝ)/2^100*(b/2^100) = a*b/2^100/2^100 := by ring
  have l := (le_div_iff₀ p).mpr l
  have h : (a*b : ℝ)/2^100 < q+1 := by rw [div_lt_iff₀ p]; linarith
  rw [e, ← sub_div, abs_div, abs_of_pos p, div_le_div_iff_of_pos_right p, abs_le]
  constructor <;> linarith

/-- One step of the series: `y` and `r` are close to `w` and `ρ`. -/
theorem rise_step {c V : ℕ} {l : List ℕ} {a w ρ : ℝ} (hc : |(c:ℝ)/2^100 - a| ≤ 1/2^100)
    (hr : |((rise l V : ℕ) : ℝ)/2^100 - ρ| ≤ 6/2^100) (hV : |(V:ℝ)/2^100 - w| ≤ 3/2^100) (w0 : 0 ≤ w) (w1 : w ≤ 1/2^13)
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) : |((rise (c::l) V : ℕ) : ℝ)/2^100 - (a + w*ρ)| ≤ 6/2^100 := by
  have d := div_unit V (rise l V)
  rw [rise, Nat.cast_add, add_div]
  generalize ((V*rise l V/U : ℕ) : ℝ)/2^100 = q at *
  generalize ((rise l V : ℕ) : ℝ)/2^100 = r at *
  generalize (V:ℝ)/2^100 = y at *
  generalize (c:ℝ)/2^100 = c at *
  have m : |y*r - w*ρ| ≤ 4/2^100 := by
    rw [show y*r - w*ρ = (y-w)*ρ + w*(r-ρ) + (y-w)*(r-ρ) by ring]
    have t1 : |(y-w)*ρ| ≤ 3/2^100*1 := by rw [abs_mul, abs_of_nonneg ρ0]; gcongr
    have t2 : |w*(r-ρ)| ≤ 1/2^13*(6/2^100) := by rw [abs_mul, abs_of_nonneg w0]; gcongr
    have t3 : |(y-w)*(r-ρ)| ≤ 3/2^100*(6/2^100) := by rw [abs_mul]; gcongr
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    norm_num
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [hc.1, hc.2, d.1, d.2, m.1, m.2]

/-- The series of `artanh v / v`. -/
noncomputable def tanSeries (w : ℝ) : ℝ := 1 + w*(1/3 + w*(1/5 + w*(1/7 + w*(1/9 + w*(1/11 + w*0)))))

theorem rise_near {V : ℕ} {w : ℝ} (hV : |(V:ℝ)/2^100 - w| ≤ 3/2^100) (w0 : 0 ≤ w) (w1 : w ≤ 1/2^13) :
    |((rise terms V : ℕ) : ℝ)/2^100 - tanSeries w| ≤ 6/2^100 ∧ 0 ≤ tanSeries w ∧ tanSeries w ≤ 2 := by
  have up {a ρ : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ a + w*ρ ∧ a + w*ρ ≤ 1 := by
    have := mul_le_mul w1 h1 h0 (by norm_num)
    exact ⟨by positivity, by linarith⟩
  have r6 : |((rise [] V : ℕ) : ℝ)/2^100 - 0| ≤ 6/2^100 := by rw [rise]; norm_num
  have r5 := rise_step (c := 115240963657111763772427564125) (a := 1/11) (by rw [abs_le]; norm_num) r6 hV w0 w1 le_rfl
    zero_le_one
  have b5 := up (a := 1/11) (ρ := 0) (by norm_num) (by norm_num) le_rfl zero_le_one
  have r4 := rise_step (c := 140850066692025489055189245041) (a := 1/9) (by rw [abs_le]; norm_num) r5 hV w0 w1 b5.1 b5.2
  have b4 := up (a := 1/9) (by norm_num) (by norm_num) b5.1 b5.2
  have r3 := rise_step (c := 181092942889747057356671886482) (a := 1/7) (by rw [abs_le]; norm_num) r4 hV w0 w1 b4.1 b4.2
  have b3 := up (a := 1/7) (by norm_num) (by norm_num) b4.1 b4.2
  have r2 := rise_step (c := 253530120045645880299340641075) (a := 1/5) (by rw [abs_le]; norm_num) r3 hV w0 w1 b3.1 b3.2
  have b2 := up (a := 1/5) (by norm_num) (by norm_num) b3.1 b3.2
  have r1 := rise_step (c := 422550200076076467165567735125) (a := 1/3) (by rw [abs_le]; norm_num) r2 hV w0 w1 b2.1 b2.2
  have b1 := up (a := 1/3) (by norm_num) (by norm_num) b2.1 b2.2
  have r0 := rise_step (c := 1267650600228229401496703205376) (a := 1) (by rw [abs_le]; norm_num) r1 hV w0 w1 b1.1 b1.2
  refine ⟨r0, ?_, ?_⟩
  · unfold tanSeries; have := mul_nonneg w0 b1.1; linarith
  · unfold tanSeries; have := mul_le_mul w1 b1.2 b1.1 (by norm_num); linarith

theorem log_ratio {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1/128) : |log ((1+v)/(1-v)) - 2*(v*tanSeries (v^2))| ≤ 1/2^89 := by
  have a := Real.abs_log_sub_add_sum_range_le (show |v| < 1 by rw [abs_of_nonneg v0]; linarith) 12
  have b := Real.abs_log_sub_add_sum_range_le (show |-v| < 1 by rw [abs_neg, abs_of_nonneg v0]; linarith) 12
  rw [abs_neg, sub_neg_eq_add] at b
  rw [abs_of_nonneg v0] at a b
  have t : v^(12+1)/(1-v) ≤ 1/2^90 := by
    calc v^(12+1)/(1-v) ≤ (1/128)^(12+1)/(1-1/128) := by gcongr
      _ ≤ _ := by norm_num
  have a := abs_le.mp (a.trans t)
  have b := abs_le.mp (b.trans t)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  rw [log_div (by linarith) (by linarith), abs_le]
  unfold tanSeries
  push_cast at a b
  generalize log (1+v) = p at *
  generalize log (1-v) = q at *
  ring_nf at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The logarithm of a ratio close to 1.** -/
theorem ratio_near {A B : ℕ} (B0 : 0 < B) (h : B ≤ A) (sm : 128*(A-B) ≤ A+B) :
    |((2*part ((A-B)*U/(A+B)) : ℕ) : ℝ)/2^100 - log ((A:ℝ)/B)| ≤ 1/2^88 := by
  have R0 : (0:ℝ) < (A:ℝ)+B := by positivity
  obtain ⟨v, hv⟩ : ∃ v, v = ((A:ℝ)-B)/(A+B) := ⟨_, rfl⟩
  have B0' : (0:ℝ) < B := by exact_mod_cast B0
  have h' : (B:ℝ) ≤ A := by exact_mod_cast h
  have sm : 128*((A:ℝ)-B) ≤ A+B := by
    have : ((128*(A-B) : ℕ) : ℝ) ≤ ((A+B : ℕ) : ℝ) := by exact_mod_cast sm
    rwa [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_ofNat] at this
  have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith) R0.le
  have v1 : v ≤ 1/128 := by rw [hv, div_le_iff₀ R0]; linarith
  have ratio : (A:ℝ)/B = (1+v)/(1-v) := by
    have n : (1-v)*(A+B) = 2*B := by rw [hv]; field_simp; ring
    have n' : (1+v)*(A+B) = 2*A := by rw [hv]; field_simp; ring
    rw [← mul_div_mul_right (1+v) (1-v) R0.ne', n, n', mul_div_mul_left _ _ two_ne_zero]
  have hu : |(((A-B)*U/(A+B) : ℕ) : ℝ)/2^100 - v| ≤ 1/2^100 := by
    have l : ((((A-B)*U/(A+B) : ℕ)) : ℝ)*(A+B) ≤ (A-B)*2^100 := by
      have := Nat.div_mul_le_self ((A-B)*U) (A+B)
      have : ((((A-B)*U/(A+B))*(A+B) : ℕ) : ℝ) ≤ (((A-B)*U : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul (A-B), Nat.cast_sub h, tables_ok.1, Nat.cast_pow, Nat.cast_ofNat] at this
    have g : ((A:ℝ)-B)*2^100 < (((A-B)*U/(A+B) : ℕ) : ℝ)*(A+B) + (A+B) := by
      have := Nat.lt_div_mul_add (a := (A-B)*U) (b := A+B) (by omega)
      have : (((A-B)*U : ℕ) : ℝ) < ((((A-B)*U/(A+B))*(A+B) + (A+B) : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_add, Nat.cast_mul ((A-B)*U/(A+B)), Nat.cast_add, Nat.cast_mul (A-B), Nat.cast_sub h, tables_ok.1,
        Nat.cast_pow, Nat.cast_ofNat] at this
    rw [tables_ok.1] at *
    generalize (((A-B)*2^100/(A+B) : ℕ) : ℝ) = u at *
    have p : (0:ℝ) < 2^100 := by positivity
    have e : v = ((A:ℝ)-B)*2^100/(A+B)/2^100 := by rw [hv]; field_simp
    have l := (le_div_iff₀ R0).mpr l
    have g : ((A:ℝ)-B)*2^100/(A+B) < u+1 := by rw [div_lt_iff₀ R0]; linarith
    rw [e, ← sub_div, abs_div, abs_of_pos p, div_le_div_iff_of_pos_right p, abs_le]
    constructor <;> linarith
  rw [ratio]
  have lr := log_ratio v0 v1
  generalize (A-B)*U/(A+B) = u at *
  have dV := div_unit u u
  have dP := div_unit u (rise terms (u*u/U))
  have hV : |((u*u/U : ℕ) : ℝ)/2^100 - v^2| ≤ 3/2^100 := by
    generalize ((u*u/U : ℕ) : ℝ)/2^100 = y at *
    generalize (u:ℝ)/2^100 = z at *
    have t : |z*z - v^2| ≤ 1/2^100 := by
      rw [show z*z - v^2 = (z-v)*(z-v) + 2*v*(z-v) by ring]
      have t1 : |(z-v)*(z-v)| ≤ 1/2^100*(1/2^100) := by rw [abs_mul]; gcongr
      have t2 : |2*v*(z-v)| ≤ 2*(1/128)*(1/2^100) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; gcongr
      refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans ?_)
      norm_num
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [t.1, t.2, dV.1, dV.2]
  obtain ⟨r1, s0, s2⟩ := rise_near hV (sq_nonneg v) (by
    have := mul_le_mul v1 v1 v0 (by norm_num); rw [← sq] at this; linarith)
  unfold part
  generalize rise terms (u*u/U) = r at *
  generalize tanSeries (v^2) = s at *
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
  generalize ((u*r/U : ℕ) : ℝ)/2^100 = q at *
  generalize (r:ℝ)/2^100 = ρ at *
  generalize (u:ℝ)/2^100 = z at *
  have m : |z*ρ - v*s| ≤ 4/2^100 := by
    rw [show z*ρ - v*s = (z-v)*s + v*(ρ-s) + (z-v)*(ρ-s) by ring]
    have t1 : |(z-v)*s| ≤ 1/2^100*2 := by rw [abs_mul, abs_of_nonneg s0]; gcongr
    have t2 : |v*(ρ-s)| ≤ 1/128*(6/2^100) := by rw [abs_mul, abs_of_nonneg v0]; gcongr
    have t3 : |(z-v)*(ρ-s)| ≤ 1/2^100*(6/2^100) := by rw [abs_mul]; gcongr
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    norm_num
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [m.1, m.2, dP.1, dP.2, lr.1, lr.2]

theorem logs_eq : ∀ j < 65, ((logs.getD j 0 : ℕ) : ℤ) = Log.lnTable.getD j 0 := by decide +kernel
theorem ln2_eq : ((AsIf.LogCauchy.ln2 : ℕ) : ℤ) = Log.ln2 := by decide +kernel

theorem value_near {S N e : ℕ} (ok : good S N e = true) (S0 : 0 < S) (e1 : e ≤ 256) :
    |((value S N e : ℕ) : ℝ)/2^100 - (log (S/2^N) + e*log 2)| ≤ 1/2^87 := by
  unfold good at ok
  rw [Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨j65, ok⟩ := ok
  have tab := Log.table_near j65
  have two := Log.ln2_near
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  rw [← logs_eq _ j65] at tab
  rw [← ln2_eq] at two
  have cen : |((center S N e : ℕ) : ℝ)/2^100 - (e*log 2 + -log ((AsIf.Log2.reciprocals.getD (cell S N) 0 : ℕ)/256))| ≤ 1/2^90 := by
    unfold center
    have e1 : (e:ℝ) ≤ 256 := by exact_mod_cast e1
    have t : |(e:ℝ)*(log 2 - ((AsIf.LogCauchy.ln2 : ℕ) : ℤ)/2^100)| ≤ 256*(1/2^99) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg e)]; gcongr
    rw [Nat.cast_add, Nat.cast_mul]
    rw [Int.cast_natCast] at t tab
    generalize ((AsIf.LogCauchy.ln2 : ℕ) : ℝ) = L at *
    generalize ((logs.getD (cell S N) 0 : ℕ) : ℝ) = l at *
    generalize -log (((AsIf.Log2.reciprocals.getD (cell S N) 0 : ℕ) : ℝ)/256) = k at *
    rw [show ((e:ℝ)*L + l)/2^100 - (e*log 2 + k) = -(e*(log 2 - L/2^100)) + -(k - l/2^100) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg]
    refine (add_le_add t tab).trans (by norm_num)
  obtain ⟨P, hP⟩ : ∃ P, P = scaled S N := ⟨_, rfl⟩
  have eP : (P:ℝ) = S*(AsIf.Log2.reciprocals.getD (cell S N) 0 : ℕ) := by
    rw [hP]; unfold scaled; rw [tables_ok.2.2.1]; push_cast; rfl
  have q : (0:ℝ) < 2^(N+8) := by positivity
  have S0' : (0:ℝ) < S := by exact_mod_cast S0
  generalize AsIf.Log2.reciprocals.getD (cell S N) 0 = I at *
  have I0 : (0:ℝ) < I := by exact_mod_cast (show 0 < I by omega)
  have P0 : 0 < P := by
    have : (0:ℝ) < P := by rw [eP]; positivity
    exact_mod_cast this
  have split : log ((S:ℝ)/2^N) = log ((P:ℝ)/2^(N+8)) + -log ((I:ℝ)/256) := by
    rw [show (S:ℝ)/2^N = (P:ℝ)/2^(N+8)/(I/256) by
      rw [eP, pow_add, show (2:ℝ)^8 = 256 by norm_num]; field_simp, log_div (by positivity) (by positivity)]
    ring
  rw [split]
  unfold AsIf.LogCauchy.value
  cases c : Nat.ble (2^(N+8)) (scaled S N) with
  | true =>
    rw [c, cond_t, Nat.ble_eq] at ok
    have r := ratio_near (Nat.two_pow_pos (N+8)) (Nat.ble_eq.mp c) ok
    rw [cond_t, Nat.cast_add, add_div]
    unfold AsIf.LogCauchy.above
    rw [← hP, Nat.cast_pow, Nat.cast_ofNat] at r
    rw [← hP]
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [cen.1, cen.2, r.1, r.2]
  | false =>
    rw [c, cond_f, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at ok
    have l : scaled S N ≤ 2^(N+8) := by
      by_contra n
      rw [Nat.ble_eq.mpr (by omega)] at c; exact Bool.noConfusion c
    have r := ratio_near (A := 2^(N+8)) (B := P) P0 (hP ▸ l) (by rw [hP, Nat.add_comm (2^(N+8))]; exact ok.1)
    rw [cond_f, Nat.cast_sub ok.2, sub_div]
    unfold AsIf.LogCauchy.below
    rw [← hP]
    rw [Nat.add_comm (2^(N+8)) P, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^(N+8)/(P:ℝ) = ((P:ℝ)/2^(N+8))⁻¹ from (inv_div _ _).symm, log_inv] at r
    rw [abs_le] at *
    norm_num at *
    constructor <;> linarith [cen.1, cen.2, r.1, r.2]

/-- `x = m*2^(b-150)`. -/
noncomputable def place (b : ℕ) (m : ℝ) : ℝ := m*2^b/2^150

theorem square_real {b m : ℕ} (hb : 127 ≤ b) : (square b m : ℝ)/2^scale b*2^double b = 1 + place b m^2 := by
  unfold square scale double place AsIf.LogCauchy.top bot
  have p : (2:ℝ)^(2*(150-b) + 2*(b-127)) = 2^(2*(150-b))*2^(2*(b-127)) := pow_add _ _ _
  rw [p, ← div_div, div_mul_cancel₀ _ (by positivity)]
  rw [pow_mul' (2:ℝ) 2 (150-b)]
  push_cast
  have e : (m:ℝ)*2^b/2^150 = m*2^(b-150)/2^(150-b) := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, mul_assoc, ← pow_add, ← pow_add]
    congr 2; omega
  rw [e]
  have q : (2:ℝ)^(150-b) ≠ 0 := by positivity
  field_simp
  ring

theorem square_low {b m : ℕ} (hb : b ≤ 127) : (square b m : ℝ)/2^scale b*2^double b = 1 + place b m^2 := by
  unfold square scale double place AsIf.LogCauchy.top bot
  rw [show 2*(b-127) = 0 by omega, pow_zero, Nat.add_zero, mul_one, Nat.sub_eq_zero_of_le (show b ≤ 150 by omega),
    pow_mul' (2:ℝ) 2 (150-b)]
  push_cast
  have e : (m:ℝ)*2^b/2^150 = m/2^(150-b) := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
    congr 2; omega
  rw [e]
  have q : (2:ℝ)^(150-b) ≠ 0 := by positivity
  field_simp
  ring

/-- **The exact result in the kernel.** -/
theorem exact_near {b m : ℕ} (ok : exactOk b m = true) (hb : b ≤ 254) :
    |((exact b m : ℕ) : ℝ)/2^100 - T (place b m)| ≤ 1/2^80*(2/3) := by
  have sq : (square b m : ℝ)/2^scale b*2^double b = 1 + place b m^2 := by
    rcases Nat.le_total b 127 with h | h
    exacts [square_low h, square_real h]
  have S0 : 0 < square b m := by unfold square bot; positivity
  have x2 : excess (square b m) (scale b) ≤ 2 := by
    unfold excess
    cases Nat.blt (square b m) (2^(scale b+1)) <;> cases Nat.blt (square b m) (2^(scale b+2)) <;> decide
  unfold exactOk at ok
  unfold exact T
  generalize excess (square b m) (scale b) = i at *
  have v := value_near ok S0 (by unfold double; omega)
  rw [← sq]
  have S0' : (0:ℝ) < square b m := by exact_mod_cast S0
  have e : log ((square b m : ℝ)/2^(scale b+i)) + ((double b+i : ℕ) : ℝ)*log 2 =
      log ((square b m : ℝ)/2^scale b*2^double b) := by
    rw [← log_pow, ← log_mul (by positivity) (by positivity), pow_add, pow_add]
    congr 1; field_simp
  rw [e] at v
  have p := LogNormPdf.log_pi_near
  have lp : ((logPi : ℕ) : ℝ) = ((LogNormPdf.logPi : ℤ) : ℝ) := by
    exact_mod_cast (show ((logPi : ℕ) : ℤ) = LogNormPdf.logPi by decide +kernel)
  rw [Nat.cast_add, add_div, lp]
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [v.1, v.2, p.1, p.2]

/-! ### The Taylor cubic -/

/-- The logarithm up to the fourth order, for `A = 2*X*i/S` and `B = i^2/S`. -/
theorem log_quartic {A B : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (h : A^2 ≤ 4*B) (A1 : A ≤ 1/2^9) (B1 : B ≤ 1/2^20) :
    |log (1+(A+B)) - (A + (B-A^2/2) + (A^3/3 - A*B))| ≤ 11/20*B^2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = A+B := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  have w1 : w ≤ 1/2^9+1/2^20 := by rw [hw]; linarith
  have s := Real.abs_log_sub_add_sum_range_le (show |-w| < 1 by rw [abs_neg, abs_of_nonneg w0]; linarith) 4
  rw [abs_neg, sub_neg_eq_add, abs_of_nonneg w0] at s
  have B2 : B^2 ≤ 1/2^20*B := by rw [sq]; gcongr
  have w2 : w^2 ≤ (4+1/2^7)*B := by
    have : A*B ≤ 1/2^9*B := by gcongr
    rw [hw]; norm_num at *; nlinarith
  have w4 : w^4 ≤ (4+1/2^7)^2*B^2 := by
    have := mul_le_mul w2 w2 (by positivity) (by positivity)
    calc w^4 = w^2*w^2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have r : w^(4+1)/(1-w) ≤ 1/25*B^2 := by
    rw [div_le_iff₀ (by linarith)]
    have a : w^(4+1) ≤ (1/2^9+1/2^20)*((4+1/2^7)^2*B^2) := by
      calc w^(4+1) = w*w^4 := by ring
        _ ≤ _ := mul_le_mul w1 w4 (by positivity) (by norm_num)
    have c : 1/25*B^2*(1-(1/2^9+1/2^20)) ≤ 1/25*B^2*(1-w) := by gcongr
    refine a.trans (le_trans ?_ c)
    have := sq_nonneg B
    linarith
  have s := abs_le.mp (s.trans r)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at s
  -- The terms of the fourth order and what is left.
  have q1 : 0 ≤ (A^2/2 - B)^2 := sq_nonneg _
  have q2 : (A^2/2 - B)^2 ≤ B^2 := by
    apply sq_le_sq'
    · have := sq_nonneg A; linarith
    · linarith
  have BB := sq_nonneg B
  have t1 : A*B^2 ≤ 1/2^9*B^2 := by gcongr
  have t2 : A^3*B ≤ 4/2^9*B^2 := by
    calc A^3*B = A*A^2*B := by ring
      _ ≤ 1/2^9*(4*B)*B := by gcongr
      _ = _ := by ring
  have t3 : B^3 ≤ 1/2^20*B^2 := by
    calc B^3 = B*B^2 := by ring
      _ ≤ _ := by gcongr
  have t4 : A^2*B^2 ≤ 1/2^18*B^2 := by
    have : A^2 ≤ 1/2^18 := by calc A^2 ≤ (1/2^9)^2 := by gcongr
                                _ = _ := by norm_num
    gcongr
  have t5 : A*B^3 ≤ 1/2^20*B^2 := by
    calc A*B^3 ≤ 1*(1/2^20*B^2) := by gcongr; linarith
      _ = _ := one_mul _
  have t6 : B^4 ≤ 1/2^20*B^2 := by
    calc B^4 = B*(B*B^2) := by ring
      _ ≤ 1/2^20*(1*B^2) := by gcongr; linarith
      _ = _ := by ring
  have p1 : 0 ≤ A*B^2 := by positivity
  have p2 : 0 ≤ A^3*B := by positivity
  have p3 : 0 ≤ B^3 := by positivity
  have p4 : 0 ≤ A^2*B^2 := by positivity
  have p5 : 0 ≤ A*B^3 := by positivity
  have p6 : 0 ≤ B^4 := by positivity
  have key : A + (B-A^2/2) + (A^3/3 - A*B) - (w - w^2/2 + w^3/3 - w^4/4) =
      -(1/2*B^2) + (A^2/2-B)^2 - A*B^2 + A^3*B - B^3/3 + 3/2*(A^2*B^2) + A*B^3 + B^4/4 := by rw [hw]; ring
  have s' : |log (1+w) - (w - w^2/2 + w^3/3 - w^4/4)| ≤ 1/25*B^2 := by
    rw [abs_le]
    push_cast at s
    generalize log (1+w) = l at *
    ring_nf at s ⊢
    constructor <;> linarith [s.1, s.2]
  rw [← hw]
  rw [abs_le] at s' ⊢
  norm_num at *
  constructor <;> linarith [s'.1, s'.2]

theorem floor_near (a b : ℕ) (b0 : 0 < b) : |((a/b : ℕ) : ℝ) - a/b| ≤ 1 := by
  have p : (0:ℝ) < b := by exact_mod_cast b0
  have l : ((a/b : ℕ) : ℝ)*b ≤ a := by exact_mod_cast Nat.div_mul_le_self a b
  have h : (a:ℝ) < ((a/b : ℕ) : ℝ)*b + b := by exact_mod_cast Nat.lt_div_mul_add (a := a) b0
  have l := (le_div_iff₀ p).mpr l
  have h : (a:ℝ)/b < ((a/b : ℕ) : ℝ)+1 := by rw [div_lt_iff₀ p]; linarith
  rw [abs_le]
  constructor <;> linarith

theorem place_div {b : ℕ} (hb : b ≤ 150) (m : ℝ) : place b m = m/bot b := by
  unfold place bot
  rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add]
  congr 2; omega

theorem place_mono {b : ℕ} {m n : ℝ} (m0 : 0 ≤ m) (h : m ≤ n) : T (place b m) ≤ T (place b n) := by
  unfold T place
  have : 0 ≤ m*2^b/2^150 := by positivity
  gcongr

set_option maxHeartbeats 4000000 in
/-- **The cubic of a block** and the exact function. -/
theorem cubic_near {F b X X0 i B E : ℕ} {c0 c1 c2 c3 : ℤ} (cub : Cubic F b X c0 c1 c2 c3) (hb : b ≤ 149)
    (x0 : 2^23 ≤ X0) (x1 : X0 ≤ X) (hi : i < B) (B1 : B ≤ 2^13) (hF : F ≤ 100)
    (rest : 55*2^F*B^4 ≤ 100*E*(square b X0*square b X0)) :
    |(cubicAt c0 c1 c2 c3 i : ℝ) - 2^F*T (place b (X+i : ℕ))| ≤ 3*(Sweep.powers B : ℕ) + E + (2^(F-78) : ℕ) + 8 := by
  obtain ⟨ok, h0, h1, h2, h3⟩ := cub
  have ex := exact_near ok (by omega)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = bot b := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; unfold bot; positivity
  have X8 : (2:ℝ)^23 ≤ X := by exact_mod_cast x0.trans x1
  have Xp : (0:ℝ) < X := by linarith [show (0:ℝ) < 2^23 by positivity]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = X*X+q*q := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have XS : (X:ℝ)*X ≤ S := by rw [hS]; nlinarith
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have iB : (i:ℝ) ≤ B := by exact_mod_cast hi.le
  have i13 : (i:ℝ) ≤ 2^13 := by exact_mod_cast (show i ≤ 2^13 by omega)
  obtain ⟨A, hA⟩ : ∃ A, A = 2*X*i/S := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i:ℝ)^2/S := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have AQ : A^2 ≤ 4*Q := by
    rw [hA, hQ, div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) S0]
    calc (2*X*i)^2*S = 4*i^2*(X*X)*S := by ring
      _ ≤ 4*i^2*S*S := by gcongr
      _ = _ := by ring
  have A1 : A ≤ 1/2^9 := by
    rw [hA, div_le_iff₀ S0]
    have : (2:ℝ)^23*X ≤ X*X := mul_le_mul_of_nonneg_right X8 Xp.le
    have : (X:ℝ)*i ≤ X*2^13 := by gcongr
    linarith
  have Q1 : Q ≤ 1/2^20 := by
    rw [hQ, div_le_iff₀ S0]
    have a : (2:ℝ)^23*2^23 ≤ X*X := mul_le_mul X8 X8 (by positivity) Xp.le
    have c : (i:ℝ)^2 ≤ (2^13)^2 := by gcongr
    linarith
  have l := log_quartic A0 Q0 AQ A1 Q1
  -- The step of the function.
  have step : T (place b (X+i : ℕ)) = T (place b X) + log (1+(A+Q)) := by
    have p1 : 0 < 1 + place b X^2 := by positivity
    have w0 : 0 < 1+(A+Q) := by linarith
    unfold T
    rw [add_assoc, ← log_mul p1.ne' w0.ne']
    congr 2
    rw [place_div (by omega), place_div (by omega), ← hq, hA, hQ]
    push_cast
    rw [hS] at S0 ⊢
    field_simp
    ring
  -- The coefficients.
  have F0 : (0:ℝ) < 2^F := by positivity
  have pow1 : (2:ℝ)^100 = 2^F*2^(100-F) := by rw [← pow_add]; congr 1; omega
  have sq : ((X*X + bot b*bot b : ℕ) : ℝ) = S := by rw [hS, hq]; push_cast; ring
  have sp : 0 < X*X + bot b*bot b := by
    have : (0:ℝ) < ((X*X + bot b*bot b : ℕ) : ℝ) := by rw [sq]; exact S0
    exact_mod_cast this
  have qc : ((bot b : ℕ) : ℝ) = q := hq.symm
  have e0 : |(c0:ℝ) - 2^F*T (place b X)| ≤ 1 + 2^F*(1/2^80*(2/3)) := by
    have f := floor_near (exact b X) (2^(100-F)) (Nat.two_pow_pos _)
    rw [h0, Int.cast_natCast]
    have e : ((exact b X : ℕ) : ℝ)/((2^(100-F) : ℕ) : ℝ) = 2^F*(exact b X/2^100) := by
      rw [pow1, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ F0.ne']
    rw [e] at f
    have g : |(2:ℝ)^F*((exact b X : ℕ)/2^100) - 2^F*T (place b X)| ≤ 2^F*(1/2^80*(2/3)) := by
      rw [← mul_sub, abs_mul, abs_of_pos F0]; gcongr
    have := abs_add_le (((exact b X/2^(100-F) : ℕ) : ℝ) - 2^F*(exact b X/2^100)) (2^F*((exact b X : ℕ)/2^100) - 2^F*T (place b X))
    rw [sub_add_sub_cancel] at this
    exact this.trans (add_le_add f g)
  have e1 : |(c1:ℝ) - 2^F*(2*X/S)| ≤ 1 := by
    have f := floor_near (2^(F+1)*X) (X*X + bot b*bot b) sp
    rw [h1, Int.cast_natCast]
    rw [sq] at f
    refine le_of_eq_of_le (congrArg _ (congrArg _ ?_)) f
    push_cast; ring
  have e2 : |(c2:ℝ) - 2^F*((q*q - X*X)/S^2)| ≤ 2 := by
    have f := floor_near (2^F*(bot b*bot b)) ((X*X + bot b*bot b)*(X*X + bot b*bot b)) (Nat.mul_pos sp sp)
    have g := floor_near (2^F*(X*X)) ((X*X + bot b*bot b)*(X*X + bot b*bot b)) (Nat.mul_pos sp sp)
    rw [Nat.cast_mul (X*X + bot b*bot b), sq] at f g
    rw [h2, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have e : (2:ℝ)^F*((q*q - X*X)/S^2) = ((2^F*(bot b*bot b) : ℕ) : ℝ)/(S*S) - ((2^F*(X*X) : ℕ) : ℝ)/(S*S) := by
      push_cast; rw [qc]; field_simp
    rw [e, sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  have e3 : |(c3:ℝ) - 2^F*(2*X^3/(3*S^3) - 2*X*q^2/S^3)| ≤ 2 := by
    have s3 := Nat.mul_pos (Nat.mul_pos sp sp) sp
    have f := floor_near (2^(F+1)*(X*X*X)) (3*((X*X + bot b*bot b)*(X*X + bot b*bot b)*(X*X + bot b*bot b))) (by omega)
    have g := floor_near (2^(F+1)*(X*(bot b*bot b))) ((X*X + bot b*bot b)*(X*X + bot b*bot b)*(X*X + bot b*bot b)) s3
    rw [Nat.cast_mul 3, Nat.cast_mul (_*_) (X*X + bot b*bot b), Nat.cast_mul (X*X + bot b*bot b), sq] at f
    rw [Nat.cast_mul (_*_) (X*X + bot b*bot b), Nat.cast_mul (X*X + bot b*bot b), sq] at g
    rw [h3, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    have e : (2:ℝ)^F*(2*X^3/(3*S^3) - 2*X*q^2/S^3) =
        ((2^(F+1)*(X*X*X) : ℕ) : ℝ)/((3 : ℕ)*(S*S*S)) - ((2^(F+1)*(X*(bot b*bot b)) : ℕ) : ℝ)/(S*S*S) := by
      push_cast; rw [qc]; field_simp; ring
    rw [e, sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith)
  -- The rest of the series.
  have rem : (2:ℝ)^F*(11/20*Q^2) ≤ E := by
    have r : (55:ℝ)*2^F*B^4 ≤ 100*E*((square b X0 : ℕ)*(square b X0 : ℕ)) := by exact_mod_cast rest
    have s0 : ((square b X0 : ℕ) : ℝ) ≤ S := by
      unfold square AsIf.LogCauchy.top
      rw [Nat.sub_eq_zero_of_le (show b ≤ 150 by omega), pow_zero, Nat.mul_one, hS, hq]
      push_cast
      have : (X0:ℝ) ≤ X := by exact_mod_cast x1
      gcongr
    have r : (55:ℝ)*2^F*i^4 ≤ 100*E*(S*S) := by
      calc (55:ℝ)*2^F*i^4 ≤ 55*2^F*B^4 := by gcongr
        _ ≤ _ := r
        _ ≤ _ := by gcongr
    have : (2:ℝ)^F*(11/20*Q^2) = 55*2^F*i^4/(100*(S*S)) := by rw [hQ]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    linarith
  have tail : (2:ℝ)^F*(1/2^80*(2/3)) ≤ (2^(F-78) : ℕ) := by
    have : (2:ℝ)^F ≤ 2^(F-78)*2^78 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    calc (2:ℝ)^F*(1/2^80*(2/3)) ≤ 2^(F-78)*2^78*(1/2^80*(2/3)) := by gcongr
      _ = 2^(F-78)*(1/6) := by ring
      _ ≤ _ := by have : (0:ℝ) < 2^(F-78) := by positivity
                  linarith
  have main : 2^F*(A + (Q-A^2/2) + (A^3/3 - A*Q)) = 2^F*(2*X/S)*i + 2^F*((q*q - X*X)/S^2)*(i*i) +
      2^F*(2*X^3/(3*S^3) - 2*X*q^2/S^3)*(i*i*i) := by
    rw [hA, hQ]
    have hq2 : q*q = S - X*X := by rw [hS]; ring
    have hq3 : q^2 = S - X*X := by rw [pow_two, hq2]
    rw [hq2, hq3]
    field_simp
    ring
  have l' : |(2:ℝ)^F*log (1+(A+Q)) - 2^F*(A + (Q-A^2/2) + (A^3/3 - A*Q))| ≤ (E:ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos F0]
    exact (mul_le_mul_of_nonneg_left l F0.le).trans rem
  have t1 : |((c1:ℝ) - 2^F*(2*X/S))*i| ≤ 1*B := by rw [abs_mul, abs_of_nonneg i0]; gcongr
  have t2 : |((c2:ℝ) - 2^F*((q*q - X*X)/S^2))*(i*i)| ≤ 2*((B:ℝ)*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ)*i by positivity)]; gcongr
  have t3 : |((c3:ℝ) - 2^F*(2*X^3/(3*S^3) - 2*X*q^2/S^3))*(i*i*i)| ≤ 2*((B:ℝ)*B*B) := by
    rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ)*i*i by positivity)]; gcongr
  have pw : ((Sweep.powers B : ℕ) : ℝ) = 1 + B + B*B + B*B*B := by unfold Sweep.powers; push_cast; rfl
  have BB : (0:ℝ) ≤ B*B ∧ (0:ℝ) ≤ B*B*B ∧ (0:ℝ) ≤ B := ⟨by positivity, by positivity, by positivity⟩
  rw [pw, step, mul_add]
  unfold cubicAt
  push_cast at tail ⊢
  rw [main] at l'
  generalize (2:ℝ)^F*T (place b X) = p0 at *
  generalize (2:ℝ)^F*(2*X/S) = p1 at *
  generalize (2:ℝ)^F*((q*q - X*X)/S^2) = p2 at *
  generalize (2:ℝ)^F*(2*X^3/(3*S^3) - 2*X*q^2/S^3) = p3 at *
  generalize (2:ℝ)^F*log (1+(A+Q)) = L at *
  generalize (2:ℝ)^F*(1/2^80*(2/3)) = τ at *
  generalize (2:ℝ)^(F-78) = τ' at *
  rw [sub_mul] at t1 t2 t3
  rw [abs_le] at *
  obtain ⟨b1, b2, b3⟩ := BB
  constructor <;> linarith [e0.1, e0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, l'.1, l'.2]

/-! ### Results below 32 -/

/-- The sizes of a run. -/
theorem run_facts {u : Run} (ok : u.ok = true) : 114 ≤ u.b ∧ u.b ≤ 149 ∧ u.full ≤ 92 ∧ u.k ≤ 13 ∧ 2^23 ≤ u.X ∧ u.X ≤ u.lo ∧
    u.lo < u.hi ∧ u.hi ≤ u.X + u.n*2^u.k ∧ 55*2^u.full*(2^u.k)^4 ≤ 100*u.E*(square u.b u.X*square u.b u.X) ∧
    u.slack ≤ u.D ∧ 4*u.margin ≤ 2^(100-u.h) ∧ 20 ≤ u.h ∧ u.h ≤ 24 ∧ exactOk u.b u.lo = true ∧
    exactOk u.b (u.hi-1) = true ∧ errAt (exact u.b (u.hi-1)) + 2^23 ≤ u.margin ∧
    2^24*2^(100-u.h) + 2^23 ≤ exact u.b u.lo ∧ exact u.b (u.hi-1) + 2^23 ≤ 2^25*2^(100-u.h) := by
  simp only [Run.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩ := ok
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

theorem run_margin {u : Run} (ok : u.ok = true) (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ}
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) : ∀ z : ℤ, z % 2 = 1 →
      (u.margin : ℝ) ≤ |T (place u.b m)*2^100 - z*2^(100-u.h)| := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, h12, h13, -⟩ := run_facts ok
  obtain ⟨Z, c0, c1, c2, c3, z1, z2, z3, cub, far⟩ := run_cubic (by omega) clear (h6.trans lo) (by omega) hl
  have near := cubic_near cub h2 h5 z1 (i := m-Z) (B := 2^u.k) (E := u.E) (by omega)
    (Nat.pow_le_pow_right (by decide) h4) (by omega) h9
  rw [show Z + (m-Z) = m by omega] at near
  intro z hz
  have far := far z hz
  have far : (u.D:ℝ) ≤ |(cubicAt c0 c1 c2 c3 (m-Z) : ℝ) - z*2^(26+3*u.k)| := by
    have : ((u.D : ℤ) : ℝ) ≤ ((|cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)| : ℤ) : ℝ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast far
    push_cast at this; exact this
  have sl : (u.slack : ℝ) = 3*(Sweep.powers (2^u.k) : ℕ) + u.E + (2^(u.full-78) : ℕ) + 8 := by
    unfold Run.slack; push_cast; rfl
  have mg : (u.margin : ℝ) = (u.D - u.slack)*2^(100-u.full) := by
    unfold Run.margin; rw [Nat.cast_mul, Nat.cast_sub h10]; push_cast; rfl
  have step : (u.D:ℝ) - u.slack ≤ |2^u.full*T (place u.b m) - z*2^(26+3*u.k)| := by
    rw [sl]
    have := abs_sub_le (cubicAt c0 c1 c2 c3 (m-Z) : ℝ) (2^u.full*T (place u.b m)) ((z:ℝ)*2^(26+3*u.k))
    linarith
  have e : T (place u.b m)*2^100 - z*2^(100-u.h) = (2^u.full*T (place u.b m) - z*2^(26+3*u.k))*2^(100-u.full) := by
    have e1 : (2:ℝ)^100 = 2^u.full*2^(100-u.full) := by rw [← pow_add]; congr 1; omega
    have e2 : (2:ℝ)^(100-u.h) = 2^(26+3*u.k)*2^(100-u.full) := by
      rw [← pow_add]; congr 1; unfold Run.full at *; omega
    rw [e1, e2]; ring
  rw [mg, e, abs_mul, abs_of_pos (show (0:ℝ) < 2^(100-u.full) by positivity)]
  gcongr

set_option maxHeartbeats 1000000 in
/-- **An input of a run rounds as its double word.** -/
theorem round_run {u : Run} (ok : u.ok = true) (clear : u.clear (Packed.moments (28+6*u.k) u.k) = true) {m : ℕ}
    (lo : u.lo ≤ m) (hi : m < u.hi) (hl : m ∉ u.skip) {s : ℝ} {w : W} (r : Nearest s w)
    (near : |s - T (place u.b m)| ≤ (28*T (place u.b m) + 30)/2^49) : Nearest (T (place u.b m)) w := by
  have far := run_margin ok clear lo hi hl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := run_facts ok
  have a := abs_le.mp (exact_near h14 (by omega))
  have b := abs_le.mp (exact_near h15 (by omega))
  have t1 : T (place u.b (u.lo : ℕ)) ≤ T (place u.b m) := place_mono (Nat.cast_nonneg _) (by exact_mod_cast lo)
  have t2 : T (place u.b m) ≤ T (place u.b (u.hi-1 : ℕ)) :=
    place_mono (Nat.cast_nonneg _) (by exact_mod_cast (show m ≤ u.hi-1 by omega))
  generalize T (place u.b (u.lo : ℕ)) = t0 at *
  generalize T (place u.b (u.hi-1 : ℕ)) = t3 at *
  generalize T (place u.b m) = t at *
  have err : ((28*exact u.b (u.hi-1) + 30*U : ℕ) : ℝ)/2^49 ≤ (errAt (exact u.b (u.hi-1)) : ℕ) := by
    have := floor_near (28*exact u.b (u.hi-1) + 30*U) (2^49) (Nat.two_pow_pos _)
    unfold errAt
    rw [show (((28*exact u.b (u.hi-1) + 30*U)/2^49 + 1 : ℕ) : ℝ) = (((28*exact u.b (u.hi-1) + 30*U)/2^49 : ℕ) : ℝ) + 1 by
      rw [Nat.cast_add, Nat.cast_one]]
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    linarith [(abs_le.mp this).1]
  rw [tables_ok.1] at err
  have h16 : ((errAt (exact u.b (u.hi-1)) : ℕ) : ℝ) + 2^23 ≤ u.margin := by exact_mod_cast h16
  have h17 : (2:ℝ)^24*2^(100-u.h) + 2^23 ≤ (exact u.b u.lo : ℕ) := by exact_mod_cast h17
  have h18 : ((exact u.b (u.hi-1) : ℕ) : ℝ) + 2^23 ≤ 2^25*2^(100-u.h) := by exact_mod_cast h18
  have w1 : t*2^100 ≤ (exact u.b (u.hi-1) : ℕ) + 2^21 := by
    have := b.1
    linarith
  have w2 : ((exact u.b u.lo : ℕ) : ℝ) ≤ t*2^100 + 2^21 := by
    have := a.2
    linarith
  have P : (2:ℝ)^(200-u.h) = 2^(100-u.h)*2^100 := by rw [← pow_add]; congr 1; omega
  refine AtOver.round_near (D := u.margin*2^100) (e := (errAt (exact u.b (u.hi-1)) + 2^22)*2^100) (h := u.h) (j := 0) r
    (by rw [pow_zero, mul_one]) (by omega) ?_ ?_ ?_ (.inr ?_) ?_ ?_
  · rw [pow_zero, mul_one]
    have n : |s - t| * 2^100 ≤ (errAt (exact u.b (u.hi-1)) : ℕ) + 2^22 := by
      have n := mul_le_mul_of_nonneg_right near (show (0:ℝ) ≤ 2^100 by positivity)
      have e : (28*t+30)/2^49*2^100 = (28*(t*2^100) + 30*2^100)/2^49 := by ring
      rw [e] at n
      refine n.trans ?_
      push_cast at err
      have : (28*(t*2^100) + 30*2^100)/2^49 ≤ (28*((exact u.b (u.hi-1) : ℕ) : ℝ) + 30*2^100)/2^49 + 28*2^21/2^49 := by
        linarith
      have : (28:ℝ)*2^21/2^49 ≤ 2^22 := by norm_num
      linarith
    calc |s - t| * (2:ℝ)^200 = |s - t| * 2^100*2^100 := by ring
      _ ≤ (((errAt (exact u.b (u.hi-1)) : ℕ) : ℝ) + 2^22)*2^100 := by gcongr
      _ = _ := by push_cast; ring
  · have : errAt (exact u.b (u.hi-1)) + 2^23 ≤ u.margin := by exact_mod_cast h16
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  · rw [show 200-u.h = (100-u.h)+100 by omega, Nat.pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h11
  · rw [P, show t*2^200 = t*2^100*2^100 by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [P, show t*2^200 = t*2^100*2^100 by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro z hz
    have := far z hz
    rw [P, show t*2^200 - z*(2^(100-u.h)*2^100) = (t*2^100 - z*2^(100-u.h))*2^100 by ring, abs_mul,
      abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    push_cast
    gcongr; norm_num

/-! ### The logarithm of `1+x^2` -/

open AsIf.Asinh (lowOf fields low_scale low_zero reduced log_parts entries tail_near near_center exponent_val)
open AsIfReal.Asinh (high_real reduced_real inside_small within_real unit_real fast_ok split_code exponent_le)
open AsIfReal.Hypot1 (abs_between)
open AsIfReal.Asin (of_val zero_word two_word twice_real df_add_real prod_ok word_pair)
open AsIfReal.Softsign (abs_int Ok dv add_real mul_real two_real ok_of_pair real_le_iff abs_near)
open Model (Within)

/-- The low word after the scaling, for exponents up to 100. -/
theorem low_real {y : DF} (o : Ok y) {e m : ℕ} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : e ≤ 100) :
    Ok ⟨Log2.significand m, lowOf y⟩ ∧ |real (lowOf y) - real y.lo/2^e| ≤ 41/10/2^49 := by
  obtain ⟨vh, rh⟩ := high_real code m23 (by omega)
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  have E0 : (0:ℝ) < 2^e := by positivity
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by
    have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
    have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
    linarith
  have M0 : 0 < 1 + (m:ℝ)/2^23 := by positivity
  have sm := o.small
  have sm' : 2^24*(val y.lo).natAbs ≤ (2^23+m)*2^(e+126) := by
    unfold real at sm
    rw [vh, abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity), one_div_mul_eq_div,
      le_div_iff₀ (by positivity)] at sm
    rw [Nat.mul_comm]; exact_mod_cast sm
  obtain ⟨c, fc, vc, eq, fp, sz⟩ := low_scale code m23 e1 o.lo sm'
  have rc : real c = 1/2^e := by
    refine of_val vc ?_
    push_cast
    rw [show (2:ℝ)^149 = 2^(149-e)*2^e by rw [← pow_add]; congr 1; omega]
    field_simp
  have small : |real y.lo*real c| ≤ 1/2^23 := by
    rw [rc, mul_one_div, abs_div, abs_of_pos E0, div_le_iff₀ E0]
    rw [rh, abs_of_pos (mul_pos M0 E0)] at sm
    have := mul_le_mul_of_nonneg_right M2.le E0.le
    norm_num [-abs_nonneg] at sm ⊢; linarith
  have t := (mul_real o.lo fc (small.trans (by norm_num))).2
  rw [eq]
  refine ⟨⟨fs, fp, ?_⟩, ?_⟩
  · dsimp only
    unfold real
    rw [vs, show ((2^23+m : ℕ) : ℤ)*2^126 = (((2^23+m)*2^126 : ℕ) : ℤ) by push_cast; ring, abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    have : ((val (fmul y.lo c)).natAbs : ℝ) ≤ (2^23+m)*2^102 := by exact_mod_cast sz
    push_cast
    refine this.trans (le_of_eq ?_)
    ring
  · rw [rc, mul_one_div] at t small
    norm_num [-abs_nonneg] at t small ⊢; linarith

/-- `Asinh.log_real` for all exponents. -/
theorem log_wide {y : DF} (o : Ok y) {e m k : ℕ} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23)
    (e127 : e ≤ 127) (low : Ok ⟨Log2.significand m, lowOf y⟩ ∧ |real (lowOf y) - real y.lo/2^e| ≤ 9/2^49) (ek : e + k ≤ 128) (away : e + k = 0 → 2^16 ≤ m)
    (large : 1/2^8 ≤ log (dv y) + k*log 2) :
    Ok (asif_log_df y (BitVec.ofNat 32 k)) ∧
      |dv (asif_log_df y (BitVec.ofNat 32 k)) - (log (dv y) + k*log 2)| ≤ (15*(e+k+2) + 21)/2^49 := by
  obtain ⟨he, hm, hj⟩ := fields code m23
  obtain ⟨vh, rh⟩ := high_real code m23 e127
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (m:ℝ)/2^23 := ⟨_, rfl⟩
  have rs : real (Log2.significand m) = M := by
    rw [hM]; refine of_val vs ?_
    push_cast; ring
  rw [← hM] at rh
  have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
  have M1 : 1 ≤ M := by rw [hM]; have : 0 ≤ (m:ℝ)/2^23 := by positivity
                        linarith
  have M2 : M < 2 := by rw [hM]; have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
                        linarith
  have E0 : (0:ℝ) < 2^e := by positivity
  obtain ⟨ol, el⟩ := low
  have M0 : 0 < M := lt_of_lt_of_le one_pos M1
  -- The table.
  obtain ⟨j, hj'⟩ : ∃ j, j = (m+2^16)/2^17 := ⟨_, rfl⟩
  have j65 : j < 65 := by omega
  rw [← hj'] at hj
  obtain ⟨t1, t2, t3⟩ := entries j j65
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range j j65
  have tab := Log.table_near j65
  have two := Log.ln2_near
  have nc := near_center m23
  rw [← hj'] at nc
  rw [log_parts, he, hm, hj, t1, t2, t3]
  generalize hc : ASIF_LOG2_INVC.getD j 0 = c at *
  have rc : real c = ((Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine of_val vc ?_
    push_cast; ring
  generalize Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have near : |M*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show M*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hM]; push_cast; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have C1 : (1:ℝ)/2 ≤ I/256 := by linarith
  have C2 : (I:ℝ)/256 ≤ 1 := by linarith
  generalize hC : (I:ℝ)/256 = C at *
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rs fc rc M1 M2.le C1 C2 near
  generalize hz : reduced ⟨Log2.significand m, lowOf y⟩ c = z at *
  obtain ⟨fw, vw⟩ := exponent_val ek
  obtain ⟨S, d, eq, fS, fd, dz, Sz, r1, r2, near'⟩ := tail_near (z := z) (inside_small z1 z2 z3 z4) j65 ek (by omega) fw vw
  rw [eq]
  -- The value in real numbers.
  have dz : |real d| ≤ 1/2^10 := by
    have := within_real dz
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have Sz : |real S| ≤ 2^10 := by
    have := within_real Sz
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at this
    push_cast at this
    norm_num [-abs_nonneg] at this ⊢; linarith
  have near' := within_real near'
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_add, Rat.cast_add, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
    Rat.cast_mul, Rat.cast_div, Rat.cast_div, Logf.centers_eq j j65, Logf.ln2_eq] at near'
  simp only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] at near'
  have size : |dv z| ≤ 77/2^13 := by
    have := abs_near z5
    have a := abs_add_le (M*C - 1) (real (lowOf y)*C)
    rw [show M*C - 1 + real (lowOf y)*C = (M + real (lowOf y))*C - 1 by ring] at a
    have l := ol.small
    dsimp only at l
    rw [rs, abs_of_pos M0] at l
    have b : |real (lowOf y)*C| ≤ 1/2^23 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < C)]
      have := mul_le_mul_of_nonneg_left C2 (abs_nonneg (real (lowOf y)))
      norm_num [-abs_nonneg] at l ⊢; linarith
    norm_num [-abs_nonneg, -abs_mul] at this a b near ⊢; linarith
  have pz := Logf.ln_poly_near size
  change |dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + _ + _)| * _ ≤ _ at near'
  -- The exact logarithm.
  obtain ⟨X, hX⟩ : ∃ X, X = (M + real y.lo/2^e)*C := ⟨_, rfl⟩
  have ly : |real y.lo/2^e| ≤ 1/2^23 := by
    have sm := o.small
    rw [rh, abs_of_pos (mul_pos M0 E0)] at sm
    rw [abs_div, abs_of_pos E0, div_le_iff₀ E0]
    have := mul_le_mul_of_nonneg_right M2.le E0.le
    norm_num [-abs_nonneg] at sm ⊢; linarith
  have ly' := abs_le.mp ly
  have Q0 : 0 < M + real y.lo/2^e := by have := ly'.1; norm_num at this; linarith
  have C0 : 0 < C := by linarith
  have zX : |(1 + dv z) - X| ≤ 195/10/2^49 := by
    have b : |(real (lowOf y) - real y.lo/2^e)*C| ≤ 9/2^49 := by
      rw [abs_mul, abs_of_pos C0]
      exact (mul_le_of_le_one_right (abs_nonneg _) C2).trans el
    have a := abs_add_le (dv z - ((M + real (lowOf y))*C - 1)) ((real (lowOf y) - real y.lo/2^e)*C)
    rw [show dv z - ((M + real (lowOf y))*C - 1) + (real (lowOf y) - real y.lo/2^e)*C = 1 + dv z - X by
      rw [hX]; ring] at a
    norm_num [-abs_nonneg, -abs_mul] at a b z5 ⊢; linarith
  have size' := abs_le.mp size
  have zX' := abs_le.mp zX
  have logs := Log.log_close (B := 99/100) (by norm_num)
    (show 99/100 ≤ 1 + dv z by have a := size'.1; norm_num at a; linarith)
    (show 99/100 ≤ X by have a := size'.1; have b := zX'.2; norm_num at a b; linarith) zX
  have value : log (dv y) = log X + -log C + e*log 2 := by
    have : dv y = X/C*2^e := by
      unfold dv
      rw [rh, hX, mul_div_assoc, div_self C0.ne', mul_one, add_mul, div_mul_cancel₀ _ E0.ne']
    rw [this, Real.log_mul (div_pos (hX ▸ mul_pos Q0 C0) C0).ne' E0.ne', Real.log_div (hX ▸ mul_pos Q0 C0).ne' C0.ne',
      Real.log_pow]; ring
  have ln : |((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2| ≤ 1/2^90 := by
    rw [Nat.cast_add, ← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg (by positivity)]
    have : (e:ℝ)+k ≤ 128 := by exact_mod_cast ek
    calc _ ≤ 128*(1/2^99:ℝ) := mul_le_mul this Log.ln2_near (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have near' : |dv (asif_df_fast2sum S d) - (log (dv y) + k*log 2)| ≤ (15*(e+k+2) + 21)/2^49 := by
    rw [← le_div_iff₀ (by positivity)] at near'
    have g : (((Logf.gap ((e+k : ℕ) : ℤ) + 2^109 + (2^110 + 2^63) : ℕ) : ℝ))/2^160 ≤ (15*(e+k+2) + 1/10*8)/2^49 := by
      unfold Logf.gap Logf.reach
      rw [ite_eq_left (by omega), Int.toNat_natCast]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num; linarith
    have near' := near'.trans g
    rw [value]
    rw [show dv (asif_df_fast2sum S d) - (log X + -log C + e*log 2 + k*log 2) =
      (dv (asif_df_fast2sum S d) - (Log.poly Logf.coeffs (dv z) + (Log.lnTable.getD j 0 : ℤ)/2^100 +
        ((e+k : ℕ) : ℝ)*(Log.ln2/2^100))) + (((log (1 + dv z) - log X) - (log (1 + dv z) - Log.poly Logf.coeffs (dv z))) +
        ((((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2) - (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100))) by ring]
    have a1 := abs_sub (log (1 + dv z) - log X) (log (1 + dv z) - Log.poly Logf.coeffs (dv z))
    have a2 := abs_sub (((e+k : ℕ) : ℝ)*(Log.ln2/2^100) - (e+k)*log 2) (-log C - (Log.lnTable.getD j 0 : ℤ)/2^100)
    refine (abs_add_le _ _).trans ((add_le_add near' ((abs_add_le _ _).trans (add_le_add (a1.trans
      (add_le_add logs pz)) (a2.trans (add_le_add ln tab))))).trans ?_)
    rw [show (15*((e:ℝ)+k+2) + 21)/2^49 = (15*(e+k+2) + 1/10*8)/2^49 + 202/10/2^49 by ring]
    refine add_le_add le_rfl ?_
    norm_num
  refine ⟨?_, near'⟩
  -- The last step is exact, because the result is large.
  have b1 : (15*((e:ℝ)+k+2) + 21)/2^49 ≤ 1/2^20 := by
    have : (e:ℝ)+k ≤ 128 := by exact_mod_cast ek
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have b2 := abs_near (x := log (dv y) + k*log 2) (y := dv (asif_df_fast2sum S d)) (d := 1/2^20)
    (by rw [abs_sub_comm]; exact near'.trans b1)
  exact fast_ok fS fd dz Sz (by
    have := le_abs_self (log (dv y) + k*log 2)
    norm_num [-abs_nonneg] at b2 large ⊢; linarith)

set_option maxHeartbeats 1000000 in
/-- The low word for exponents above 100. -/
theorem low_big {y : DF} (o : Ok y) {e m : ℕ} (code : y.hi.toNat = (e+127)*2^23 + m) (m23 : m < 2^23) (e1 : 100 < e)
    (e2 : e ≤ 127) : Ok ⟨Log2.significand m, lowOf y⟩ ∧ |real (lowOf y) - real y.lo/2^e| ≤ 9/2^49 := by
  obtain ⟨vh, rh⟩ := high_real code m23 e2
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  have E0 : (0:ℝ) < 2^e := by positivity
  have M2 : 1 + (m:ℝ)/2^23 < 2 := by
    have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
    have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
    linarith
  have M0 : 0 < 1 + (m:ℝ)/2^23 := by positivity
  have sm := o.small
  have sm' : 2^24*(val y.lo).natAbs ≤ (2^23+m)*2^(e+126) := by
    unfold real at sm
    rw [vh, abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity), one_div_mul_eq_div,
      le_div_iff₀ (by positivity)] at sm
    rw [Nat.mul_comm]; exact_mod_cast sm
  clear vh
  obtain ⟨c, d, p, fc, vc, fd, vd, pe, eq, f1, f2, sz⟩ : ∃ c d p : W, finite c ∧ val c = 2^(149-100) ∧ finite d ∧
      val d = 2^(149-(e-100)) ∧ p = fmul y.lo c ∧ lowOf y = fmul p d ∧ finite p ∧ finite (fmul p d) ∧
      (val (fmul p d)).natAbs ≤ (2^23+m)*2^102 := by
    obtain ⟨c, d, h1, h2, h3, h4, h5, h6, h7, h8⟩ := low_high code m23 e1 e2 o.lo sm'
    exact ⟨c, d, _, h1, h2, h3, h4, rfl, h5, h6, h7, h8⟩
  clear sm'
  have rc : real c = 1/2^100 := by
    refine of_val vc ?_
    push_cast; norm_num
  have rd : real d = 1/2^(e-100) := by
    refine of_val vd ?_
    push_cast
    rw [show (2:ℝ)^149 = 2^(149-(e-100))*2^(e-100) by rw [← pow_add]; congr 1; omega]
    field_simp
  have split : (2:ℝ)^e = 2^100*2^(e-100) := by rw [← pow_add]; congr 1; omega
  have G0 : (1:ℝ) ≤ 2^(e-100) := one_le_pow₀ (by norm_num)
  have small : |real y.lo/2^e| ≤ 1/2^23 := by
    rw [abs_div, abs_of_pos E0, div_le_iff₀ E0]
    rw [rh, abs_of_pos (mul_pos M0 E0)] at sm
    have := mul_le_mul_of_nonneg_right M2.le E0.le
    norm_num [-abs_nonneg] at sm ⊢; linarith
  -- The first product, divided by the second power.
  have big : |real y.lo*real c| ≤ 1/2^23*2^(e-100) := by
    have : real y.lo*real c = real y.lo/2^e*2^(e-100) := by rw [rc, split]; field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(e-100))]
    gcongr
  have G1 : (2:ℝ)^(e-100) ≤ 2^27 := pow_le_pow_right₀ (by norm_num) (by omega)
  have t := (mul_real o.lo fc (big.trans (by linarith))).2
  rw [← pe] at t
  have t1 : |real p*real d - real y.lo/2^e| ≤ 8388609/2^47*(1/2^23) + 1/2^149 := by
    have e1 : real p*real d - real y.lo/2^e = (real p - real y.lo*real c)/2^(e-100) := by
      rw [rd, rc, split]; field_simp
    rw [e1, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(e-100)), div_le_iff₀ (by positivity)]
    refine t.trans ?_
    have : (8388609:ℝ)/2^47*|real y.lo*real c| ≤ 8388609/2^47*(1/2^23*2^(e-100)) := by gcongr
    have : (1:ℝ)/2^149*1 ≤ 1/2^149*2^(e-100) := by gcongr
    linarith
  have n1 := abs_near t1
  have t2 := (mul_real f1 fd (n1.trans (by linarith))).2
  rw [eq]
  refine ⟨⟨fs, f2, ?_⟩, ?_⟩
  · dsimp only
    unfold real
    rw [vs, show ((2^23+m : ℕ) : ℤ)*2^126 = (((2^23+m)*2^126 : ℕ) : ℤ) by push_cast; ring, abs_div, abs_div, abs_int, abs_int, Int.natAbs_natCast, abs_of_pos (by positivity : (0:ℝ) < 2^149),
      ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    have : ((val (fmul p d)).natAbs : ℝ) ≤ (2^23+m)*2^102 := by exact_mod_cast sz
    push_cast
    refine this.trans (le_of_eq ?_)
    ring
  · have := abs_add_le (real (fmul p d) - real p*real d) (real p*real d - real y.lo/2^e)
    rw [sub_add_sub_cancel] at this
    linarith

/-- The logarithm of a pair just above 1. -/
theorem log_first {y : DF} (o : Ok y) {m : ℕ} (code : y.hi.toNat = 127*2^23 + m) (m16 : m < 2^16) :
    finite (asif_log_df y 0#32).hi ∧ finite (asif_log_df y 0#32).lo ∧ |real (asif_log_df y 0#32).lo| ≤ 1/2^29 ∧
      |dv (asif_log_df y 0#32) - log (dv y)| ≤ 20/2^49 := by
  have m23 : m < 2^23 := by omega
  have code' : y.hi.toNat = (0+127)*2^23 + m := code
  obtain ⟨he, hm, hj⟩ := fields code' m23
  obtain ⟨ol, el⟩ := low_real o code' m23 (by omega)
  obtain ⟨-, rh⟩ := high_real code' m23 (by omega)
  obtain ⟨fs, vs⟩ := Log2.significand_val m23
  rw [pow_zero, div_one] at el
  rw [pow_zero, mul_one] at rh
  obtain ⟨t1, t2, t3⟩ := entries 0 (by decide)
  obtain ⟨c0, h0, l0, w0⟩ := first_entry
  have rs : real (Log2.significand m) = 1 + (m:ℝ)/2^23 := by
    refine of_val vs ?_
    push_cast; ring
  have m1 : (m:ℝ)/2^23 ≤ 1/2^7 := by
    have : (m:ℝ) ≤ 2^16 := by exact_mod_cast m16.le
    rw [div_le_iff₀ (by positivity)]; linarith
  have m0 : 0 ≤ (m:ℝ)/2^23 := by positivity
  rw [log_parts, he, hm, hj, show (m+2^16)/2^17 = 0 by omega, t1, t2, t3, c0, h0, l0, w0]
  have one : real 0x3f800000#32 = 1 := of_val (k := 2^149) (by decide +kernel) (by push_cast; norm_num)
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real (C := 1) ol rs (by unfold finite; decide +kernel) one (by linarith)
    (by linarith) (by norm_num) le_rfl (by
      rw [mul_one, add_sub_cancel_left, abs_of_nonneg m0]; linarith)
  rw [mul_one] at z5
  generalize reduced ⟨Log2.significand m, lowOf y⟩ 0x3f800000#32 = z at *
  obtain ⟨g1, g2, g3, g4⟩ := tail_zero (inside_small z1 z2 z3 z4) rfl
  generalize Logf.tailC (Logf.bodyC z) ⟨0#32, 0#32⟩ 0#32 = r at *
  have g3 := within_real g3
  have g4 := within_real g4
  rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160)] at g3
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^160), Rat.cast_sub, Rat.cast_add,
    ← Softsign.real_rv, ← Softsign.real_rv, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv] at g4
  change |dv r - Log.poly Logf.coeffs (dv z)| * _ ≤ _ at g4
  push_cast at g3 g4
  have sm := o.small
  rw [rh, abs_of_nonneg (show 0 ≤ 1 + (m:ℝ)/2^23 by linarith)] at sm
  have size : |dv z| ≤ 77/2^13 := by
    have := abs_near z5
    have a := abs_add_le ((m:ℝ)/2^23) (real (lowOf y))
    rw [abs_of_nonneg m0, show (m:ℝ)/2^23 + real (lowOf y) = 1 + (m:ℝ)/2^23 + real (lowOf y) - 1 by ring] at a
    have := abs_near el
    linarith
  have pz := Logf.ln_poly_near size
  have zX : |(1 + dv z) - dv y| ≤ 146/10/2^49 := by
    have a := abs_add_le (dv z - (1 + (m:ℝ)/2^23 + real (lowOf y) - 1)) (real (lowOf y) - real y.lo)
    rw [show dv z - (1 + (m:ℝ)/2^23 + real (lowOf y) - 1) + (real (lowOf y) - real y.lo) = 1 + dv z - dv y by
      unfold dv; rw [rh]; ring] at a
    linarith
  have size' := abs_le.mp size
  have zX' := abs_le.mp zX
  have logs := Log.log_close (B := 99/100) (by norm_num) (show 99/100 ≤ 1 + dv z by linarith)
    (show 99/100 ≤ dv y by linarith) zX
  refine ⟨g1, g2, by linarith, ?_⟩
  have a1 := abs_add_le (dv r - Log.poly Logf.coeffs (dv z)) (Log.poly Logf.coeffs (dv z) - log (1 + dv z))
  have a2 := abs_add_le (dv r - log (1 + dv z)) (log (1 + dv z) - log (dv y))
  rw [sub_add_sub_cancel] at a1 a2
  rw [abs_sub_comm] at pz
  linarith

theorem one_word : finite 0x3f800000#32 ∧ real 0x3f800000#32 = 1 :=
  ⟨by unfold finite; decide +kernel, of_val (k := 2^149) (by decide +kernel) (by push_cast; norm_num)⟩

/-- `1+a^2` as a pair. The numbers reach `2^114`. -/
theorem den_real {a : W} (fa : finite a) (lo : 1/2^13 ≤ real a) (hi : real a ≤ 2^57) :
    Ok (den a) ∧ |dv (den a) - (1 + real a^2)| ≤ 201/100/2^48*(1 + real a^2) := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have fp : finite (fmul a a) := square_finite fa (by
    unfold real at hi A0
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < 2^149)).mp hi
    have p : 0 < (val a : ℝ) := by
      by_contra n
      exact absurd A0 (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (not_lt.mp n) (by positivity)))
    have : ((val a).natAbs : ℝ) ≤ 2^206 := by
      rw [← abs_int, abs_of_pos p]; linarith
    exact_mod_cast this)
  obtain ⟨o, e⟩ := prod_ok fa fa fp (le_trans (by norm_num) lo) (le_trans (by norm_num) lo)
  obtain ⟨f1, r1⟩ := one_word
  rw [← sq] at e
  have s0 : 0 ≤ real a^2 := sq_nonneg _
  have s1 : real a^2 ≤ 2^114 := by calc real a^2 ≤ (2^57)^2 := by gcongr
                                     _ = _ := by norm_num
  unfold den asif_df_add_f
  dsimp only
  generalize asif_df_2prod a a = q at *
  have os := o.small
  have h0 : 0 ≤ real q.hi := by
    by_contra n
    have n := not_le.mp n
    rw [abs_of_neg n] at os
    have := (abs_le.mp os).2
    unfold dv at e
    linarith
  rw [abs_of_nonneg h0] at os
  have hv : real q.hi ≤ (1+1/2^23)*real a^2 := by
    have := (abs_le.mp os).1
    unfold dv at e
    linarith
  obtain ⟨o1, e1⟩ := two_real o.hi f1 (by rw [r1, abs_of_nonneg h0, abs_one]; linarith)
  rw [r1] at e1
  generalize asif_df_2sum q.hi 0x3f800000#32 = S at *
  have Ss := o1.small
  have hS : |real S.hi| ≤ (1+1/2^23)*(real q.hi+1) := by
    have := abs_near (x := real S.hi) (y := dv S) (d := 1/2^24*|real S.hi|) (by
      rw [show real S.hi - dv S = -real S.lo by unfold dv; ring, abs_neg]; exact Ss)
    rw [e1, abs_of_nonneg (show 0 ≤ real q.hi + 1 by linarith)] at this
    linarith
  have hS' : (1-1/2^23)*(real q.hi+1) ≤ |real S.hi| := by
    have := abs_add_le (real S.hi) (real S.lo)
    rw [show real S.hi + real S.lo = dv S from rfl, e1, abs_of_nonneg (show 0 ≤ real q.hi + 1 by linarith)] at this
    linarith
  have t3 := abs_add_le (real S.lo) (real q.lo)
  obtain ⟨g1, d1⟩ := add_real o1.lo o.lo (by norm_num [-abs_nonneg] at *; linarith)
  have n1 := abs_near d1
  generalize fadd S.lo q.lo = L at *
  have order : |real L| ≤ |real S.hi| := by norm_num [-abs_nonneg] at *; linarith
  have t5 := abs_add_le (real S.hi) (real L)
  obtain ⟨o2, e2⟩ := ok_of_pair (Alg.pair_fast o1.hi g1 (add_real o1.hi g1 (by norm_num [-abs_nonneg] at *; linarith)).1
    (.inl (real_le_iff.mp order)))
  refine ⟨o2, ?_⟩
  have e2 : dv (asif_df_fast2sum S.hi L) = real S.hi + real L := by rw [e2]; unfold real; push_cast; ring
  rw [e2, show real S.hi + real L - (1 + real a^2) = real L - (real S.lo + real q.lo) by
    have : dv S = real S.hi + real S.lo := rfl
    have : dv q = real q.hi + real q.lo := rfl
    linarith]
  norm_num [-abs_nonneg] at *; linarith

theorem pi_words : finite piPair.hi ∧ finite piPair.lo ∧ real piPair.hi = 9602690/2^23 ∧ real piPair.lo = 9337372/2^48 ∧
    |dv piPair - log π| ≤ 1/2^50 := by
  have h : real piPair.hi = 9602690/2^23 := of_val (k := 9602690*2^126) (by decide +kernel) (by push_cast; norm_num)
  have l : real piPair.lo = 9337372/2^48 := of_val (k := 9337372*2^101) (by decide +kernel) (by push_cast; norm_num)
  refine ⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, h, l, ?_⟩
  have p := abs_le.mp LogNormPdf.log_pi_near
  unfold dv LogNormPdf.logPi at *
  rw [h, l, abs_le]
  push_cast at p
  norm_num at *
  constructor <;> linarith [p.1, p.2]

/-- The sum with `log π`. -/
theorem add_pi {l : DF} {v η : ℝ} (f1 : finite l.hi) (f2 : finite l.lo) (lo : |real l.lo| ≤ 1/2^24*|real l.hi| + 1/2^29)
    (v0 : 0 ≤ v) (v1 : v ≤ 2^10) (near : |dv l - v| ≤ η) (η1 : η ≤ 1/2^30) :
    Ok (asif_df_add piPair l) ∧
      |dv (asif_df_add piPair l) - (log π + v)| ≤ η + (601/100*(log π + v) + 1/2)/2^49 := by
  obtain ⟨p1, p2, rh, rl, near'⟩ := pi_words
  have n := abs_le.mp near
  have n' := abs_le.mp near'
  have hh : |real l.hi| ≤ v + η + |real l.lo| := by
    have := abs_near (x := real l.hi) (y := v) (d := η + |real l.lo|) (by
      have := abs_sub (dv l - v) (real l.lo)
      rw [show dv l - v - real l.lo = real l.hi - v by unfold dv; ring] at this
      linarith)
    rw [abs_of_nonneg v0] at this; linarith
  have h0 : -(1/2^20) ≤ real l.hi := by
    have := (abs_le.mp (le_refl |real l.lo|)).2
    have e : dv l = real l.hi + real l.lo := rfl
    norm_num [-abs_nonneg] at *; linarith
  have h1 : real l.hi ≤ |real l.hi| := le_abs_self _
  have sum : |real piPair.hi + real l.hi| = real piPair.hi + real l.hi := abs_of_nonneg (by rw [rh]; linarith)
  have back : |real l.hi| ≤ real l.hi + 1/2^19 := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨o, d⟩ := df_add_real (r := piPair) (s := l) (L := 9337372/2^48 + (1/2^24*|real l.hi| + 1/2^29)) p1 p2 f1 f2
    (by rw [rl, abs_of_pos (by positivity : (0:ℝ) < 9337372/2^48)]; linarith)
    (by rw [sum, rh]; norm_num [-abs_nonneg] at *; linarith)
    (by rw [rh, abs_of_pos (by positivity : (0:ℝ) < 9602690/2^23)]; norm_num [-abs_nonneg] at *; linarith)
  refine ⟨o, ?_⟩
  rw [sum, rh] at d
  have a := abs_add_le (dv (asif_df_add piPair l) - (dv piPair + dv l)) (dv piPair - log π + (dv l - v))
  rw [show dv (asif_df_add piPair l) - (dv piPair + dv l) + (dv piPair - log π + (dv l - v)) =
    dv (asif_df_add piPair l) - (log π + v) by ring] at a
  have b := abs_add_le (dv piPair - log π) (dv l - v)
  have e : dv piPair = 9602690/2^23 + 9337372/2^48 := by unfold dv; rw [rh, rl]
  rw [e] at n'
  norm_num [-abs_nonneg] at *; linarith

/-- The high word of a pair that is at least 1. -/
theorem one_le {h : W} {l : ℝ} (fh : finite h) (h0 : 0 < real h) (hl : l ≤ 1/2^24*real h) (sum : 1 ≤ real h + l) :
    1 ≤ real h := by
  have fin : h.toNat % 2^31 < 0x7f800000 := by unfold finite at fh; rwa [F_sign, F_inf] at fh
  rcases Nat.lt_or_ge (h.toNat % 2^31) 0x3f800000 with c | c
  · have b := (abs_between (x := h) (i := 0) (j := 0x3f7fffff) (by omega) (by omega)).2
    rw [show Grid.value F.n 0x3f7fffff = 2^149 - 2^125 by decide +kernel, abs_of_pos h0] at b
    push_cast at b; linarith
  · have b := (abs_between (x := h) (i := 0x3f800000) (j := 0x7f7fffff) (by omega) (by omega)).1
    rw [show Grid.value F.n 0x3f800000 = 2^149 by decide +kernel, abs_of_pos h0] at b
    push_cast at b; linarith

/-- **The double word below `2^57`.** -/
theorem near_real {a : W} (ha : a.toNat < 0x7f800000) (fa : finite a) (lo : 1/2^13 ≤ real a) (hi : real a < 2^57) :
    Ok (total a) ∧ |dv (total a) - T (real a)| ≤ (28*T (real a) + 30)/2^49 := by
  obtain ⟨od, nd⟩ := den_real fa lo hi.le
  have small : a.toNat < 0x5c000000 := by
    by_contra n
    have b := (abs_between (x := a) (i := 0x5c000000) (j := 0x7f7fffff) (by omega) (by omega)).1
    rw [show Grid.value F.n 0x5c000000 = 2^206 by decide +kernel, abs_of_pos (lt_of_lt_of_le (by positivity) lo)] at b
    push_cast at b; norm_num at b hi; linarith
  rw [total_near small]
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + real a^2 := ⟨_, rfl⟩
  have eT : T (real a) = log π + log D := by unfold T; rw [hD]
  rw [← hD] at nd
  rw [eT]
  have D1 : 1 ≤ D := by rw [hD]; have := sq_nonneg (real a); linarith
  have D2 : D ≤ 2^115 := by
    have : real a^2 ≤ (2^57)^2 := by gcongr
    rw [hD]; linarith
  have l0 : 0 ≤ log D := log_nonneg D1
  have l1 : log D ≤ 80 := by
    have := log_le_log (by linarith) D2
    rw [log_pow] at this
    have := Real.log_two_lt_d9
    push_cast at *; linarith
  have pi1 : 11447/10000 ≤ log π := by
    have p := (abs_le.mp LogNormPdf.log_pi_near).1
    unfold LogNormPdf.logPi at p; push_cast at p; linarith
  generalize den a = y at *
  have n := abs_le.mp nd
  have os := od.small
  have h0 : 0 < real y.hi := by
    by_contra m
    have m := not_lt.mp m
    rw [abs_of_nonpos m] at os
    have := (abs_le.mp os).2
    have e : dv y = real y.hi + real y.lo := rfl
    linarith
  rw [abs_of_pos h0] at os
  have os := abs_le.mp os
  have e : dv y = real y.hi + real y.lo := rfl
  have h1 : 1 ≤ real y.hi := by
    have D26 : 1 + 1/2^26 ≤ D := by
      have : (1/2^13)^2 ≤ real a^2 := by gcongr
      rw [hD]; linarith
    exact one_le od.hi h0 os.2 (by rw [← e]; linarith)
  have c := Log.log_close (B := D*(999/1000)) (by linarith) (show D*(999/1000) ≤ dv y by linarith)
    (show D*(999/1000) ≤ D by linarith) nd
  have c : |log (dv y) - log D| ≤ 403/100/2^49 := by
    refine c.trans (le_of_eq_of_le (b := 201/100/2^48/(999/1000)) ?_ (by norm_num))
    have : D ≠ 0 := by linarith
    field_simp
  obtain ⟨x, m, code, m23, e127, pw, val⟩ := split_code od.hi h1
  have E := exponent_le (e := x) (Y := D*(1+1/2^22)) (by linarith)
  have ly : log (D*(1+1/2^22)) ≤ log D + 1/2^22 := by
    rw [Real.log_mul (by linarith) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1+1/2^22 by norm_num)
    linarith
  by_cases first : x = 0 ∧ m < 2^16
  · obtain ⟨rfl, m16⟩ := first
    obtain ⟨g1, g2, g3, g4⟩ := log_first od (by rw [code]) m16
    have t := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log D)
    rw [sub_add_sub_cancel] at t
    obtain ⟨o, d⟩ := add_pi (v := log D) (η := 25/2^49) g1 g2 (by have := abs_nonneg (real (asif_log_df y 0#32).hi); linarith)
      l0 (l1.trans (by norm_num)) (by norm_num [-abs_nonneg] at *; linarith) (by norm_num)
    refine ⟨o, d.trans ?_⟩
    norm_num [-abs_nonneg] at *; linarith
  have away : x + 0 = 0 → 2^16 ≤ m := by intro z; by_contra w; exact first ⟨by omega, by omega⟩
  have large : 1/2^8 ≤ log (dv y) + (0:ℕ)*log 2 := by
    rw [Nat.cast_zero, zero_mul, add_zero]
    have big : 1 + 1/2^7 ≤ real y.hi := by
      by_cases z : x = 0
      · have : (2^16:ℝ) ≤ m := by exact_mod_cast away z
        rw [val, z, pow_zero, mul_one]; linarith
      · have : (2:ℝ)^1 ≤ 2^x := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    have b2 : 1 + 1/2^7 - 1/2^12 ≤ dv y := by linarith
    have := Real.one_sub_inv_le_log_of_pos (show 0 < dv y by linarith)
    have inv : (dv y)⁻¹ ≤ (1 + 1/2^7 - 1/2^12)⁻¹ := inv_anti₀ (by norm_num) b2
    linarith
  by_cases x100 : x ≤ 100
  · obtain ⟨ok, l⟩ := AsIfReal.Asinh.log_real (k := 0) od code m23 (.inl x100) (by omega) away large
    rw [Nat.cast_zero, zero_mul, add_zero, add_zero, show BitVec.ofNat 32 0 = 0#32 from rfl] at l
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl] at ok
    have t := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log D)
    rw [sub_add_sub_cancel] at t
    obtain ⟨o, d⟩ := add_pi (v := log D) (η := (15*(x+2) + 16)/2^49 + 403/100/2^49) ok.hi ok.lo
      (ok.small.trans (by norm_num)) l0 (l1.trans (by norm_num)) (by linarith) (by linarith)
    refine ⟨o, d.trans ?_⟩
    linarith
  · obtain ⟨ok, l⟩ := log_wide (k := 0) od code m23 e127 (low_big od code m23 (by omega) e127) (by omega) away large
    rw [Nat.cast_zero, zero_mul, add_zero, add_zero, show BitVec.ofNat 32 0 = 0#32 from rfl] at l
    rw [show BitVec.ofNat 32 0 = 0#32 from rfl] at ok
    have t := abs_add_le (dv (asif_log_df y 0#32) - log (dv y)) (log (dv y) - log D)
    rw [sub_add_sub_cancel] at t
    have x101 : (101:ℝ) ≤ x := by exact_mod_cast (show 101 ≤ x by omega)
    obtain ⟨o, d⟩ := add_pi (v := log D) (η := (15*(x+2) + 21)/2^49 + 403/100/2^49) ok.hi ok.lo
      (ok.small.trans (by norm_num)) l0 (l1.trans (by norm_num)) (by linarith) (by linarith)
    refine ⟨o, d.trans ?_⟩
    linarith

/-- `log (1+x^2)` for a large `x`. -/
theorem split_large {x : ℝ} (x0 : 0 < x) : 0 ≤ T x - (log π + 2*log x) ∧ T x - (log π + 2*log x) ≤ 1/x^2 := by
  have x2 : 0 < x^2 := by positivity
  have e : T x - (log π + 2*log x) = log (1+1/x^2) := by
    unfold T
    rw [show 1+x^2 = x^2*(1+1/x^2) by field_simp; ring, log_mul x2.ne' (by positivity), log_pow]
    push_cast; ring
  rw [e]
  refine ⟨log_nonneg (by have : 0 ≤ 1/x^2 := by positivity
                         linarith), ?_⟩
  have := Real.log_le_sub_one_of_pos (show 0 < 1+1/x^2 by positivity)
  linarith

/-- **The double word from `2^57` on.** -/
theorem far_real {a : W} (ha : a.toNat < 0x7f800000) (fa : finite a) (lo : 2^57 ≤ real a) :
    Ok (total a) ∧ |dv (total a) - T (real a)| ≤ (28*T (real a) + 70)/2^49 := by
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo
  have big : 0x5c000000 ≤ a.toNat := by
    by_contra n
    have b := (abs_between (x := a) (i := 0) (j := 0x5bffffff) (by omega) (by omega)).2
    rw [show Grid.value F.n 0x5bffffff = 2^206 - 2^182 by decide +kernel, abs_of_pos A0] at b
    have b := lo.trans b
    push_cast at b; norm_num at b
  rw [total_far big]
  obtain ⟨o, v⟩ := word_pair fa
  obtain ⟨x, m, code, m23, e127, pw, val⟩ := split_code fa (le_trans (by norm_num) lo)
  have E := exponent_le (e := x) (Y := real a) pw
  have l1 : 39 ≤ log (real a) := by
    have := log_le_log (by positivity) lo
    rw [log_pow] at this
    have := Real.log_two_gt_d9
    push_cast at *; linarith
  have l2 : log (real a) ≤ 89 := by
    have t : real a ≤ 2^128 := by
      have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
      have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
      have p : (2:ℝ)^x ≤ 2^127 := pow_le_pow_right₀ (by norm_num) e127
      rw [val]
      calc (1 + (m:ℝ)/2^23)*2^x ≤ 2*2^127 := by gcongr; linarith
        _ = _ := by norm_num
    have := log_le_log A0 t
    rw [log_pow] at this
    have := Real.log_two_lt_d9
    push_cast at *; linarith
  have x57 : 57 ≤ x := by
    by_contra n
    have m1 : (m:ℝ) < 2^23 := by exact_mod_cast m23
    have : (m:ℝ)/2^23 < 1 := by rw [div_lt_one (by positivity)]; exact m1
    have p : (2:ℝ)^x ≤ 2^56 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1 + (m:ℝ)/2^23)*2^x < 2*2^56 := by
      calc (1 + (m:ℝ)/2^23)*2^x < 2*2^x := by gcongr; linarith
        _ ≤ _ := by gcongr
    rw [← val] at this
    linarith
  obtain ⟨ok, l⟩ := AsIfReal.Asinh.log_real (k := 0) o code m23 (.inr ⟨rfl, e127⟩) (by omega) (by omega) (by
    rw [Nat.cast_zero, zero_mul, add_zero, v]; linarith)
  rw [Nat.cast_zero, zero_mul, add_zero, add_zero, v, show BitVec.ofNat 32 0 = 0#32 from rfl] at l
  rw [show BitVec.ofNat 32 0 = 0#32 from rfl] at ok
  generalize asif_log_df ⟨a, 0#32⟩ 0#32 = r at *
  have r1 := ok.small
  have xR : (x:ℝ) ≤ 127 := by exact_mod_cast e127
  have eb : (15*((x:ℝ)+2) + 16)/2^49 ≤ 1/2^37 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have rn := abs_near (l.trans eb)
  rw [abs_of_nonneg (show 0 ≤ log (real a) by linarith)] at rn
  have rh : |real r.hi| ≤ 90 := by
    have := abs_near (x := real r.hi) (y := dv r) (d := |real r.lo|) (by
      rw [show real r.hi - dv r = -real r.lo by unfold dv; ring, abs_neg])
    linarith
  obtain ⟨f1, d1⟩ := twice_real ok.hi (rh.trans (by norm_num))
  obtain ⟨f2, d2⟩ := twice_real ok.lo (r1.trans (by norm_num [-abs_nonneg] at *; linarith))
  have tv : dv (twice r) = 2*dv r := by unfold dv twice; dsimp only; rw [d1, d2]; ring
  obtain ⟨o, d⟩ := add_pi (l := twice r) (v := 2*log (real a)) (η := 2*((15*(x+2) + 16)/2^49)) f1 f2 (by
      unfold twice; dsimp only; rw [d1, d2, abs_mul, abs_mul, abs_two]; norm_num [-abs_nonneg] at *; linarith)
    (by linarith) (by linarith) (by
      rw [tv, ← mul_sub, abs_mul, abs_two]; linarith) (by linarith)
  refine ⟨o, ?_⟩
  obtain ⟨s1, s2⟩ := split_large A0
  have s2 : T (real a) - (log π + 2*log (real a)) ≤ 1/2^60 := by
    refine s2.trans ?_
    have : (2^57:ℝ)^2 ≤ real a^2 := by gcongr
    exact one_div_le_one_div_of_le (by positivity) (le_trans (by norm_num) this)
  have t := abs_sub_le (dv (asif_df_add piPair (twice r))) (log π + 2*log (real a)) (T (real a))
  rw [abs_sub_comm (log π + 2*log (real a)), abs_of_nonneg s1] at t
  have pi1 : 11447/10000 ≤ log π := by
    have p := (abs_le.mp LogNormPdf.log_pi_near).1
    unfold LogNormPdf.logPi at p; push_cast at p; linarith
  norm_num [-abs_nonneg] at *; linarith

/-! ### Results from 32 on -/

/-- The start of a shifted walk: `c^2*π = c0^2*4^k`, nearly. -/
theorem shift_start {c c0 k : ℕ} (c1 : 0 < c0)
    (h1 : 314159265358979323846*c^2*2^61 ≤ 10^20*(c0^2*4^k)*(2^61+1))
    (h2 : 10^20*(c0^2*4^k)*(2^61-1) ≤ 314159265358979323846*c^2*2^61) :
    |log c + log π/2 - (log c0 + k*log 2)| ≤ 1/2^60 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = c0^2*4^k := ⟨_, rfl⟩
  have B0 : 0 < B := by have : (0:ℝ) < c0 := by exact_mod_cast c1
                        rw [hB]; positivity
  have h1 : (314159265358979323846:ℝ)*c^2*2^61 ≤ 10^20*B*(2^61+1) := by rw [hB]; exact_mod_cast h1
  have h2 : (10:ℝ)^20*B*(2^61-1) ≤ 314159265358979323846*c^2*2^61 := by
    have e : (((2^61-1 : ℕ)) : ℝ) = 2^61-1 := by norm_num
    rw [hB, ← e]; exact_mod_cast h2
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have c2 : (c:ℝ)^2 ≤ B := by linarith
  have c0' : 0 ≤ (c:ℝ)^2 := sq_nonneg _
  have cp : (0:ℝ) < c^2 := by
    refine lt_of_le_of_ne c0' fun z => ?_
    rw [← z] at h2; norm_num at h2; linarith
  have cc : (0:ℝ) < c := by
    refine lt_of_le_of_ne (Nat.cast_nonneg c) fun z => ?_
    rw [← z] at cp; norm_num at cp
  have near : |π*c^2 - B| ≤ B/2^60*(3/4) := by
    have a1 : 3.14159265358979323846*(c:ℝ)^2 ≤ π*c^2 := by gcongr
    have a2 : π*(c:ℝ)^2 ≤ 3.14159265358979323847*c^2 := by gcongr
    rw [abs_le]
    norm_num at *
    constructor <;> linarith
  have l := Log.log_close (B := B*(999/1000)) (by linarith) (by have := (abs_le.mp near).1; linarith)
    (show B*(999/1000) ≤ B by linarith) near
  have l : |log (π*c^2) - log B| ≤ 1/2^60 := by
    refine l.trans (le_of_eq_of_le (b := 1/2^60*(3/4)/(999/1000)) ?_ (by norm_num))
    have := B0.ne'
    field_simp
  have c1' : (c0:ℝ) ≠ 0 := by have : 0 < (c0:ℝ) := by exact_mod_cast c1
                              exact this.ne'
  rw [log_mul Real.pi_ne_zero cp.ne', log_pow, hB, log_mul (by positivity) (by positivity), log_pow, log_pow,
    show (4:ℝ) = 2^2 by norm_num, log_pow] at l
  push_cast at l
  rw [show log c + log π/2 - (log c0 + k*log 2) = (log π + 2*log c - (2*log c0 + k*(2*log 2)))/2 by ring, abs_div, abs_two]
  have := abs_nonneg (log π + 2*log (c:ℝ) - (2*log c0 + k*(2*log 2)))
  linarith

/-- The walk `u` is the walk `v`, shifted by half the logarithm of `π`. -/
theorem shifted_of {u v : Walk} {i k : ℕ} (hi : i < 14) (fit : v.fits (Logf.upPowers.getD · ⟨0, 0⟩) i = true)
    (same : u.factors = v.factors ∧ u.step = v.step ∧ u.low = v.low) (e : v.e = u.e + k)
    (sz : u.low ≤ u.c ∧ u.c < 2*u.low ∧ 0 < v.c)
    (h1 : 314159265358979323846*u.c^2*2^61 ≤ 10^20*(v.c^2*4^k)*(2^61+1))
    (h2 : 10^20*(v.c^2*4^k)*(2^61-1) ≤ 314159265358979323846*u.c^2*2^61) :
    Shifted (Logf.upPowers.getD · ⟨0, 0⟩) i u v (1/2^31) (log π/2) := by
  have f := walk_fits fit
  refine ⟨f, same.1, same.2.1, same.2.2, sz.1, sz.2.1, ?_⟩
  have s := (state_near f (s := 1/2^31) (fun n hn => Logf.up_powers (by omega)) 0).2.2
  change |log v.c + (v.e - 62)*log 2 - _| ≤ _ at s
  have t := shift_start sz.2.2 h1 h2
  rw [e] at s
  rw [Nat.cast_zero, zero_mul, add_zero, zero_add] at s
  push_cast at s
  have := abs_add_le (log u.c + log π/2 - (log v.c + k*log 2)) (log v.c + ((u.e:ℝ) + k - 62)*log 2 - (2^(i+24) + 2^i)*(1/2^31))
  rw [show log u.c + log π/2 - (log v.c + k*log 2) + (log v.c + ((u.e:ℝ) + k - 62)*log 2 - (2^(i+24) + 2^i)*(1/2^31)) =
    log u.c + ((u.e:ℝ) - 62)*log 2 - ((2^(i+24) + 2^i)*(1/2^31) - log π/2) by ring] at this
  linarith

theorem walk5_ok : Shifted (Logf.upPowers.getD · ⟨0, 0⟩) 11 walk5 Logf.up4 (1/2^31) (log π/2) :=
  shifted_of (k := 1) (by decide) (by decide +kernel) ⟨rfl, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem walk6_ok : Shifted (Logf.upPowers.getD · ⟨0, 0⟩) 12 walk6 Logf.up5 (1/2^31) (log π/2) :=
  shifted_of (k := 1) (by decide) (by decide +kernel) ⟨rfl, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
theorem walk7_ok : Shifted (Logf.upPowers.getD · ⟨0, 0⟩) 13 walk7 Logf.up6 (1/2^31) (log π/2) :=
  shifted_of (k := 1) (by decide) (by decide +kernel) ⟨rfl, rfl, rfl⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **One binade of results.** The input is in the list of the walk, or it rounds as its double word. -/
theorem walk_one {u v : Walk} {i : ℕ} (i1 : 11 ≤ i) (i2 : i ≤ 13)
    (ok : Shifted (Logf.upPowers.getD · ⟨0, 0⟩) i u v (1/2^31) (log π/2)) (cl : u.clear grain = true) (few : u.blocks ≤ 256)
    {w : W} {s x ε : ℝ} {n : ℕ} {e : ℤ} (hx : x = n*2^(e-23)) (n1 : 2^23 ≤ n) (n2 : n < 2^24) (e1 : 1 ≤ e) (e2 : e ≤ 127)
    (T1 : 2^(i-6) ≤ T x) (T2 : T x ≤ 2^(i-5)) (all : ∀ t : ℕ, (2^24 + 2*(t:ℝ) + 1)/2^(30-i) ≤ T x + 1/2^20 → t < u.blocks*2^15)
    (r : Nearest s w) (near : |s - T x| < ε) (hε : (ε/2 + 1/(2*x^2))*2^60 + 400 ≤ 39800*e + 168700) :
    Nearest (T x) w ∨ ∃ t d : ℕ, d ≤ 1 ∧ (t, n*2^d, e-d) ∈ u.hits := by
  have n0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have x0 : 0 < x := by rw [hx]; positivity
  have ε0 : 0 < ε := (abs_nonneg _).trans_lt near
  have q0 : 0 < 1/(2*x^2) := by positivity
  have eR : (e:ℝ) ≤ 127 := by exact_mod_cast e2
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2^(30-i) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  have P1 : P ≤ 2^19 := by rw [hP]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have g : (ε/2 + 1/(2*x^2))*2^60 ≤ 5223300 := by linarith
  have ε1 : ε ≤ 1/2^36 := by linarith
  have εP : ε*P ≤ 1/2 := by
    calc ε*P ≤ 1/2^36*2^19 := by gcongr
      _ ≤ _ := by norm_num
  have low : 2^24 ≤ T x*P := by
    calc (2:ℝ)^24 = 2^(i-6)*P := by rw [hP, ← pow_add]; congr 1; omega
      _ ≤ _ := by gcongr
  have high : T x*P ≤ 2^25 := by
    calc T x*P ≤ 2^(i-5)*P := by gcongr
      _ = _ := by rw [hP, ← pow_add]; congr 1; omega
  by_cases far : ∀ z : ℤ, z % 2 = 1 → ε*P ≤ |T x*P - z|
  · left
    refine Softsign.nearest_far r near fun j => ?_
    have := AtOver.far_low (h := 30-i) (by omega) (.inr (hP ▸ low)) (hP ▸ high) εP (by rw [← hP]; exact far) j
    rw [← hP] at this
    exact le_of_mul_le_mul_right this P0
  right
  simp only [not_forall, not_le] at far
  obtain ⟨z, odd, hit⟩ := far
  have h := abs_lt.mp hit
  obtain ⟨t, ht, lt⟩ : ∃ t : ℕ, z = 2^24 + 2*(t:ℤ) + 1 ∧ t < 2^23 := by
    have a : 2^24 ≤ z := by
      by_contra c
      have : (z:ℝ) ≤ 2^24 - 1 := by exact_mod_cast (show z ≤ 2^24 - 1 by omega)
      linarith
    have b : z ≤ 2^25 := by
      by_contra c
      have : (2:ℝ)^25 + 1 ≤ z := by exact_mod_cast (show 2^25 + 1 ≤ z by omega)
      linarith
    exact ⟨((z - 2^24)/2).toNat, by omega, by omega⟩
  have cz : (z:ℝ) = 2^24 + 2*t + 1 := by rw [ht]; push_cast; ring
  rw [cz] at h
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (2^24 + 2*(t:ℝ) + 1)/P := ⟨_, rfl⟩
  have mP : 2^24 + 2*(t:ℝ) + 1 = m*P := by rw [hm]; field_simp
  have mT : |T x - m| ≤ ε := by
    rw [mP] at h
    rw [abs_le]
    constructor
    · exact le_of_mul_le_mul_right (by linarith : -ε*P ≤ (T x - m)*P) P0
    · exact le_of_mul_le_mul_right (by linarith : (T x - m)*P ≤ ε*P) P0
  have mT' := abs_le.mp mT
  have tb := all t (by rw [← hP, ← hm]; linarith)
  have pos : (2^24 + 2*(t:ℝ) + 1)*2^i*(1/2^31) = m/2 := by
    have : (2:ℝ)^31 = P*2^i*2 := by rw [hP, ← pow_add, ← pow_succ]; congr 1; omega
    rw [mP, this]; field_simp
  obtain ⟨s1, s2⟩ := split_large x0
  have near' : |log (n*2^(e-23)) - ((2^24 + 2*(t:ℝ) + 1)*2^i*(1/2^31) - log π/2)| ≤ ε/2 + 1/(2*x^2) := by
    rw [pos, ← hx]
    have : 1/x^2 = 2*(1/(2*x^2)) := by field_simp
    rw [this] at s2
    rw [abs_le]
    constructor <;> linarith [mT'.1, mT'.2]
  have grain_real (d : ℕ) (hd : d ≤ 1) : ((grain (e-d) : ℕ) : ℝ) = 39800*((e:ℝ)-d) + 208500 := by
    unfold grain
    have : (((e-d).toNat : ℕ) : ℝ) = (e:ℝ)-d := by
      have : (((e-d).toNat : ℕ) : ℤ) = e-d := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    rw [Nat.cast_add, Nat.cast_mul, this]; push_cast; rfl
  obtain ⟨d, hd, mem⟩ := shifted_lists ok cl (fun n hn => Logf.up_powers (by omega)) few tb n1 n2 near'
    (by linarith) (fun d hd => by
      have dR : (d:ℝ) ≤ 1 := by exact_mod_cast hd
      have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
      refine ⟨?_, ?_⟩
      · have : ((grain (e-d) : ℕ) : ℝ) ≤ ((2^23 : ℕ) : ℝ) := by
          rw [grain_real d hd]; push_cast; linarith
        exact_mod_cast this
      · rw [grain_real d hd, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
        linarith)
  exact ⟨t, d, hd, mem⟩

/-- A hit that belongs to an input is one of the checked inputs. -/
theorem hit_sound {t n d : ℕ} {e : ℤ} (n1 : 2^23 ≤ n) (n2 : n < 2^24) (e2 : e ≤ 127) (hd : d ≤ 1)
    (h : hitOk (t, n*2^d, e-d) = true) : pointOk (codeOf (e+127).toNat n) = true := by
  have place {e : ℤ} (e2 : e ≤ 127) (h : placeOk n e = true) : pointOk (codeOf (e+127).toNat n) = true := by
    unfold placeOk at h
    rw [AsIf.Sweep.forceNat_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.resolve_left (by omega)
  unfold hitOk at h
  dsimp only at h
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · rw [pow_zero, Nat.mul_one, Nat.blt_eq.mpr n2, cond_t, Nat.cast_zero, Int.sub_zero] at h
    exact place e2 h
  · have big : Nat.blt (n*2^1) (2^24) = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    have even : Nat.beq (n*2^1%2) 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega
    rw [big, cond_f, even, Bool.false_or, show n*2^1/2 = n by omega, Nat.cast_one, Int.sub_add_cancel] at h
    exact place e2 h

/-! ### The checked inputs -/

theorem inside_nearest {P : ℕ} {w : W} {v : ℝ} (h : inside w.toNat P = true) (near : |(P:ℝ)/2^100 - v| ≤ 1/2^80) :
    Nearest v w := by
  simp only [inside, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h3 : (mid (w.toNat-1) : ℝ) + 2^72 < P*2^50 := by exact_mod_cast h3
  have h4 : (P:ℝ)*2^50 + 2^72 < mid w.toNat := by exact_mod_cast h4
  have n := abs_le.mp near
  refine LogNormPdf.nearest_of_cuts h1 h2.le ?_ ?_ <;> unfold cut
  · rw [div_lt_iff₀ (by positivity)]; linarith [n.1, n.2]
  · rw [lt_div_iff₀ (by positivity)]; linarith [n.1, n.2]

theorem exact_code {c : ℕ} (ok : exactAtOk c = true) (h : c < 0x7f800000) :
    |((exactAt c : ℕ) : ℝ)/2^100 - T (place (c/2^23) (2^23 + c%2^23 : ℕ))| ≤ 1/2^80 :=
  (exact_near ok (by omega)).trans (by norm_num)

/-! ### All inputs -/

/-- **An input that is not in the table** rounds as its double word. -/
theorem main_nearest {a : W} (lo : 0x39000000 ≤ a.toNat) (hi : a.toNat < 0x7f800000) (new : known a.toNat = false) :
    Nearest (T (real a)) (sum a) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  obtain ⟨b, hb⟩ : ∃ b, b = a.toNat/2^23 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + a.toNat%2^23 := ⟨_, rfl⟩
  have rc : real a = place b m := (Atan.real_code hb hm (by omega) (by omega)).2
  have code : codeOf b m = a.toNat := by unfold codeOf; omega
  have b1 : 114 ≤ b := by omega
  have b2 : b ≤ 254 := by omega
  have m1 : 2^23 ≤ m := by omega
  have m2 : m < 2^24 := by omega
  -- A checked input.
  have point (h : pointOk (codeOf b m) = true) : Nearest (T (real a)) (sum a) := by
    rw [code] at h
    unfold AsIf.LogCauchy.pointOk at h
    rw [new, Bool.false_or] at h
    obtain ⟨ok, ins⟩ := runOk_sound h
    rw [show BitVec.ofNat 32 a.toNat = a from BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; omega)] at ins
    have := inside_nearest ins (exact_code ok hi)
    rwa [← hb, ← hm, ← rc] at this
  have m1' : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2' : (m:ℝ) < 2^24 := by exact_mod_cast m2
  have lo' : 1/2^13 ≤ real a := by
    rw [rc]; unfold place
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2:ℝ)^114 ≤ 2^b := pow_le_pow_right₀ (by norm_num) b1
    calc (1:ℝ)*2^150 = 2^23*2^114*2^13 := by norm_num
      _ ≤ (m:ℝ)*2^b*2^13 := by gcongr
  have T0 : 0 < T (real a) := by
    have p := (abs_le.mp LogNormPdf.log_pi_near).1
    have : 0 ≤ log (1 + real a^2) := log_nonneg (by have := sq_nonneg (real a); linarith)
    unfold T; unfold LogNormPdf.logPi at p; push_cast at p; linarith
  have up {ε : ℝ} (e : ε ≤ 1/2^30) (d : |dv (total a) - T (real a)| ≤ ε) (pos : 1 ≤ T (real a)) : 0 < dv (total a) := by
    have := (abs_le.mp d).1; linarith
  have T1 : 1 ≤ T (real a) := by
    have p := (abs_le.mp LogNormPdf.log_pi_near).1
    have : 0 ≤ log (1 + real a^2) := log_nonneg (by have := sq_nonneg (real a); linarith)
    unfold T; unfold LogNormPdf.logPi at p; push_cast at p; linarith
  -- The input below `2^128`.
  have x128 : real a < 2^128 := by
    rw [rc]; unfold place
    rw [div_lt_iff₀ (by positivity)]
    have : (2:ℝ)^b ≤ 2^254 := pow_le_pow_right₀ (by norm_num) b2
    calc (m:ℝ)*2^b ≤ m*2^254 := by gcongr
      _ < 2^24*2^254 := by gcongr
      _ = _ := by norm_num
  have A0 : 0 < real a := lt_of_lt_of_le (by positivity) lo'
  obtain ⟨s1, s2⟩ := split_large A0
  have logpi : 11447/10000 ≤ log π ∧ log π ≤ 114473/100000 := by
    have p := abs_le.mp LogNormPdf.log_pi_near
    unfold LogNormPdf.logPi at p; push_cast at p
    constructor <;> norm_num at * <;> linarith [p.1, p.2]
  by_cases small : b < 150 ∧ m < last b
  · obtain ⟨u, -, rfl, h1, h2, ok, cl, sk⟩ := run_of b1 small.1 m1 small.2
    rcases sk with sk | sk
    · have x57 : real a < 2^57 := by
        rw [rc]; unfold place
        rw [div_lt_iff₀ (by positivity)]
        have : (2:ℝ)^u.b ≤ 2^149 := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (m:ℝ)*2^u.b ≤ m*2^149 := by gcongr
          _ < 2^24*2^149 := by gcongr
          _ ≤ _ := by norm_num
      obtain ⟨o, d⟩ := near_real hi fa lo' x57
      have T2 : T (real a) ≤ 200 := by
        have l : log (real a) ≤ log (2^57) := log_le_log A0 x57.le
        rw [log_pow] at l
        have := Real.log_two_lt_d9
        have q : 1/real a^2 ≤ 2^26 := by
          rw [div_le_iff₀ (by positivity)]
          calc (1:ℝ) = 2^26*(1/2^13)^2 := by norm_num
            _ ≤ _ := by gcongr
        by_cases big : 1 ≤ real a
        · have q : 1/real a^2 ≤ 1 := by
            rw [div_le_iff₀ (by positivity), one_mul]; exact one_le_pow₀ big
          push_cast at l; linarith
        · have : log (1 + real a^2) ≤ log 2 := by
            refine log_le_log (by positivity) ?_
            have : real a^2 ≤ 1 := pow_le_one₀ A0.le (not_le.mp big).le
            linarith
          unfold T; linarith [logpi.2]
      have pos := up (ε := 1/2^30) le_rfl (d.trans (by linarith)) T1
      have n := AtOver.nearest_pair o.hi o.lo pos
      rw [rc] at d ⊢
      exact round_run ok cl h1 h2 sk n d
    · exact point sk
  -- The large inputs.
  have b149 : 149 ≤ b := by
    by_contra n
    refine small ⟨by omega, ?_⟩
    unfold last
    rw [show Nat.beq b 149 = false by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; omega, cond_f]; exact m2
  obtain ⟨tk, t32, t1, t2⟩ := turn_ok
  have turnT : 32 ≤ T (place 149 (turn : ℕ)) := by
    have e := (abs_le.mp (exact_near tk (by norm_num))).2
    rw [tables_ok.1] at t32
    have t32 : (32:ℝ)*2^100 + 2^23 ≤ (exact 149 turn : ℕ) := by exact_mod_cast t32
    have : (32:ℝ) + 2^23/2^100 ≤ ((exact 149 turn : ℕ) : ℝ)/2^100 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  have geo : place 149 (turn : ℕ) ≤ real a := by
    rw [rc]
    unfold place
    rcases (show b = 149 ∨ 150 ≤ b by omega) with rfl | h
    · have : turn ≤ m := by
        by_contra n
        refine small ⟨by omega, ?_⟩
        unfold last; rw [show Nat.beq 149 149 = true from rfl, cond_t]; omega
      have : (turn:ℝ) ≤ m := by exact_mod_cast this
      gcongr
    · have a1 : (turn:ℝ) ≤ 2^24 := by exact_mod_cast t2.le
      have a2 : (2:ℝ)^150 ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
      have : (turn:ℝ)*2^149 ≤ m*2^b := by
        calc (turn:ℝ)*2^149 ≤ 2^24*2^149 := by gcongr
          _ = 2^23*2^150 := by norm_num
          _ ≤ _ := by gcongr
      gcongr
  have T32 : 32 ≤ T (real a) := by
    refine turnT.trans ?_
    have : 0 ≤ place 149 (turn : ℕ) := by unfold place; positivity
    unfold T; gcongr
  have x22 : 2^22 ≤ real a := by
    rw [rc]; unfold place
    rw [le_div_iff₀ (by positivity)]
    have : (2:ℝ)^149 ≤ 2^b := pow_le_pow_right₀ (by norm_num) b149
    calc (2:ℝ)^22*2^150 = 2^23*2^149 := by norm_num
      _ ≤ _ := by gcongr
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = (b:ℤ) - 127 := ⟨_, rfl⟩
  have e22i : 22 ≤ e := by
    have : (149:ℤ) ≤ b := by exact_mod_cast b149
    rw [he]; linarith
  have hx : real a = m*2^(e-23) := by
    rw [rc]; unfold place
    rw [mul_div_assoc, he, show (b:ℤ) - 127 - 23 = b - 150 by ring, zpow_sub₀ (by norm_num)]
    rw [zpow_natCast, zpow_ofNat]
  have back : (e+127).toNat = b := by omega
  have q : 1/(2*real a^2) ≤ 1/2^45 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc (2:ℝ)^45 = 2*(2^22)^2 := by norm_num
      _ ≤ _ := by gcongr
  have q' : 1/real a^2 = 2*(1/(2*real a^2)) := by field_simp
  have two := Real.log_two_lt_d9
  have logx : log (real a) ≤ ((e:ℝ)+1)*log 2 := by
    have : real a ≤ 2^(e+1) := by
      rw [hx, show (2:ℝ)^(e+1) = 2^24*2^(e-23) by
        rw [show e+1 = 24 + (e-23) by ring, zpow_add₀ (by norm_num), zpow_ofNat]]
      gcongr
    have := log_le_log A0 this
    rw [log_zpow] at this
    push_cast at this; exact this
  have e22 : (22:ℝ) ≤ e := by exact_mod_cast e22i
  have e127 : (e:ℝ) ≤ 127 := by exact_mod_cast (show e ≤ 127 by omega)
  have logx' : log (real a) ≤ ((e:ℝ)+1)*0.6931471808 := logx.trans (by gcongr)
  have Tup : T (real a) ≤ 253104/100000 + 1386295/1000000*e := by
    linarith [logpi.2]
  -- The error of the double word.
  obtain ⟨o, ε, d, small'⟩ : Ok (total a) ∧ ∃ ε, |dv (total a) - T (real a)| < ε ∧
      (ε/2 + 1/(2*real a^2))*2^60 + 400 ≤ 39800*e + 168700 := by
    rcases lt_or_ge (real a) (2^57) with h | h
    · obtain ⟨o, d⟩ := near_real hi fa lo' h
      exact ⟨o, (28*T (real a) + 31)/2^49, d.trans_lt (by gcongr; norm_num), by linarith⟩
    · obtain ⟨o, d⟩ := far_real hi fa h
      exact ⟨o, (28*T (real a) + 71)/2^49, d.trans_lt (by gcongr; norm_num), by
        have q : 1/(2*real a^2) ≤ 1/2^60 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          calc (2:ℝ)^60 ≤ 2*(2^57)^2 := by norm_num
            _ ≤ _ := by gcongr
        linarith⟩
  have ε30 : ε ≤ 1/2^30 := by
    have : 0 < 1/(2*real a^2) := by positivity
    linarith
  have n := AtOver.nearest_pair o.hi o.lo (up ε30 d.le T1)
  have finish {u : Walk} (hits : u.hits.all hitOk = true)
      (h : Nearest (T (real a)) (sum a) ∨ ∃ t d : ℕ, d ≤ 1 ∧ (t, m*2^d, e-d) ∈ u.hits) : Nearest (T (real a)) (sum a) := by
    rcases h with h | ⟨t, k, hk, mem⟩
    · exact h
    · have := hit_sound m1 m2 (by omega) hk (List.all_eq_true.mp hits _ mem)
      rw [back] at this
      exact point this
  have full {i : ℕ} {t N : ℕ} (hN : N = 256) (i1 : 11 ≤ i) (i2 : i ≤ 13) (T2 : T (real a) < 2^(i-5))
      (h : (2^24 + 2*(t:ℝ) + 1)/2^(30-i) ≤ T (real a) + 1/2^20) : t < N*2^15 := by
    have p : (0:ℝ) < 2^(30-i) := by positivity
    have p1 : (2:ℝ)^(30-i) ≤ 2^19 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_le_iff₀ p, add_mul] at h
    have a1 : T (real a)*2^(30-i) < 2^25 := by
      calc T (real a)*2^(30-i) < 2^(i-5)*2^(30-i) := by gcongr
        _ = _ := by rw [← pow_add, show i-5+(30-i) = 25 by omega]
    have a2 : (1:ℝ)/2^20*2^(30-i) ≤ 1/2^20*2^19 := by gcongr
    have : (t:ℝ) < 2^23 := by linarith
    have : t < 2^23 := by exact_mod_cast this
    omega
  rcases lt_or_ge (T (real a)) 64 with h64 | h64
  · exact finish hits5_ok (walk_one le_rfl (by norm_num) walk5_ok walk5_clear (by decide +kernel) hx m1 m2 (le_trans (by norm_num) e22i) (by omega)
      (by norm_num; exact T32) (by norm_num; exact h64.le)
      (fun t => full (i := 11) (by decide +kernel) le_rfl (by norm_num) (by norm_num; exact h64)) n d small')
  rcases lt_or_ge (T (real a)) 128 with h128 | h128
  · exact finish hits6_ok (walk_one (by norm_num) (by norm_num) walk6_ok walk6_clear (by decide +kernel) hx m1 m2 (le_trans (by norm_num) e22i)
      (by omega) (by norm_num; exact h64) (by norm_num; exact h128.le)
      (fun t => full (i := 12) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num; exact h128)) n d small')
  · refine finish hits7_ok (walk_one (by norm_num) le_rfl walk7_ok walk7_clear (by decide +kernel) hx m1 m2 (le_trans (by norm_num) e22i)
      (by omega) (by norm_num; exact h128) (by norm_num at *; linarith) (fun t h => ?_) n d small')
    have l : log (real a) ≤ log (2^128) := log_le_log A0 x128.le
    rw [log_pow] at l
    have T3 : T (real a) ≤ 17860/100 := by push_cast at l; linarith [logpi.2]
    rw [show walk7.blocks = 102 by decide +kernel]
    rw [div_le_iff₀ (by positivity)] at h
    have : (t:ℝ) < 102*2^15 := by linarith
    exact_mod_cast this

theorem T_mag (x : W) : T (real (AsIf.Atan.mag x)) = T (real x) := by
  unfold T
  rw [LogNormPdf.square_real, LogNormPdf.square_real, AsIf.Atan.mag_toNat, Nat.mod_mod]

theorem tiny_nearest {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (T (real x)) 0x3f928682#32 := by
  have b := (abs_between (x := x) (i := 0) (j := 0x39000000) (by omega) (by omega)).2
  rw [show Grid.value F.n 0x39000000 = 2^136 by decide +kernel] at b
  have s : real x^2 ≤ 1/2^26 := by
    rw [← sq_abs]
    calc |real x|^2 ≤ (((2^136 : ℕ) : ℝ)/2^149)^2 := by gcongr
      _ = _ := by norm_num
  have s0 := sq_nonneg (real x)
  have l0 : 0 ≤ log (1 + real x^2) := log_nonneg (by linarith)
  have l1 : log (1 + real x^2) ≤ 1/2^26 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + real x^2 by linarith)
    linarith
  obtain ⟨h1, h2⟩ := tiny_ok
  have h1 : (mid (0x3f928682-1) : ℝ) + 2^72 < logPi*2^50 := by exact_mod_cast h1
  have h2 : ((logPi : ℕ) + 2^74 : ℝ)*2^50 + 2^72 < mid 0x3f928682 := by exact_mod_cast h2
  have p := abs_le.mp LogNormPdf.log_pi_near
  have lp : ((logPi : ℕ) : ℝ) = ((LogNormPdf.logPi : ℤ) : ℝ) := by
    exact_mod_cast (show ((logPi : ℕ) : ℤ) = LogNormPdf.logPi by decide +kernel)
  rw [lp] at h1 h2
  refine LogNormPdf.nearest_of_cuts (by decide) (by decide) ?_ ?_ <;> unfold cut T
  · rw [div_lt_iff₀ (by positivity)]
    change (mid (0x3f928682-1) : ℝ) < _
    linarith [p.1, p.2]
  · rw [lt_div_iff₀ (by positivity)]
    change _ < (mid 0x3f928682 : ℝ)
    linarith [p.1, p.2]

theorem table_rounds {l : List W} (hl : l ∈ ASIF_HARD_LOG_CAUCHY_PDF) : Rounds (-T (real (at1 l 0#32))) (at1 l 1#32) := by
  have ok := List.all_eq_true.mp table_ok l hl
  obtain ⟨good, ok⟩ := exactF_sound ok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨⟨⟨ins, neg⟩, lo⟩, hi⟩ := ok
  generalize at1 l 0#32 = x at *
  generalize at1 l 1#32 = y at *
  have mx : (AsIf.Atan.mag x).toNat = x.toNat % 2^31 := AsIf.Atan.mag_toNat x
  have my : (y &&& 0x7fffffff#32).toNat = y.toNat % 2^31 := mag_eq y
  have rc := (Atan.real_code (a := AsIf.Atan.mag x) rfl rfl (by omega) (by omega)).2
  have n := inside_nearest (w := y &&& 0x7fffffff#32) (by rw [my]; exact ins) (exact_code good hi)
  rw [← mx] at n
  change Nearest (T (_*2^_/2^150)) _ at n
  rw [← rc, T_mag] at n
  refine .inr ⟨?_, neg, by rw [neg_neg]; exact n⟩
  have p := (abs_le.mp LogNormPdf.log_pi_near).1
  have : 0 ≤ log (1 + real x^2) := log_nonneg (by have := sq_nonneg (real x); linarith)
  unfold T; unfold LogNormPdf.logPi at p; push_cast at p; linarith

theorem T_pos (x : ℝ) : 0 < T x := by
  have p := (abs_le.mp LogNormPdf.log_pi_near).1
  have : 0 ≤ log (1 + x^2) := log_nonneg (by have := sq_nonneg x; linarith)
  unfold T; unfold LogNormPdf.logPi at p; push_cast at p; linarith

end AsIfReal.LogCauchy

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- **`as_if_log_cauchy_pdff_cr` is correctly rounded** for every finite input. -/
theorem log_cauchy_pdff_correct {x : BitVec 32} (fx : finite x) :
    Rounds (log (1/(π*(1 + real x^2)))) (as_if_log_cauchy_pdff_cr x) := by
  have pos : 0 < 1 + real x^2 := by positivity
  have e : log (1/(π*(1 + real x^2))) = -LogCauchy.T (real x) := by
    unfold LogCauchy.T
    rw [one_div, log_inv, log_mul Real.pi_ne_zero pos.ne']
  rw [e]
  have fin : x.toNat % 2^31 < 0x7f800000 := by unfold finite at fx; rwa [F_sign, F_inf] at fx
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with a | a
  · rw [AsIf.LogCauchy.eq_tiny a]
    exact LogNormPdf.negative (LogCauchy.T_pos _) (LogCauchy.tiny_nearest a)
  rcases AsIf.LogCauchy.eq_next a fin with ⟨l, hl, rfl, h⟩ | ⟨new, h⟩
  · rw [h]; exact LogCauchy.table_rounds hl
  · rw [h, ← LogCauchy.T_mag]
    have m := AsIf.Atan.mag_toNat x
    refine LogNormPdf.negative (LogCauchy.T_pos _) (LogCauchy.main_nearest (by omega) (by omega) ?_)
    rw [Bool.eq_false_iff]
    intro k
    rw [m] at k
    exact new (AsIf.LogCauchy.table_even k)

/-- **The other inputs.** The result for the infinities is minus infinity, and a NaN gives the default NaN. -/
theorem log_cauchy_pdff_special {x : BitVec 32} (h : 0x7f800000 ≤ x.toNat % 2^31) :
    as_if_log_cauchy_pdff_cr x = if x.toNat % 2^31 = 0x7f800000 then 0xff800000#32 else 0x7fc00000#32 := by
  split
  · rename_i e; exact AsIf.LogCauchy.eq_infinity e
  · have h : 0x7f800000 < x.toNat % 2^31 := by omega
    rw [AsIf.LogCauchy.eq_nan h]
    have nan : Fused.read F x.toNat = .nan := by
      unfold Fused.read
      rw [F_sign, F_inf]
      exact ite_eq_left h
    change EFT.Lane.add x x = _
    unfold EFT.Lane.add
    rw [nan]
    rfl

end AsIfReal
