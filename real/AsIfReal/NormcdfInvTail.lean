import AsIfReal.ErfcInvTail
import AsIfReal.NormcdfInvTools
import AsIf.MathCore.NormcdfInvAll

/-! `normcdfinvf`: the product with `√2`, and the branch for the inputs near 0 and 1. -/

namespace AsIfReal
open Real Set
namespace NormcdfInv
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Mills AsIf.ErfInv AsIf.NormcdfInv
open Softsign (dv Ok)
open ErfInv
open Erf (Fit parts_of mul_fit mills mills_pos mills_low tailAt factor_pos)
open Normcdf (root two_pos' two_sq two_low two_high)
open Sincos (splitOf)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

variable {r : DF}

/-! ### The product with `√2` -/

theorem two_near : Fit 1.41422 rootTwo ∧ |dv rootTwo - √2| ≤ 1/2^50 := by
  have r1 : real rootTwo.hi = 11863283/2^23 := by
    unfold real; rw [show val rootTwo.hi = 11863283*2^126 by decide +kernel]; push_cast; norm_num
  have r2 : real rootTwo.lo = 13625210/2^49 := by
    unfold real; rw [show val rootTwo.lo = 13625210*2^100 by decide +kernel]; push_cast; norm_num
  have d : dv rootTwo = 11863283/2^23 + 13625210/2^49 := by unfold dv; rw [r1, r2]
  have lo : dv rootTwo - 1/2^50 ≤ √2 := le_sqrt_of_sq_le (by rw [d]; norm_num)
  have hi : √2 ≤ dv rootTwo + 1/2^50 := sqrt_le_iff.mpr ⟨by rw [d]; norm_num, by rw [d]; norm_num⟩
  refine ⟨⟨by unfold finite; decide +kernel, by unfold finite; decide +kernel, ?_, ?_⟩, by rw [abs_le]; constructor <;> linarith⟩
  · rw [r1, abs_of_pos (by norm_num)]; norm_num
  · rw [r2, abs_of_pos (by norm_num)]; norm_num

/-- **The last product.** The result is near `√2*G` if the pair is near `G`. -/
theorem two_step {A G ε : ℝ} (F : Fit A r) (hA : A ≤ 1.002*G) (near : |dv r - G| ≤ ε) (hε : ε ≤ G/2^9) (G0 : 1/2^30 ≤ G) (G1 : G ≤ 11) :
    Nearest (dv (asif_df_mul rootTwo r)) (fadd (asif_df_mul rootTwo r).hi (asif_df_mul rootTwo r).lo) ∧
      |dv (asif_df_mul rootTwo r) - √2*G| ≤ √2*(ε + 6.4/2^48*G) := by
  obtain ⟨F2, e⟩ := two_near
  have F := F.mono hA
  obtain ⟨F3, E⟩ := mul_fit F2 F (by linarith) (by linarith)
  have t1 := two_low
  have t2 := two_high
  have n := abs_le.mp near
  have ab : |dv r| ≤ 1.002*G := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have a : |(dv rootTwo - √2)*dv r| ≤ 1/2^50*(1.002*G) := by rw [abs_mul]; exact mul_le_mul e ab (abs_nonneg _) (by positivity)
  have b : |√2*(dv r - G)| ≤ √2*ε := by rw [abs_mul, abs_of_pos two_pos']; gcongr
  have c : 1.4142*(6.4/2^48*G) ≤ √2*(6.4/2^48*G) := by gcongr
  have t := abs_add_le (dv (asif_df_mul rootTwo r) - dv rootTwo*dv r) ((dv rootTwo - √2)*dv r)
  have t' := abs_add_le (dv (asif_df_mul rootTwo r) - dv rootTwo*dv r + (dv rootTwo - √2)*dv r) (√2*(dv r - G))
  rw [show dv (asif_df_mul rootTwo r) - dv rootTwo*dv r + (dv rootTwo - √2)*dv r + √2*(dv r - G) =
    dv (asif_df_mul rootTwo r) - √2*G by ring] at t'
  have total : |dv (asif_df_mul rootTwo r) - √2*G| ≤ √2*(ε + 6.4/2^48*G) := by
    rw [mul_add]; norm_num [-abs_mul, -abs_nonneg] at *; linarith
  refine ⟨Erff.sum_nearest F3.hi F3.lo ?_, total⟩
  have low : 1.4142*G ≤ √2*G := by gcongr
  have ε0 := (abs_nonneg _).trans near
  have up : √2*(ε + 6.4/2^48*G) ≤ 1.41422*(G/2^9 + 6.4/2^48*G) := by gcongr
  have := (abs_le.mp total).1
  norm_num [-abs_mul, -abs_nonneg] at *; linarith

/-! ### The side -/

theorem side_factor : Factor NormcdfInv.side root where
  c := .inl rfl
  near := Normcdf.root_near
  pos := Normcdf.root_pos
  two := Normcdf.root_two
  top := .inl rfl
  base := by decide
  mid := by decide

theorem side_eq (x : ℝ) : tailAt NormcdfInv.side.c root x = 1/2*erfc (x/√2) := Normcdf.tail_half x

theorem side_strict : StrictAnti (tailAt NormcdfInv.side.c root) := fun a b h => by
  rw [side_eq, side_eq]
  have : erfc (b/√2) < erfc (a/√2) := erfc_strictAnti (div_lt_div_of_pos_right h two_pos')
  linarith

/-- The value at `√2*G`. -/
theorem side_two (G : ℝ) : tailAt NormcdfInv.side.c root (√2*G) = 1/2*erfc G := by
  rw [side_eq, mul_div_cancel_left₀ _ two_pos'.ne']

/-- A midpoint in the scale of `erfc`. -/
theorem spot_scale {S G E : ℝ} (h : |S - √2*G| ≤ √2*E) : |S/√2 - G| ≤ E := by
  have s := two_pos'
  rw [show S/√2 - G = (S - √2*G)/√2 by field_simp, abs_div, abs_of_pos s, div_le_iff₀ s]
  linarith

/-! ### The tail -/

theorem up_word {n : ℕ} (h1 : 1 ≤ n) : BitVec.ofInt 32 (-(n:ℤ)) + 1#32 = BitVec.ofInt 32 (-((n-1 : ℕ):ℤ)) := by
  rw [show (1#32 : W) = BitVec.ofInt 32 1 from rfl, ← BitVec.ofInt_add]
  congr 1; omega

/-- **The branch for `r ≤ 1/8`**, the distance of the input from 0 or 1. -/
theorem tail_nearest {q : W} (pos : 0 < q.toNat) (le : q.toNat ≤ 0x3e000000) (tab : ∀ w ∈ NormcdfInv.hard, w ≠ q) {G : ℝ}
    (hG : erfc G = 2*real q) : Nearest (√2*G) (fadd (nTail q).hi (nTail q).lo) := by
  obtain ⟨n, n1, en, fm, m1, m2, hq⟩ := split_any pos (by omega)
  have quart : real q ≤ 1/8 := by
    have : real 0x3e000000#32 = 1/8 := by unfold real; rw [show val 0x3e000000#32 = 2^146 by decide +kernel]; norm_num
    rw [← this]
    have k (a : W) (ha : a.toNat < 2^31) : val a = (value F.n a.toNat : ℤ) := by
      rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    unfold real
    rw [k q (by omega), k 0x3e000000#32 (by decide)]
    have := value_le.mpr le
    gcongr
    exact this
  have n0 : 1 ≤ n := by
    by_contra c
    have : n = 0 := by omega
    rw [this, pow_zero, div_one] at hq
    linarith
  have two : 2*real q = real (splitOf q).1/2^(n-1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' n0
    rw [hq, Nat.add_sub_cancel, pow_succ]; field_simp
  have C := tail_code fm m1 m2 (show n-1 < 150 by omega) hG two (by linarith)
  rw [← up_word n0, ← en] at C
  have sound {z : ℕ} {H : ℕ} {k : W → Bool} (h : nTailCode NormcdfInv.hard H z k = true) (e : val q = ((z*2^(149-H) : ℕ) : ℤ)) :=
    nTailCode_sound logs h (show q.toNat < 0x7f800000 by omega) e tab
  unfold nTail at sound ⊢
  dsimp only at C
  generalize tail (splitOf q).1 ((splitOf q).2 + 1#32) = r at *
  obtain ⟨-, ok, G0, G1, alt⟩ := C
  have Gp : 0 < G := by linarith
  have f1 := factor_pos
  have half : 2/√π*(√π/2) = 1 := by
    have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    field_simp
  obtain ⟨-, -, -, -, s1, s2⟩ := half_near
  have t1 := two_low
  have t2 := two_high
  have sp := two_pos'
  have fit {ε : ℝ} (h : |dv r - G| ≤ ε) (he : ε ≤ 1/2^30) : ∃ A, Fit A r ∧ A ≤ 1.002*G := by
    refine ⟨_, Erf.Ok.fit ok, (parts_of ok).1.trans ?_⟩
    have h := abs_le.mp h
    have v : |dv r| ≤ (1+1/2^20)*G := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
    calc (1+1/2^23) * |dv r| ≤ (1+1/2^23)*((1+1/2^20)*G) := by gcongr
      _ = (1+1/2^23)*(1+1/2^20)*G := by ring
      _ ≤ _ := by gcongr; norm_num
  -- One bound of the error for both branches.
  obtain ⟨E, N, hV, E1, tol⟩ : ∃ E, Nearest (dv (asif_df_mul rootTwo r)) (fadd (asif_df_mul rootTwo r).hi (asif_df_mul rootTwo r).lo) ∧
      |dv (asif_df_mul rootTwo r) - √2*G| ≤ √2*E ∧ E ≤ 1/2^30 ∧
      ∀ s ∈ NormcdfInv.tailStrips, ∀ n, s.band.lo ≤ n → n < s.band.lo+s.band.n → |spotAt s n/√2 - G| ≤ E → s.kind ≤ 1 ∧
        1/2 * |erfc (spotAt s n/√2) - erfc G| ≤ tolR NormcdfInv.side s.kind s.e (1/2*erfc (spotAt s n/√2)) := by
    have kinds {s : Strip} (hs : s ∈ NormcdfInv.tailStrips) {n : ℕ} (lo : s.band.lo ≤ n) (hi : n < s.band.lo+s.band.n) :
        (s.kind = 1 ∧ spotAt s n/√2 ≤ 1.515) ∨ (s.kind = 0 ∧ 1.512 ≤ spotAt s n/√2) := by
      have k := List.all_eq_true.mp NormcdfInv.tail_kinds s hs
      have P : (0:ℝ) < 2^s.g := by positivity
      by_cases c : s.kind = 1
      · rw [Nat.beq_eq.mpr c, Bool.cond_true, Nat.ble_eq] at k
        refine .inl ⟨c, ?_⟩
        have k : (2*n+1)*1000 ≤ 2141*2^s.g := le_trans (Nat.mul_le_mul_right _ (by omega)) k
        have k : (((2*n+1 : ℕ) : ℝ))*1000 ≤ 2141*2^s.g := by exact_mod_cast k
        have b : spotAt s n ≤ 2.141 := by unfold spotAt; rw [div_le_iff₀ P]; linarith
        rw [div_le_iff₀ sp]; linarith
      · rw [Bool.eq_false_iff.mpr (fun e => c (Nat.beq_eq.mp e)), Bool.cond_false, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at k
        refine .inr ⟨k.1, ?_⟩
        have k : 2139*2^s.g ≤ (2*n+1)*1000 := le_trans k.2 (Nat.mul_le_mul_right _ (by omega))
        have k : (2139:ℝ)*2^s.g ≤ ((2*n+1 : ℕ) : ℝ)*1000 := by exact_mod_cast k
        have b : 2.139 ≤ spotAt s n := by unfold spotAt; rw [le_div_iff₀ P]; linarith
        rw [le_div_iff₀ sp]; linarith
    rcases alt with ⟨g, hV⟩ | ⟨g, E, E7, hE, least, hV⟩
    · have ex := exp_ten G0 g
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = √π/2*exp (G^2) := ⟨_, rfl⟩
      have Z1 : Z ≤ 0.8863*10 := by rw [hZ]; gcongr
      -- `G` is at most half of `√π/2*exp (G^2)`.
      have GZ : G ≤ 0.55*Z := by
        have a := quadratic_le_exp_of_nonneg (sq_nonneg G)
        have b : 0.886*(1+G^2+(G^2)^2/2) ≤ Z := by rw [hZ]; gcongr
        have c1 : 2*G ≤ 1+G^2 := by nlinarith [sq_nonneg (G-1)]
        have c2 : 0.5625 ≤ G^2 := by nlinarith
        have c3 : 0.5625*G^2 ≤ (G^2)^2 := by nlinarith
        have c4 : 0.75*G ≤ G^2 := by nlinarith
        linarith
      rw [← hZ] at hV
      have E30 : 11.6/2^48*Z ≤ 1/2^30 := by
        calc 11.6/2^48*Z ≤ 11.6/2^48*(0.8863*10) := by gcongr
          _ ≤ _ := by norm_num
      have Z0 : 0 < Z := by linarith
      have e8 : 8/2^48*Z ≤ 1/2^30 := le_trans (by gcongr; norm_num) E30
      obtain ⟨A, FA, hA⟩ := fit hV e8
      obtain ⟨N, B⟩ := two_step FA hA hV (e8.trans (by linarith)) (by linarith) (by linarith)
      refine ⟨11.6/2^48*Z, N, B.trans (by gcongr; linarith), E30, fun s hs n lo hi h => ?_⟩
      have h' := abs_le.mp h
      rcases kinds hs lo hi with ⟨k, sp⟩ | ⟨k, sp⟩
      · refine ⟨by omega, ?_⟩
        have mv := (tail_move (s := spotAt s n/√2) (by linarith) (by linarith) Gp.le (by linarith) h
          (E30.trans (by norm_num))).2
        have e : exp (-G^2)*exp (G^2) = 1 := by rw [← exp_add]; simp
        rw [hZ, show (1+1/2^20)*(2/√π*exp (-G^2))*(11.6/2^48*(√π/2*exp (G^2))) =
          (1+1/2^20)*11.6/2^48*((2/√π*(√π/2))*(exp (-G^2)*exp (G^2))) by ring, half, e] at mv
        rw [k]
        change _ ≤ ((7:ℕ):ℝ)/2^48
        linarith
      · linarith
    · have Mh : mills 2 G ≤ 1/(2*G) := Erf.mills_le (c := 2) (by norm_num) Gp
      have M1 : mills 2 G ≤ 0.336 := Mh.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      have M0 := mills_low Gp (by linarith)
      have Mp := mills_pos (c := 2) (by norm_num) G
      have t7 : (2:ℝ)^E ≤ 2^7 := pow_le_pow_right₀ (by norm_num) E7
      have G2 : G^2 ≤ 2^E := le_trans (by have := sq_nonneg G; linarith) hE
      -- `G` in the scale of the tail
      have GM : G ≤ (2*2^E+1)*mills 2 G := (mills_ge Gp).trans (by gcongr)
      have t0 : (0:ℝ) < 2^E := by positivity
      have sum : (59.7+9*2^E)/2^48*mills 2 G + 6.4/2^48*G ≤ (66.1+21.8*2^E)/2^48*mills 2 G := by
        calc (59.7+9*2^E)/2^48*mills 2 G + 6.4/2^48*G ≤ (59.7+9*2^E)/2^48*mills 2 G + 6.4/2^48*((2*2^E+1)*mills 2 G) := by gcongr
          _ = _ := by ring
      have E30 : (66.1+21.8*2^E)/2^48*mills 2 G ≤ 1/2^37 := by
        calc (66.1+21.8*2^E)/2^48*mills 2 G ≤ (66.1+21.8*2^7)/2^48*0.336 := by gcongr
          _ ≤ _ := by norm_num
      have e8 : (59.7+9*2^E)/2^48*mills 2 G ≤ 1/2^37 := le_trans (by gcongr <;> norm_num) E30
      obtain ⟨A, FA, hA⟩ := fit hV (e8.trans (by norm_num))
      obtain ⟨N, B⟩ := two_step FA hA hV (e8.trans (by linarith)) (by linarith) (by linarith)
      refine ⟨_, N, B.trans (mul_le_mul_of_nonneg_left sum sp.le), E30.trans (by norm_num), fun s hs n lo hi h => ?_⟩
      have h30 := h.trans E30
      have h' := abs_le.mp h30
      obtain ⟨σ, hσ⟩ : ∃ σ, σ = spotAt s n/√2 := ⟨_, rfl⟩
      have K := kinds hs lo hi
      rw [← hσ] at h h30 h' K ⊢
      have mv := (tail_move (s := σ) (by linarith) (by linarith) Gp.le (by linarith) h
        (E30.trans (by norm_num))).1
      have S0 : 0 < σ := by linarith
      have Ms : mills 2 G ≤ (1+1/2^20)*mills 2 σ := by
        have a := abs_le.mp (mills_shift (y := G) (ω := σ - G) (η := 1/2^37) h30 (by linarith))
        rw [show G + (σ - G) = σ by ring] at a
        linarith
      have e0 := exp_pos (-σ^2)
      have Mp' := mills_pos (c := 2) (by norm_num) σ
      have key : |erfc σ - erfc G| ≤ (66.2+21.9*2^E)/2^48*erfc σ := by
        refine mv.trans ?_
        rw [erfc_split σ]
        calc (1+1/2^20)*(2/√π*exp (-σ^2))*((66.1+21.8*2^E)/2^48*mills 2 G)
            ≤ (1+1/2^20)*(2/√π*exp (-σ^2))*((66.1+21.8*2^E)/2^48*((1+1/2^20)*mills 2 σ)) := by gcongr
          _ = ((1+1/2^20)^2*66.1+(1+1/2^20)^2*21.8*2^E)/2^48*(2/√π*exp (-σ^2)*mills 2 σ) := by ring
          _ ≤ _ := by gcongr <;> norm_num
      have pos' := Erf.erfc_pos σ
      rcases K with ⟨k, sp'⟩ | ⟨k, sp'⟩
      · refine ⟨by omega, ?_⟩
        rw [k]
        change _ ≤ ((7:ℕ):ℝ)/2^48
        have E2 : E ≤ 2 := least 2 (by
          have : G ≤ 1.53 := by linarith
          have : G^2 ≤ 1.53^2 := by gcongr
          linarith)
        have t2 : (2:ℝ)^E ≤ 2^2 := pow_le_pow_right₀ (by norm_num) E2
        have small : erfc σ ≤ 1/20 := by
          have a : 1.48 ≤ σ := by linarith
          have m : mills 2 σ ≤ 1/(2*σ) := Erf.mills_le (c := 2) (by norm_num) S0
          have m : mills 2 σ ≤ 0.34 := m.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
          have c : 1+1+0.19 ≤ σ^2 := by nlinarith
          have d := exp_le_exp.mpr c
          rw [exp_add, exp_add] at d
          have f := exp_one_gt_d9
          have g := add_one_le_exp (0.19:ℝ)
          have h8 : 8 ≤ exp 1*exp 1*exp 0.19 := by
            calc (8:ℝ) ≤ 2.7182818283*2.7182818283*(0.19+1) := by norm_num
              _ ≤ _ := by gcongr
          have x : exp (-σ^2) ≤ 1/8 := by
            rw [exp_neg, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by norm_num) (h8.trans d)
          have fl := Erf.factor_le
          rw [erfc_split]
          calc 2/√π*exp (-σ^2)*mills 2 σ ≤ 2/√π*(1/8)*0.34 := by gcongr
            _ ≤ _ := by linarith
        have b : |erfc σ - erfc G| ≤ (66.2+21.9*2^2)/2^48*(1/20) := key.trans (by gcongr)
        linarith
      · refine ⟨by omega, ?_⟩
        rw [k]
        change _ ≤ (((67:ℕ):ℝ)+((22:ℕ):ℝ)*2^s.e)/2^48*_
        have pl := (Strip.clear_spec (NormcdfInv.tail_clear s hs)).1
        obtain ⟨-, -, -, sq, -⟩ := place_spec pl
        have sq : 1*(2*(s.band.lo+s.band.n))^2*1025 ≤ 1024*2^(s.e+1+2*s.g) := sq
        have le : E ≤ s.e := least s.e (by
          have a : ((2*(s.band.lo+s.band.n) : ℕ):ℝ)^2*1025 ≤ 1024*2^(s.e+1+2*s.g) := by rw [one_mul] at sq; exact_mod_cast sq
          have b : ((2*n+1 : ℕ):ℝ) ≤ ((2*(s.band.lo+s.band.n) : ℕ):ℝ) := by exact_mod_cast (by omega)
          have c : ((2*n+1 : ℕ):ℝ) = σ*√2*2^s.g := by
            rw [hσ]; unfold spotAt; field_simp
          rw [c] at b
          have b2 : (σ*√2*2^s.g)^2 ≤ ((2*(s.band.lo+s.band.n) : ℕ):ℝ)^2 := by gcongr
          have p : (2:ℝ)^(s.e+1+2*s.g) = 2*2^s.e*(2^s.g)^2 := by rw [pow_add, pow_add, mul_comm 2 s.g, pow_mul]; ring
          rw [p] at a
          have P : (0:ℝ) < (2^s.g)^2 := by positivity
          have d : σ^2*1025 ≤ 1024*2^s.e := by
            refine le_of_mul_le_mul_right ?_ P
            rw [_root_.mul_pow, _root_.mul_pow, two_sq] at b2
            linarith
          have e : G ≤ (1+1/2^30)*σ := by linarith
          have e : G^2 ≤ ((1+1/2^30)*σ)^2 := by gcongr
          have : 0 ≤ σ^2 := sq_nonneg _
          linarith)
        have t : (2:ℝ)^E ≤ 2^s.e := pow_le_pow_right₀ (by norm_num) le
        have t1 : (1:ℝ) ≤ 2^s.e := one_le_pow₀ (by norm_num)
        have c : (66.2+21.9*2^E)/2^48*erfc σ ≤ (((67:ℕ):ℝ)+((22:ℕ):ℝ)*2^s.e)/2^48*erfc σ := by
          have : (2:ℝ)^E ≤ 128 := (pow_le_pow_right₀ (by norm_num) E7).trans (by norm_num)
          have : 66.2+21.9*2^E ≤ 67+22*(2:ℝ)^s.e := by linarith
          push_cast
          gcongr
        linarith [key.trans c]
  obtain ⟨a1, -⟩ := exact_sides side_factor NormcdfInv.eighth_exact
  obtain ⟨-, a2⟩ := exact_sides side_factor NormcdfInv.least_exact
  have valG := side_two G
  rw [hG, show 1/2*(2*real q) = real q by ring] at valG
  have qpos : 1/2^149 ≤ real q := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)]
    have a := value_le.mpr (show 1 ≤ q.toNat from pos)
    rw [value_low (by norm_num)] at a
    have : (1:ℝ) ≤ (value F.n q.toNat : ℤ) := by exact_mod_cast a
    gcongr
  have low : spotAt NormcdfInv.eighth.2 NormcdfInv.eighth.2.band.lo < √2*G := by
    refine side_strict.lt_iff_gt.mp (lt_of_le_of_lt (valG.le.trans quart) (lt_of_le_of_lt ?_ a1))
    change (1:ℝ)/8 ≤ ((8388608:ℕ):ℝ)/2^26; norm_num
  have high : √2*G < spotAt NormcdfInv.least.2 (NormcdfInv.least.2.band.lo+1) := by
    refine side_strict.lt_iff_gt.mp (lt_of_lt_of_le a2 (le_trans ?_ (qpos.trans valG.ge)))
    change ((1:ℕ):ℝ)/2^149 ≤ 1/2^149; norm_num
  have E0 : 0 ≤ E := (mul_nonneg_iff_of_pos_left two_pos').mp ((abs_nonneg _).trans hV)
  have room : √2*E ≤ 1/2^29 := by
    calc √2*E ≤ 1.41422*(1/2^30) := by gcongr
      _ ≤ _ := by norm_num
  refine walk_nearest side_factor NormcdfInv.tail_clear NormcdfInv.tail_runs NormcdfInv.tail_cover (by norm_num) N hV ?_ ?_
    (fun s hs n lo hi h => ?_) side_strict
  · rw [show 1066614436 - 1 = (150-24)*2^23+9649827 by norm_num, cut_spot (g := 24) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)]
    unfold spotAt NormcdfInv.eighth at low
    linarith
  · rw [show 1096999239 = (150-21)*2^23+14868807 by norm_num, cut_spot (g := 21) (.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num)]
    unfold spotAt NormcdfInv.least at high
    linarith
  · obtain ⟨k, t⟩ := tol s hs n lo hi (spot_scale h)
    have t : |tailAt NormcdfInv.side.c root (spotAt s n) - real q| ≤
        tolR NormcdfInv.side s.kind s.e (tailAt NormcdfInv.side.c root (spotAt s n)) := by
      rw [side_eq, show 1/2*erfc (spotAt s n/√2) - real q = 1/2*(erfc (spotAt s n/√2) - erfc G) by rw [hG]; ring,
        abs_mul, abs_of_pos (by norm_num)]
      exact t
    rw [valG]
    refine ⟨t, ?_⟩
    have L := (strip_low side_factor (NormcdfInv.tail_clear s hs) lo hi (p := real q) t).1 k
    obtain ⟨-, -, -, -, -, -, -, -, -, H1, -⟩ := place_spec (Strip.clear_spec (NormcdfInv.tail_clear s hs)).1
    obtain ⟨z, e1, e2⟩ := float_grid (by omega) H1 L
    exact ⟨z, e1, fun k hk => sound hk e2⟩

end NormcdfInv
end AsIfReal
