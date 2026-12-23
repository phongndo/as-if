import AsIf.MathCore.LogcoshMain
import AsIf.MathCore.Coshm1Low

/-!
The words of `as_if_logcoshf_cr` below `2^-13`: one rounding of `m^2 - d`, scaled, where `m` is the significand and `d`
stands for `m^2*a^2/6`.
-/

namespace AsIf.Logcosh
open MathCore Real32 Model Fused EFT EFT.Lane Tanpi Grid Hyp
open Product (scale)
open AsIf.LogTools (odded)
open AsIf.Coshm1 (significand significand_val square_words square_real absorb exponent_word)

set_option exponentiation.threshold 500
set_option maxRecDepth 10000
set_option Elab.async false

/-! The square of the significand. -/

/-- A multiple of `4^j` is the square of a multiple of `2^j`. -/
theorem square_div (n : Nat) : ∀ j s : Nat, s*s = n*2^(2*j) → ∃ t, s = t*2^j
  | 0, s, _ => ⟨s, by omega⟩
  | j+1, s, h => by
    have e : n*2^(2*(j+1)) = 4*(n*2^(2*j)) := by
      rw [show 2*(j+1) = 2*j+2 by omega, Nat.pow_add 2 (2*j) 2]; grind
    obtain ⟨t, rfl | rfl⟩ : ∃ t, s = 2*t ∨ s = 2*t+1 := ⟨s/2, by omega⟩
    · have : 2*t*(2*t) = 4*(t*t) := by grind
      obtain ⟨r, rfl⟩ := square_div n j t (by omega)
      exact ⟨r, by rw [Nat.pow_succ]; grind⟩
    · have : (2*t+1)*(2*t+1) = 4*(t*t) + 4*t + 1 := by grind
      omega

/-- A square that can be a midpoint. -/
def tieOk (r : Nat) : Bool :=
  round F 1 ((4096+r)*2^11*((4096+r)*2^11)*2^103 - 2^89) == round F 1 ((4096+r)*2^11*((4096+r)*2^11)*2^103)

/-- 512 cases per computation, for the memory. -/
def tiesFrom (n : Nat) : Bool := (List.range 512).all fun r => tieOk (512*n + r)

theorem ties0 : tiesFrom 0 = true := by decide +kernel
theorem ties1 : tiesFrom 1 = true := by decide +kernel
theorem ties2 : tiesFrom 2 = true := by decide +kernel
theorem ties3 : tiesFrom 3 = true := by decide +kernel
theorem ties4 : tiesFrom 4 = true := by decide +kernel
theorem ties5 : tiesFrom 5 = true := by decide +kernel
theorem ties6 : tiesFrom 6 = true := by decide +kernel
theorem ties7 : tiesFrom 7 = true := by decide +kernel

theorem ties {r : Nat} (h : r < 4096) : tieOk r = true := by
  have go {n : Nat} (t : tiesFrom n = true) (h1 : 512*n ≤ r) (h2 : r < 512*n + 512) : tieOk r = true := by
    have := List.all_eq_true.mp t (r - 512*n) (List.mem_range.mpr (by omega))
    rwa [show 512*n + (r - 512*n) = r by omega] at this
  by_cases c0 : r < 512
  · exact go ties0 (by omega) (by omega)
  by_cases c1 : r < 1024
  · exact go ties1 (by omega) (by omega)
  by_cases c2 : r < 1536
  · exact go ties2 (by omega) (by omega)
  by_cases c3 : r < 2048
  · exact go ties3 (by omega) (by omega)
  by_cases c4 : r < 2560
  · exact go ties4 (by omega) (by omega)
  by_cases c5 : r < 3072
  · exact go ties5 (by omega) (by omega)
  by_cases c6 : r < 3584
  · exact go ties6 (by omega) (by omega)
  exact go ties7 (by omega) (by omega)

/-- A slightly smaller number than the square rounds to the same word. -/
theorem round_below {s : Nat} (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    round F 1 (s*s*2^103 - 2^89) = round F 1 (s*s*2^103) := by
  have lo : 2^23*2^23 ≤ s*s := Nat.mul_le_mul s1 s1
  by_cases d : ∃ t, s = t*2^11
  · obtain ⟨t, rfl⟩ := d
    have := ties (r := t-4096) (by omega)
    unfold tieOk at this
    rw [show 4096+(t-4096) = t by omega] at this
    exact eq_of_beq this
  · refine LogTools.round_same fun i _ => ?_
    obtain ⟨M, E, em, m24, -, -⟩ := mid_spec i
    rw [em]
    by_cases c : 2*(s*s*2^103 - 2^89) ≤ (2*M+1)*2^E ∧ (2*M+1)*2^E ≤ 2*(s*s*2^103)
    · exfalso
      have E1 : 125 ≤ E := by
        apply Nat.le_of_not_lt
        intro lt
        have a : 2^E ≤ 2^124 := Nat.pow_le_pow_right (by decide) (by omega)
        have b : (2*M+1)*2^E ≤ 2^25*2^124 := Nat.mul_le_mul (by omega) a
        omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le E1
      have e : (2*M+1)*2^(125+r) = 2^125*((2*M+1)*2^r) := by rw [Nat.pow_add]; grind
      rw [e] at c
      have sq : s*s = (2*M+1)*2^r*2^21 := by
        generalize (2*M+1)*2^r = q at *
        omega
      have r1 : 1 ≤ r := by
        apply Nat.le_of_not_lt
        intro lt
        rw [show r = 0 by omega] at sq
        omega
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le r1
      apply d
      refine square_div ((2*M+1)*2^r) 11 s ?_
      rw [sq, show 2*11 = 1+21 by rfl, Nat.pow_add 2 1 r, Nat.pow_add 2 1 21]
      generalize 2^r = R
      grind
    · omega

/-- The high word of the square is a multiple of `2^126`, and the low word is at most that large. -/
theorem square_sharp {m : W} {s : Nat} (fm : finite m) (v : val m = (s : Int)*2^126) (s1 : 2^23 ≤ s) (s2 : s < 2^24) :
    (∃ H : Nat, val (asif_df_2prod m m).hi = ((2^126*H : Nat) : Int)) ∧ (val (asif_df_2prod m m).lo).natAbs ≤ 2^126 := by
  obtain ⟨f1, f2, sum, code, big, -, bot, -⟩ := square_words fm v s1 s2
  have hi : s*s ≤ (2^24-1)*(2^24-1) := Nat.mul_le_mul (by omega) (by omega)
  have top : round F 1 (s*s*2^103) ≤ 129*2^23 - 1 := by
    have e := round_exact F (d := 1) (i := 129*2^23 - 1) (by decide) (by decide)
    refine Nat.le_trans (round_mono F (e := 1) (b := 1*value F.n (129*2^23 - 1)) (by decide) (by decide) ?_) (Nat.le_of_eq e)
    rw [show value F.n (129*2^23 - 1) = 2^151 - 2^127 by decide +kernel]; omega
  have c := val_code (asif_df_2prod m m).hi
  rw [code] at c
  have b := round_bounds rfl (T := s*s*2^103) (by omega) (by rw [F_inf]; omega)
  dsimp only at b
  generalize round F 1 (s*s*2^103) = r at *
  rw [Nat.mod_eq_of_lt (by omega), value_fields (by omega)] at c
  have pos : val (asif_df_2prod m m).hi = (((2^23 + r%2^23)*2^(r/2^23 - 1) : Nat) : Int) := by have := c.2.1 (by omega); omega
  generalize (asif_df_2prod m m).hi = h at *
  generalize (asif_df_2prod m m).lo = l at *
  obtain ⟨j, hj⟩ : ∃ j, r/2^23 - 1 = 126 + j := ⟨r/2^23 - 127, by omega⟩
  have j1 : 2^j ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hj, Nat.pow_add] at b c
  rw [hj, Nat.pow_add] at pos
  have e : (2^23 + r%2^23)*(2^126*2^j) = 2^126*((2^23 + r%2^23)*2^j) := by grind
  rw [e] at b c pos
  refine ⟨⟨(2^23 + r%2^23)*2^j, pos⟩, ?_⟩
  generalize (2^23 + r%2^23)*2^j = q at *
  generalize 2^j = J at *
  omega

/-! Products of powers, with the powers as variables. -/

theorem pos_split (J R : Nat) (Q : Int) : ((J*(2*R) : Nat) : Int)*Q = 2*(J : Int)*((R : Int)*Q) := by push_cast; grind

theorem sub_split (J R n X H : Nat) : ((n*(2*J*R) : Nat) : Int) - ((2*J*(R*X)*H : Nat) : Int) =
    2*(J : Int)*(((R*n : Nat) : Int) - ((R*X*H : Nat) : Int)) := by push_cast; grind

/-! Integers between two multiples of `2*P`, where `P` is a power of two that divides `2^103`. -/

theorem step_le {P : Nat} {A B : Int} (h : 2*(P:Int)*A < 2*(P:Int)*B + 2*(P:Int)) : A ≤ B := by
  apply Int.not_lt.mp
  intro lt
  have := Int.mul_le_mul_of_nonneg_left (show B+1 ≤ A by omega) (show (0:Int) ≤ 2*(P:Int) by omega)
  rw [Int.mul_add, Int.mul_one] at this
  omega

theorem step_mono {P : Nat} {A B : Int} (h : A ≤ B) : 2*(P:Int)*A ≤ 2*(P:Int)*B :=
  Int.mul_le_mul_of_nonneg_left h (by omega)

theorem doubled_power {P R : Nat} (p103 : 2^103 = P*R) : 2^104 = 2*P*R ∧ 2^126 = 2*P*(R*2^22) := by
  have p104 : 2^104 = 2*P*R := by rw [Nat.mul_assoc]; omega
  exact ⟨p104, by rw [← Nat.mul_assoc, ← p104]⟩

/-- `l` is a multiple of `2*P`. -/
theorem low_multiple {P R V H : Nat} {h l : Int} (p103 : 2^103 = P*R) (hR : R = 1 ∨ ∃ R', R = 2*R')
    (sum : h + l = ((2^103*V : Nat) : Int)) (hh : h = ((2^126*H : Nat) : Int)) (small : l.natAbs ≤ 2^126)
    (low : 2^23*P ≤ (l + -2^89).natAbs) : ∃ q : Int, l = 2*(P:Int)*q := by
  have mul : l = ((2^103 : Nat) : Int)*((V : Int) - ((2^23*H : Nat) : Int)) := by clear p103 hR small low; omega
  clear sum hh
  generalize (V : Int) - ((2^23*H : Nat) : Int) = Q at *
  rcases hR with rfl | ⟨R', rfl⟩
  · exact ⟨-2^22, by omega⟩
  · refine ⟨(R' : Int)*Q, ?_⟩
    rw [mul, p103]
    exact pos_split _ _ _

/-- The next multiple of `2*P` is at most `l`. -/
theorem next_multiple {P : Nat} {l k q : Int} (hq : l = 2*(P:Int)*q) (x1 : 2*(P:Int)*k < l + -2^89) :
    2*(P:Int)*k + 2*(P:Int) ≤ l := by
  have q1 : k+1 ≤ q := by
    apply Int.not_lt.mp
    intro lt
    have := step_mono (P := P) (show q ≤ k by clear hq x1; omega)
    omega
  have q2 := step_mono (P := P) q1
  rw [Int.mul_add, Int.mul_one] at q2
  omega

/-- A number between the same multiples of `2*P` as `l - 2^89` is above every multiple of `2^104` below `h + l`. -/
theorem above_multiples {P R V H : Nat} {h l o k : Int} (p103 : 2^103 = P*R) (sum : h + l = ((2^103*V : Nat) : Int))
    (hh : h = ((2^126*H : Nat) : Int)) (x2 : l + -2^89 < 2*(P:Int)*k + 2*(P:Int)) (u1 : 2*(P:Int)*k < o)
    {n : Nat} (hn : n*2^104 < 2^103*V) : ((n*2^104 : Nat) : Int) < h + o := by
  have b : ((n*2^104 : Nat) : Int) - h < 2*(P:Int)*k + 2*(P:Int) := by clear p103 hh u1; omega
  obtain ⟨p104, p126⟩ := doubled_power p103
  have a : ((n*2^104 : Nat) : Int) - h = 2*(P:Int)*(((R*n : Nat) : Int) - ((R*2^22*H : Nat) : Int)) := by
    clear b sum hn x2 u1
    rw [hh, p104, p126]; exact sub_split _ _ _ _ _
  clear p103 p104 p126 sum hh x2 hn
  generalize ((n*2^104 : Nat) : Int) = N at *
  rw [a] at b
  have := step_mono (P := P) (step_le b)
  omega

/-- Two numbers between the same multiples change a multiple of `2^126` in the same way. -/
theorem sticky_sum {h X Y k : Int} {j r H : Nat} (big : 2^149 ≤ h) (hh : h = ((2^126*H : Nat) : Int)) (p103 : 2^103 = 2^j*2^r)
    (lim : 2^j ≤ 2^103) (x1 : 2*((2^j : Nat) : Int)*k < X) (x2 : X < 2*((2^j : Nat) : Int)*k + 2*((2^j : Nat) : Int))
    (y1 : 2*((2^j : Nat) : Int)*k < Y) (y2 : Y < 2*((2^j : Nat) : Int)*k + 2*((2^j : Nat) : Int))
    (sm : (2*((2^j : Nat) : Int)*k).natAbs ≤ 2^24*2^j) : round F 1 (h+X).natAbs = round F 1 (h+Y).natAbs := by
  subst hh
  obtain ⟨-, p126⟩ := doubled_power p103
  exact LogTools.round_sticky (l := 2^r*2^22*H) (by omega) (by rw [p126]; exact Nat.mul_assoc _ _ _) rfl x1 x2 y1 y2
    (by omega)

/-! The sum below `2^-62`. -/

/-- The low word rounded to odd: the sum still rounds to the high word, and it lies between the same multiples of `2^104`
as the exact number. -/
theorem odd_pair {h l : W} {V H : Nat} (f1 : finite h) (f2 : finite l) (sum : val h + val l = ((2^103*V : Nat) : Int))
    (code : h.toNat = round F 1 (2^103*V)) (same : round F 1 (2^103*V - 2^89) = round F 1 (2^103*V)) (big : 2^149 ≤ val h)
    (hh : val h = ((2^126*H : Nat) : Int)) (small : (val l).natAbs ≤ 2^126) :
    let o := odded (asif_df_2sum l (fneg 0x21800000#32)).hi (asif_df_2sum l (fneg 0x21800000#32)).lo
    finite o ∧ fadd h o = h ∧ (val o).natAbs ≤ 2^130 ∧ val h + val o < ((2^103*V : Nat) : Int) ∧
      ∀ n : Nat, n*2^104 < 2^103*V → ((n*2^104 : Nat) : Int) < val h + val o := by
  have X : finite (fneg 0x21800000#32) ∧ val (fneg 0x21800000#32) = -2^89 := ⟨by unfold finite; decide, by decide +kernel⟩
  dsimp only
  have ad := LogTools.add_near f2 X.1 rfl (by
    rw [X.2]
    have : (2:Nat)^130 ≤ 2^(0+250) := Nat.pow_le_pow_right (by decide) (by decide)
    omega)
  have re := LogTools.residual_near f2 X.1 (by
    have : (2:Nat)^126 ≤ 2^240 := Nat.pow_le_pow_right (by decide) (by decide)
    omega) (by rw [X.2]; decide +kernel)
  rw [show asif_df_2sum l (fneg 0x21800000#32) = ⟨add l (fneg 0x21800000#32), residual l (fneg 0x21800000#32)⟩ from rfl]
  dsimp only
  have rn := ad.2.1
  have ft := ad.1
  rw [X.2] at re rn
  clear ad X
  generalize add l (fneg 0x21800000#32) = t at *
  generalize residual l (fneg 0x21800000#32) = e at *
  -- What is needed of the word.
  have fin {o : W} (fo : finite o) (bound : (val o).natAbs ≤ 2^130)
      (r : round F 1 (val h + val o).natAbs = round F 1 (2^103*V - 2^89)) : fadd h o = h := by
    apply BitVec.eq_of_toNat_eq
    rw [add_code f1 fo (by omega), ite_eq_right (by omega), Nat.add_zero, r, same, code]
  by_cases e0 : val e = 0
  · have : odded t e = t := by
      unfold odded
      rw [LogTools.feq_zero re.1, decide_eq_true e0]; rfl
    rw [this]
    have ev : val t = val l + -2^89 := by omega
    refine ⟨ft, fin ft (by omega) (congrArg (round F 1) (by omega)), by omega, by omega, fun n hn => ?_⟩
    omega
  obtain ⟨fo, j, k, x1, x2, u1, u2, small', low⟩ := LogTools.odded_sound ft re.1 rn (by omega) e0
  generalize odded t e = o at *
  have j103 : j ≤ 103 := by
    apply Nat.le_of_not_lt
    intro lt
    have : 2^104 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le j103
  have S0 : 0 < 2^j := Nat.pow_pos (by decide)
  have p103 : 2^103 = 2^j*2^r := by rw [← Nat.pow_add, ← hr]
  have lim : 2^j ≤ 2^103 := Nat.pow_le_pow_right (by decide) j103
  have bound : (val o).natAbs ≤ 2^130 := by omega
  have hR : 2^r = 1 ∨ ∃ R', 2^r = 2*R' := by
    cases r with
    | zero => exact .inl rfl
    | succ r => exact .inr ⟨2^r, by rw [Nat.pow_succ, Nat.mul_comm]⟩
  obtain ⟨q, hq⟩ := low_multiple p103 hR sum hh small low
  have next := next_multiple hq x1
  refine ⟨fo, fin fo bound ?_, bound, ?_, fun n hn => above_multiples p103 sum hh x2 u1 hn⟩
  rotate_left
  · clear hq hh x1 x2 u1 low small small' lim bound p103 hr big
    omega
  rw [sticky_sum big hh p103 lim u1 u2 x1 x2 small']
  refine congrArg (round F 1) ?_
  omega

/-! The correction. -/

/-- Three products: `a^2`, `-a^2/6`, and that times the rounded `m^2`. -/
theorem corr_near {a m : W} (fa : finite a) (fm : finite m) (y1 : 1/2^54 ≤ rv a*rv a) (y2 : rv a*rv a ≤ 1/2^20)
    (b1 : 1 ≤ rv m*rv m) (b2 : rv m*rv m ≤ 4) :
    let v := fmul (fmul (fneg 0x3e2aaaab#32) (fmul a a)) (fmul m m)
    finite v ∧ Within (rv v + rv a*rv a*(rv m*rv m)/6) (46/10/2^24*(rv a*rv a*(rv m*rv m)/6)) := by
  dsimp only
  have t0 : 0 ≤ tiny := by decide +kernel
  have t1 : tiny ≤ 1/2^140 := by decide +kernel
  have hu : u = 8388609 / 140737488355328 := rfl
  have c : finite (fneg 0x3e2aaaab#32) ∧ rv (fneg 0x3e2aaaab#32) = -(11184811/2^26) :=
    ⟨by unfold finite; decide, by decide +kernel⟩
  obtain ⟨f1, n1⟩ := mul_near (B := rv a*rv a) fa fa (by constructor <;> grind) (by grind)
  obtain ⟨f2, n2⟩ := mul_near (B := rv m*rv m) fm fm (by constructor <;> grind) (by grind)
  generalize rv a*rv a = y at *
  generalize rv m*rv m = b at *
  generalize fmul a a = p at *
  generalize fmul m m = h at *
  obtain ⟨f3, n3⟩ := mul_near (B := 1667/10000*y) c.1 f1
    (by rw [c.2]; rw [hu] at *; unfold Within at *; constructor <;> grind) (by grind)
  rw [c.2] at n3
  generalize fmul (fneg 0x3e2aaaab#32) p = q at *
  have e3 : Within (rv q - -(y/6)) (2502/1000/2^24*(y/6)) := by
    rw [hu] at *; unfold Within at *; constructor <;> grind
  have wh : Within (rv h) (10001/10000*b) := by rw [hu] at *; unfold Within at *; constructor <;> grind
  have wq : Within (rv q) (10001/10000*(y/6)) := by unfold Within at *; constructor <;> grind
  have z1 : 1/2^54 ≤ y*b := by
    have := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ b - 1 by grind); grind
  have z2 : y*b ≤ 1/2^18 := by
    have := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ 4 - b by grind); grind
  obtain ⟨f4, n4⟩ := mul_near (B := 1001/1000*(y*b/6)) f3 f2 ((wq.mul wh).mono (by grind)) (by grind)
  have d1 := e3.mul wh
  have d2 := (show Within (-(y/6)) (y/6) by constructor <;> grind).mul n2
  refine ⟨f4, ?_⟩
  rw [show rv (fmul q h) + y*b/6 = (rv (fmul q h) - rv q*rv h) + (rv q - -(y/6))*rv h + -(y/6)*(rv h - b) by grind]
  refine ((n4.add d1).add d2).mono ?_
  rw [hu]
  have t2 := Rat.mul_le_mul_of_nonneg_left t1 (show 0 ≤ y/6 by grind)
  grind

/-- The words that need the correction. -/
theorem corr_range {a : W} (h1 : 101 ≤ a.toNat/2^23) (h2 : a.toNat/2^23 < 114) :
    finite a ∧ 1/2^26 ≤ rv a ∧ rv a ≤ 1/2^13 ∧ (a.toNat/2^23 < 104 → rv a ≤ 1/2^23) := by
  have va : val a = ((2^23 + a.toNat % 2^23 : Nat) : Int)*2^(a.toNat/2^23 - 1) := by
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega), value_fields (by omega)]
    rw [Int.natCast_mul, Int.natCast_pow]; rfl
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have p1 : (2:Int)^100 ≤ 2^(a.toNat/2^23 - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show 100 ≤ a.toNat/2^23 - 1 by omega)
  have p2 : (2:Int)^(a.toNat/2^23 - 1) ≤ 2^112 := by
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.toNat/2^23 - 1 ≤ 112 by omega)
  have a1 : 2^23*2^100 ≤ val a := by
    rw [va]; exact Int.mul_le_mul (by omega) p1 (by decide) (by omega)
  have a2 : val a ≤ 2^24*2^112 := by
    rw [va]; exact Int.mul_le_mul (by omega) p2 (by omega) (by decide)
  have a3 (h : a.toNat/2^23 < 104) : val a ≤ 2^24*2^102 := by
    rw [va]
    refine Int.mul_le_mul (by omega) ?_ (by omega) (by decide)
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (show a.toNat/2^23 - 1 ≤ 102 by omega)
  clear va p1 p2
  have a1 := Rat.intCast_le_intCast.mpr a1
  have a2 := Rat.intCast_le_intCast.mpr a2
  push_cast at a1 a2
  unfold rv
  refine ⟨fa, ?_, ?_, fun h => ?_⟩
  · clear a2 a3 h1 h2 fa; grind
  · clear a1 a3 h1 h2 fa; grind
  · have a3 := Rat.intCast_le_intCast.mpr (a3 h)
    push_cast at a3
    clear a1 a2 h h1 h2 fa; grind

/-- The size of a word close to `-y*b/6`. -/
theorem corr_size {v : W} {y b : Rat} (y1 : 1/2^54 ≤ y) (y2 : y ≤ 1/2^26) (b1 : 1 ≤ b) (b2 : b ≤ 4)
    (n : Within (rv v + y*b/6) (46/10/2^24*(y*b/6))) :
    val v < 0 ∧ (val v).natAbs ≤ 2^140 ∧ (y ≤ 1/2^46 → (val v).natAbs < 2^103) := by
  have z1 := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ b - 1 by grind)
  have z2 := Rat.mul_nonneg (show 0 ≤ y by grind) (show 0 ≤ 4 - b by grind)
  have p0 : 0 < y*b := by grind
  have p4 : y*b ≤ 4*y := by grind
  clear z1 z2 b1 b2
  generalize y*b = p at *
  unfold Within at n
  have m : -rv v ≤ 7/40*p := by grind
  have neg : rv v < 0 := by grind
  clear n
  refine ⟨?_, ?_, fun h => ?_⟩
  · apply Rat.intCast_lt_intCast.mp
    clear m
    unfold rv at neg; push_cast; grind
  · have := natAbs_le (w := v) (B := 1/2^20) (by constructor <;> grind)
    clear m neg
    apply Rat.natCast_le_natCast.mp; push_cast; grind
  · have := natAbs_le (w := v) (B := 7/10/2^46) (by constructor <;> grind)
    clear m neg
    apply Rat.natCast_lt_natCast.mp; push_cast; grind

/-- All that is needed of the correction from `2^-26` on. -/
theorem corr_facts {a m : W} (h1 : 101 ≤ a.toNat/2^23) (h2 : a.toNat/2^23 < 114) (fm : finite m) (b1 : 1 ≤ rv m*rv m)
    (b2 : rv m*rv m ≤ 4) :
    let v := fmul (fmul (fneg 0x3e2aaaab#32) (fmul a a)) (fmul m m)
    finite v ∧ val v < 0 ∧ (val v).natAbs ≤ 2^140 ∧ (a.toNat/2^23 < 104 → (val v).natAbs < 2^103) ∧
      Within (rv v + rv a*rv a*(rv m*rv m)/6) (46/10/2^24*(rv a*rv a*(rv m*rv m)/6)) := by
  dsimp only
  obtain ⟨fa, r1, r2, r3⟩ := corr_range h1 h2
  have sq {l r : Rat} (l0 : 0 ≤ l) (hl : l ≤ rv a) (hr : rv a ≤ r) : l*l ≤ rv a*rv a ∧ rv a*rv a ≤ r*r := by
    clear r1 r2 r3 b1 b2
    have := Rat.mul_nonneg (show 0 ≤ rv a - l by grind) (show 0 ≤ rv a + l by grind)
    have := Rat.mul_nonneg (show 0 ≤ r - rv a by grind) (show 0 ≤ r + rv a by grind)
    constructor <;> grind
  obtain ⟨y1, y2⟩ := sq (by decide +kernel) r1 r2
  have y1 : 1/2^54 ≤ rv a*rv a := Rat.le_trans (by decide +kernel) y1
  have y2 : rv a*rv a ≤ 1/2^26 := Rat.le_trans y2 (by decide +kernel)
  have n := corr_near fa fm y1 (Rat.le_trans y2 (by decide +kernel)) b1 b2
  dsimp only at n
  obtain ⟨s1, s2, s3⟩ := corr_size y1 y2 b1 b2 n.2
  exact ⟨n.1, s1, s2, fun h => s3 (Rat.le_trans (sq (by decide +kernel) r1 (r3 h)).2 (by decide +kernel)), n.2⟩

theorem square_range {S : Nat} (lo : 2^23*2^23 ≤ S) (hi : S ≤ 2^24*2^24) : 1 ≤ (S:Rat)/2^46 ∧ (S:Rat)/2^46 ≤ 4 := by
  have a := Rat.natCast_le_natCast.mpr lo
  have b := Rat.natCast_le_natCast.mpr hi
  push_cast at a b
  constructor <;> grind

/-! The result. -/

/-- The sum `T` that is rounded, in units of `2^-149`. Below `2^-23` no multiple of `2^104` lies between it and the exact
square, and it is smaller. -/
theorem low_code {a : W} (h1 : 52 ≤ a.toNat/2^23) (h2 : a.toNat/2^23 < 114) :
    let e := a.toNat/2^23
    let s := 2^23 + a.toNat % 2^23
    ∃ T : Nat, (low a).toNat = round F (2^(255-2*e)) (T*2^0) ∧
      (e < 104 → T < 2^103*(s*s) ∧ ∀ n : Nat, n*2^104 < 2^103*(s*s) → n*2^104 < T) ∧
      (101 ≤ e → Within ((((T : Int) - ((2^103*(s*s) : Nat) : Int) : Int) : Rat)/2^149 + rv a*rv a*(((s*s : Nat) : Rat)/2^46)/6)
        (46/10/2^24*(rv a*rv a*(((s*s : Nat) : Rat)/2^46)/6))) := by
  dsimp only
  have lt := a.isLt
  obtain ⟨k1, k2⟩ := exponent_word h1 h2
  obtain ⟨fm, vm⟩ := significand_val a
  have s1 : 2^23 ≤ 2^23 + a.toNat % 2^23 := by omega
  have s2 : 2^23 + a.toNat % 2^23 < 2^24 := by omega
  obtain ⟨f1, f2, sum, code, big, sl, bot, top⟩ := square_words fm vm s1 s2
  obtain ⟨⟨H, hH⟩, sharp⟩ := square_sharp fm vm s1 s2
  have same := round_below s1 s2
  have mm : rv (significand a)*rv (significand a) = (((2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) : Nat) : Rat)/2^46 := square_real vm
  have lo : 2^23*2^23 ≤ (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) := Nat.mul_le_mul s1 s1
  have hi : (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
  have X : finite (fneg 0x21800000#32) ∧ val (fneg 0x21800000#32) = -2^89 := ⟨by unfold finite; decide, by decide +kernel⟩
  unfold low oddLow square twice
  have hiw : (asif_df_2prod (significand a) (significand a)).hi = fmul (significand a) (significand a) := rfl
  generalize hk : (2#32 * ((a >>> 23) - 127#32)) - 1#32 = k at *
  by_cases c : a.toNat/2^23 < 65
  · -- One scaling step does the rounding.
    rw [BitVec.ult, decide_eq_true (show a.toNat < (0x20800000#32 : W).toNat by change _ < 0x20800000; omega), cond_t]
    clear hk mm fm vm hiw X
    generalize asif_df_2prod (significand a) (significand a) = z at *
    obtain ⟨h, l⟩ := z
    dsimp only at *
    generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
    rw [Nat.mul_comm S] at sum code same
    obtain ⟨g, pr, bound, d1, d2⟩ := odd_pair f1 f2 sum code same big hH sharp
    generalize odded (asif_df_2sum l (fneg 0x21800000#32)).hi (asif_df_2sum l (fneg 0x21800000#32)).lo = o at *
    have r := scale_code (k := k) (p := 0) (q := 255-2*(a.toNat/2^23)) ⟨f1, g, pr⟩ (by omega) (by omega)
      (by rw [k2]; omega) (by omega) (by omega)
    refine ⟨(val h + val o).natAbs, ?_, fun _ => ⟨by omega, fun n hn => ?_⟩, fun h => by omega⟩
    · rw [r, ite_eq_right (by omega), Nat.add_zero]
    · have := d2 n hn
      omega
  · -- The sum of three words is rounded once, and the exponent is changed afterwards.
    rw [BitVec.ult, decide_eq_false (show ¬ a.toNat < (0x20800000#32 : W).toNat by change ¬ _ < 0x20800000; omega), cond_f]
    obtain ⟨b1, b2⟩ := square_range lo hi
    rw [← mm] at b1 b2
    have E : finite (corr a (asif_df_2prod (significand a) (significand a)).hi) ∧
        val (corr a (asif_df_2prod (significand a) (significand a)).hi) < 0 ∧
        (val (corr a (asif_df_2prod (significand a) (significand a)).hi)).natAbs ≤ 2^140 ∧
        (a.toNat/2^23 < 104 → (val (corr a (asif_df_2prod (significand a) (significand a)).hi)).natAbs < 2^103) ∧
        (101 ≤ a.toNat/2^23 → Within ((val (corr a (asif_df_2prod (significand a) (significand a)).hi) : Rat)/2^149 +
          rv a*rv a*(rv (significand a)*rv (significand a))/6)
          (46/10/2^24*(rv a*rv a*(rv (significand a)*rv (significand a))/6))) := by
      unfold corr
      by_cases big : 101 ≤ a.toNat/2^23
      · rw [BitVec.ule, decide_eq_true (by change 0x32800000 ≤ a.toNat; omega), cond_t, hiw]
        obtain ⟨n1, n2, n3, n4, n5⟩ := corr_facts big h2 fm b1 b2
        exact ⟨n1, n2, n3, n4, fun _ => n5⟩
      · rw [BitVec.ule, decide_eq_false (by change ¬ 0x32800000 ≤ a.toNat; omega), cond_f]
        exact ⟨X.1, by rw [X.2]; decide, by rw [X.2]; decide, fun _ => by rw [X.2]; decide, fun h => absurd h big⟩
    obtain ⟨g, e0, e1, e2, e3⟩ := E
    rw [mm] at e3
    generalize corr a (asif_df_2prod (significand a) (significand a)).hi = x at *
    clear hk mm fm vm hiw X same hH sharp
    generalize asif_df_2prod (significand a) (significand a) = z at *
    obtain ⟨h, l⟩ := z
    dsimp only at *
    generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
    have r := LogTools.rto_sum f1 f2 g (by omega) (by omega) (by
      have : (2:Nat)^152 ≤ 2^240 := Nat.pow_le_pow_right (by decide) (by decide)
      omega)
    dsimp only at r
    obtain ⟨-, r, -⟩ := r
    rw [ite_eq_right (by omega), Nat.add_zero] at r
    have T0 : ((val h + val l + val x).natAbs : Int) = ((2^103*S : Nat) : Int) + val x := by omega
    refine ⟨(val h + val l + val x).natAbs, ?_, fun c1 => ⟨by omega, fun n hn => ?_⟩, fun c1 => ?_⟩
    · have c1 : 126*2^23 ≤ round F 1 (val h + val l + val x).natAbs := by
        have e := round_exact F (d := 1) (i := 126*2^23) (by decide) (by decide)
        refine Nat.le_trans (Nat.le_of_eq e.symm) (round_mono F (d := 1) (by decide) (by decide) ?_)
        rw [show value F.n (126*2^23) = 2^148 by decide +kernel]; omega
      have c2 : round F 1 (val h + val l + val x).natAbs ≤ 130*2^23 := by
        have e := round_exact F (d := 1) (i := 130*2^23) (by decide) (by decide)
        refine Nat.le_trans (round_mono F (e := 1) (b := 1*value F.n (130*2^23)) (by decide) (by decide) ?_) (Nat.le_of_eq e)
        rw [show value F.n (130*2^23) = 2^152 by decide +kernel]; omega
      symm
      refine round_shift (c := round F 1 (val h + val l + val x).natAbs) rfl (by omega) ?_ ?_ ?_ (by rw [F_inf]; omega)
      all_goals rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r, k1]
      · generalize round F 1 (val h + val l + val x).natAbs = R at *
        generalize a.toNat/2^23 = e at *
        omega
      · generalize round F 1 (val h + val l + val x).natAbs = R at *
        generalize a.toNat/2^23 = e at *
        omega
      · rw [F_inf]
        generalize round F 1 (val h + val l + val x).natAbs = R at *
        generalize a.toNat/2^23 = e at *
        omega
    · have := e2 c1
      omega
    · have := e3 c1
      rwa [show (((val h + val l + val x).natAbs : Int) - ((2^103*S : Nat) : Int)) = val x by omega]

end AsIf.Logcosh
