import AsIfReal.TgammaDrive
import AsIf.MathCore.TgammaRuns

/-! What the sweeps prove about the values: `Clear` at every input that is not listed. -/

namespace AsIfReal.Tgamma
open AsIf AsIf.Tgamma AsIf.Poly AsIf.Sweep AsIf.EFT.Lane AsIfReal.Erf

set_option maxRecDepth 10000

variable {α : Type} {l : List ℤ} {e : ℕ} {f g : ℝ → ℝ}

/-- `v` is far from the midpoints, by `need/2^60` relative. -/
def Clear (need : ℕ) (v : ℝ) : Prop := ∃ Q : ℤ, FarAt need (Q-150).toNat (v*2^Q)

theorem Clear.nat {need Q low : ℕ} {v Y : ℝ} (h : FarAt need low Y) (e : low = Q-150) (hY : Y = v*2^Q) : Clear need v := by
  refine ⟨Q, ?_⟩
  rw [show ((Q:ℤ)-150).toNat = low by omega, zpow_natCast, ← hY]
  exact h

theorem plain_clear {h : Plain} {F : ℝ → ℝ} {ν P : ℕ} (hl : Near l e fun w => 2^P*F w*past h.third w) (fits : h.fits ν P = true)
    (run : h.run l e = true) {N : ℕ} (hN : h.Covers N) : h.Lists N ∨ Clear (h.part N).1 (F ((N:ℝ)/2^ν - 1)) := by
  simp only [Plain.fits, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at fits
  obtain ⟨⟨eν, hδ⟩, low⟩ := fits
  refine (plain_far hl run hN).imp id fun r => ?_
  rw [eν] at r
  refine Clear.nat r low ?_
  have w0 : 0 < past h.third ((N:ℝ)/2^ν - 1) := by
    have : (0:ℝ) ≤ (N:ℝ)/2^ν := by positivity
    unfold past
    cases h.third
    · exact one_pos
    · rw [Bool.cond_true]; linarith
  rw [mul_div_assoc, div_self w0.ne', mul_one, div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hδ]
  ring

/-! ### The families without a pole -/

theorem edge_clear {neg : Bool} {s : ℕ} {h : Plain} (hs : 1 ≤ s) (hn : neg = true → 2 ≤ s) (top : s ≤ 119) (run : edgeRun neg s h = true)
    {N : ℕ} (hN : h.Covers N) {d : ℝ} (hd : d = ((2^23+N : ℕ) : ℝ)/2^(23+s)) : h.Lists N ∨ Clear (h.part N).1 (amp0 neg d/d) := by
  simp only [edgeRun, Bool.and_eq_true] at run
  obtain ⟨⟨fits, third⟩, run⟩ := run
  obtain ⟨l, e, q, near⟩ := gives_edge (α := Bool) neg hs hn fun l e => h.run l e
  have near : Near l e fun w => 2^(119-s)*(amp0 neg ((3+w)/2^(s+1))/((3+w)/2^(s+1)))*past h.third w := by
    refine near.congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 3 by decide) hw).1
    push_cast at b
    rw [third, past, Bool.cond_true, show 120 = 119-s+(s+1) by omega, pow_add _ (119-s)]
    field_simp
  have r := plain_clear near fits (q.symm.trans run) hN
  have e : (3 + ((N:ℝ)/2^22 - 1))/2^(s+1) = d := by
    rw [hd, show 23+s = 22+(s+1) by omega, pow_add _ 22]; push_cast; field_simp; ring
  simp only [e] at r
  exact r

theorem half_near : Gives (α := α) (part 1 0 25 (ref false) 0) fun w => 2^120*refl false (w/2) :=
  (gives_part (ref_near false) 1 25 (c := 0) (by norm_num)).congr fun w _ => by simp

theorem first_clear {h : Plain} (run : firstRun h = true) {N : ℕ} (hN : h.Covers N) {x : ℝ} (hx : x = ((2^23+N : ℕ) : ℝ)/2^23) :
    h.Lists N ∨ Clear (h.part N).1 (refl false (x-3/2)/x) := by
  simp only [firstRun, Bool.and_eq_true] at run
  obtain ⟨⟨fits, third⟩, run⟩ := run
  obtain ⟨l, e, q, near⟩ := half_near (α := Bool) fun l e => h.run l e
  have near : Near l e fun w => 2^119*(refl false (w/2)/((3+w)/2))*past h.third w := by
    refine near.congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 3 by decide) hw).1
    push_cast at b
    rw [third, past, Bool.cond_true]
    field_simp
  have r := plain_clear near fits (q.symm.trans run) hN
  have e : (3 + ((N:ℝ)/2^22 - 1))/2 = x := by rw [hx]; push_cast; field_simp; ring
  have e' : ((N:ℝ)/2^22 - 1)/2 = x - 3/2 := by rw [← e]; ring
  simp only [e, e'] at r
  exact r

/-- `Γ(n+2+d)` from `Γ(2+d)`. -/
noncomputable def up : ℕ → ℝ → ℝ
  | 0, d => refl false (d-1/2)
  | n+1, d => (n+2+d)*up n d

theorem factors_up (rs : List ℕ) (m : ℕ) (w : ℝ) :
    up m ((1+w)/2)*factors rs (2*m+5) w*2^rs.sum = 2^rs.length*up (m+rs.length) ((1+w)/2) := by
  induction rs generalizing m with
  | nil => simp [factors]
  | cons r rs ih =>
    have := ih (m+1)
    rw [show 2*(m+1)+5 = 2*m+5+2 by omega, show m+1+rs.length = m+(r::rs).length by simp; omega] at this
    have e : up m ((1+w)/2)*factors (r::rs) (2*m+5) w*2^(r::rs).sum = 2*(up (m+1) ((1+w)/2)*factors rs (2*m+5+2) w*2^rs.sum) := by
      simp only [factors, up, List.sum_cons]
      push_cast
      rw [pow_add]
      field_simp
      ring
    rw [e, this, List.length_cons, pow_succ]; ring

theorem high_clear {rs : List ℕ} {ν : ℕ} {h : Plain} (run : highRun rs ν h = true) {N : ℕ} (hN : h.Covers N) {d : ℝ}
    (hd : d = (N:ℝ)/2^(ν+1)) : h.Lists N ∨ Clear (h.part N).1 (up rs.length d) := by
  simp only [highRun, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true'] at run
  obtain ⟨⟨⟨sum, fits⟩, third⟩, run⟩ := run
  obtain ⟨l, e, q, near⟩ := (half_near (α := Bool)).bind (fun l e h => gives_climb rs 5 h) fun l e => h.run l e
  have near : Near l e fun w => 2^(120+rs.length-rs.sum)*up rs.length ((1+w)/2)*past h.third w := by
    refine near.congr fun w _ => ?_
    have f := factors_up rs 0 w
    rw [third, past, Bool.cond_false, mul_one]
    have P : (0:ℝ) < 2^rs.sum := by positivity
    refine mul_right_cancel₀ P.ne' ?_
    have p : (2:ℝ)^(120+rs.length-rs.sum)*2^rs.sum = 2^120*2^rs.length := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel sum]
    have u : up 0 ((1+w)/2) = refl false (w/2) := by simp only [up]; congr 1; ring
    rw [Nat.zero_add, Nat.zero_add, u] at f
    linear_combination (2^120)*f - up rs.length ((1+w)/2)*p
  have r := plain_clear near fits (q.symm.trans run) hN
  have e : (1 + ((N:ℝ)/2^ν - 1))/2 = d := by rw [hd, pow_succ]; field_simp; ring
  simp only [e] at r
  exact r

/-! ### Next to the poles -/

theorem far_clear {h : Side} (run : h.runFar = true) {N : ℕ} (hN : h.far.Covers N) {d : ℝ} (hd : d = ((2^(h.g-2)+N : ℕ) : ℝ)/2^h.g) :
    h.far.Lists N ∨ Clear (h.far.part N).1 (amp h.neg h.k d/d) := by
  simp only [Side.runFar, Bool.and_eq_true, Nat.ble_eq] at run
  obtain ⟨⟨⟨fits, g4⟩, third⟩, run⟩ := run
  obtain ⟨l, e, q, near⟩ := gives_pole (α := Bool) h.neg true h.k fun l e => h.far.run l e
  have near : Near l e fun w => 2^(117+gain h.k)*(amp h.neg h.k ((3+w)/8)/((3+w)/8))*past h.far.third w := by
    refine near.congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 3 by decide) hw).1
    push_cast at b
    rw [third, past, Bool.cond_true, corner, Bool.cond_true, show 120+gain h.k = 117+gain h.k+3 by omega, pow_add _ (117+gain h.k)]
    push_cast
    field_simp; norm_num
  have r := plain_clear near fits (q.symm.trans run) hN
  have e : (3 + ((N:ℝ)/2^(h.g-3) - 1))/8 = d := by
    obtain ⟨m, hm⟩ : ∃ m, h.g = m+3 := ⟨h.g-3, by omega⟩
    rw [hd, hm, show m+3-2 = m+1 by omega, Nat.add_sub_cancel, pow_add]; push_cast; rw [pow_succ]; field_simp; ring
  simp only [e] at r
  exact r

theorem mid_clear {h : Side} (run : h.runMid = true) {N : ℕ} (hN : h.mid.Covers N) {d : ℝ} (hd : d = ((2^(h.g-3)+N : ℕ) : ℝ)/2^h.g) :
    h.mid.Lists N ∨ Clear (h.mid.part N).1 (amp h.neg h.k d/d) := by
  simp only [Side.runMid, Bool.and_eq_true, Nat.ble_eq] at run
  obtain ⟨⟨⟨fits, g4⟩, third⟩, run⟩ := run
  obtain ⟨l, e, q, near⟩ := (gives_pole (α := Bool) h.neg false h.k).bind (fun l e a => gives_part a 1 25 (c := 1) (by norm_num))
    fun l e => h.mid.run l e
  have near : Near l e fun w => 2^(116+gain h.k)*(amp h.neg h.k ((3+w)/16)/((3+w)/16))*past h.mid.third w := by
    refine near.congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 3 by decide) hw).1
    push_cast at b
    have e : ((corner false:ℕ):ℝ) + (w + ((1:ℤ):ℝ))/2^1 = (3+w)/2 := by simp only [corner, Bool.cond_false]; push_cast; ring
    rw [e, show (3+w)/2/8 = (3+w)/16 by ring, third, past, Bool.cond_true, show 120+gain h.k = 116+gain h.k+4 by omega, pow_add _ (116+gain h.k)]
    field_simp; norm_num
  have r := plain_clear near fits (q.symm.trans run) hN
  have e : (3 + ((N:ℝ)/2^(h.g-4) - 1))/16 = d := by
    obtain ⟨m, hm⟩ : ∃ m, h.g = m+4 := ⟨h.g-4, by omega⟩
    rw [hd, hm, show m+4-3 = m+1 by omega, Nat.add_sub_cancel, pow_add]; push_cast; rw [pow_succ]; field_simp; ring
  simp only [e] at r
  exact r

/-! ### Rings -/

/-- At the ring `s` a branch holds `2^P*A(d)` for `d` up to twice this. -/
noncomputable def span (g s : ℕ) : ℝ := 2^(min s (g-3))/2^g

def Good (s : ℕ) (b : Branch) (A : ℝ → ℝ) : Prop := Near b.l b.e fun w => 2^b.P*A ((1+w)*span b.g s)

/-- The branches of the sides `(g, need)`, whose functions are `A 0, A 1, ...`. -/
def Inv (s : ℕ) : List Branch → List (ℕ × ℕ) → (ℕ → ℝ → ℝ) → Prop
  | [], [], _ => True
  | b::B, p::G, A => b.g = p.1 ∧ b.need = p.2 ∧ Good s b (A 0) ∧ Inv s B G fun i => A (i+1)
  | _, _, _ => False

/-- `Fn` of a ring stands for `2^Q*A(d)/d`. -/
def Stands (h : Ring) (s : ℕ) (F : Fn) (p : ℕ × ℕ) (A : ℝ → ℝ) : Prop := F.need = p.2 ∧ ∃ Q a, F.low = Q-150 ∧ Near F.L F.e a ∧
  ∀ w, |w| ≤ 1 → ∀ d : ℝ, d = (2+w)*2^s/2^p.1 → F.C*2^h.T/((2+w)*2^s) + a w/2^h.δ = A d/d*2^Q

theorem near_sub {a : ℤ} {l : List ℤ} (h : Near (a::l) e f) (c : ℤ) : Near ((a - c)::l) e fun w => f w - c := fun w hw => by
  have := h w hw
  simp only [ev] at this ⊢
  push_cast
  rw [show (a:ℝ) - c + w*ev l w - (f w - c) = a + w*ev l w - f w by ring]
  exact this

theorem least_eq (l : List ℤ) (F : ℤ → α) : ∃ v, least l F = F v := by
  induction l generalizing F with
  | nil => exact ⟨0, rfl⟩
  | cons a l ih =>
    obtain ⟨v, h⟩ := ih fun q => mulAdd a (-1) q F
    exact ⟨a + -1*v, h.trans (mulAdd_eq ..)⟩

theorem fns_sound {h : Ring} {s : ℕ} (fit : h.r+s ≤ h.T+h.δ) {B : List Branch} {G : List (ℕ × ℕ)} {A : ℕ → ℝ → ℝ}
    (inv : Inv (s+1) B G A) {F : List Fn → Bool} (run : h.fns s B F = true) :
    ∃ Fs, F Fs = true ∧ ∀ q (hq : q < G.length), (∀ j (hj : j < G.length), j ≤ q → s+4 ≤ G[j].1) →
      ∃ v, Fs[q]? = some v ∧ Stands h s v G[q] (A q) := by
  induction B generalizing G A F with
  | nil =>
    cases G with
    | nil => exact ⟨[], run, fun q hq => by simp at hq⟩
    | cons p G => exact inv.elim
  | cons b B ih =>
    cases G with
    | nil => exact inv.elim
    | cons p G =>
      obtain ⟨eg, en, good, inv⟩ := inv
      have shape : h.fns s (b::B) F = cond (Nat.ble (s+4) b.g) (Nat.ble (b.g+h.δ) (h.r+b.P+s) && least b.l fun m =>
        forceNat (m.toNat/2^(h.T+h.δ-(h.r+s))) fun C => part 1 0 h.K b.l b.e fun l e => List.rec (motive := fun _ => Bool) false (fun a l _ =>
        mulAdd a (-1) ((C*2^(h.T+h.δ-(h.r+s)) : Nat) : Int) fun a => divide 1 2 h.r (a::l) e fun l e =>
        forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => h.fns s B fun Fs => F (⟨C, l, e, b.need, low⟩::Fs)) l) (F []) := rfl
      rw [shape] at run
      cases c : Nat.ble (s+4) b.g with
      | false =>
        rw [c, Bool.cond_false] at run
        refine ⟨[], run, fun q hq all => ?_⟩
        have := all 0 (Nat.succ_pos _) (Nat.zero_le _)
        rw [List.getElem_cons_zero, ← eg, ← Nat.ble_eq, c] at this
        exact Bool.noConfusion this
      | true =>
        have g4 := Nat.ble_eq.mp c
        rw [c, Bool.cond_true, Bool.and_eq_true, Nat.ble_eq] at run
        obtain ⟨hQ, run⟩ := run
        obtain ⟨m, hm⟩ := least_eq b.l fun m =>
          forceNat (m.toNat/2^(h.T+h.δ-(h.r+s))) fun C => part 1 0 h.K b.l b.e fun l e => List.rec (motive := fun _ => Bool) false (fun a l _ =>
          mulAdd a (-1) ((C*2^(h.T+h.δ-(h.r+s)) : Nat) : Int) fun a => divide 1 2 h.r (a::l) e fun l e =>
          forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => h.fns s B fun Fs => F (⟨C, l, e, b.need, low⟩::Fs)) l
        rw [hm, forceNat_eq] at run
        generalize m.toNat/2^(h.T+h.δ-(h.r+s)) = C at run
        obtain ⟨l, e, q, near⟩ := gives_part (α := Bool) good 1 h.K (c := 0) (by norm_num) fun l e =>
          List.rec (motive := fun _ => Bool) false (fun a l _ => mulAdd a (-1) ((C*2^(h.T+h.δ-(h.r+s)) : Nat) : Int) fun a =>
          divide 1 2 h.r (a::l) e fun l e =>
          forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => h.fns s B fun Fs => F (⟨C, l, e, b.need, low⟩::Fs)) l
        rw [q] at run
        cases l with
        | nil => exact Bool.noConfusion run
        | cons a l =>
          change mulAdd a (-1) ((C*2^(h.T+h.δ-(h.r+s)) : Nat) : Int) (fun a => divide 1 2 h.r (a::l) e fun l e =>
            forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => h.fns s B fun Fs => F (⟨C, l, e, b.need, low⟩::Fs)) = true at run
          rw [mulAdd_eq, show a + -1*((C*2^(h.T+h.δ-(h.r+s)) : ℕ) : ℤ) = a - ((C*2^(h.T+h.δ-(h.r+s)) : ℕ) : ℤ) by ring] at run
          obtain ⟨l', e', q, near⟩ := gives_divide (α := Bool) (near_sub near ((C*2^(h.T+h.δ-(h.r+s)) : ℕ) : ℤ)) (.inl rfl)
            (show 2 ≤ 2 by decide) h.r fun l e => forceNat (h.r+b.P+s-(b.g+h.δ)-150) fun low => h.fns s B fun Fs => F (⟨C, l, e, b.need, low⟩::Fs)
          rw [q, forceNat_eq] at run
          obtain ⟨Fs, hF, rest⟩ := ih inv run
          refine ⟨_, hF, fun q hq all => ?_⟩
          cases q with
          | succ q =>
            exact rest q (by simpa using hq) fun j hj le => all (j+1) (by simpa using hj) (by omega)
          | zero =>
            refine ⟨_, rfl, en, h.r+b.P+s-(b.g+h.δ), _, rfl, near, fun w hw d hd => ?_⟩
            rw [List.getElem_cons_zero, ← eg] at hd
            have bw := (width_pos (show 2 ≤ 2 by decide) hw).1
            push_cast at bw
            have sp : span b.g (s+1) = 2^(s+1)/2^b.g := by rw [span, Nat.min_eq_left (by omega)]
            have arg : (1 + (w + ((0:ℤ):ℝ))/2^1)*span b.g (s+1) = d := by rw [sp, hd, pow_succ]; push_cast; ring
            rw [arg]
            have E1 : (2:ℝ)^(h.T+h.δ-(h.r+s))*2^h.r*2^s = 2^h.T*2^h.δ := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            have E2 : (2:ℝ)^(h.r+b.P+s-(b.g+h.δ))*2^b.g*2^h.δ = 2^h.r*2^b.P*2^s := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
            have D : (0:ℝ) < 2^h.δ := by positivity
            have S0 : (0:ℝ) < 2^s := by positivity
            have G0 : (0:ℝ) < 2^b.g := by positivity
            generalize A 0 d = y
            subst hd
            push_cast
            rw [one_mul, div_add_div _ _ (by positivity) (by positivity), div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
            have k1 : (C:ℝ)*2^h.T*2^h.δ = C*((2:ℝ)^(h.T+h.δ-(h.r+s))*2^h.r*2^s) := by rw [E1]; ring
            generalize (2:ℝ)^(h.T+h.δ-(h.r+s)) = X at *
            generalize (2:ℝ)^(h.r+b.P+s-(b.g+h.δ)) = Y at *
            generalize (2:ℝ)^h.T = u1 at *
            generalize (2:ℝ)^h.δ = u2 at *
            generalize (2:ℝ)^h.r = u3 at *
            generalize (2:ℝ)^s = u4 at *
            generalize (2:ℝ)^b.g = u5 at *
            generalize (2:ℝ)^b.P = u6 at *
            generalize 2 + w = z at *
            have : (u3*(u6*y - (C*X))/z) = u3*(u6*y - C*X)/z := rfl
            field_simp
            have k2 : u1*u2 = X*u3*u4 := E1.symm
            linear_combination (C:ℝ)*k2 - y*E2

theorem close_sound {h : Ring} {s t : ℕ} (st : s ≤ t) {B : List Branch} {G : List (ℕ × ℕ)} (top : ∀ p ∈ G, p.1 ≤ t+3) {A : ℕ → ℝ → ℝ} (inv : Inv t B G A)
    {F : List Branch → Bool} (run : h.close s B F = true) : ∃ B', F B' = true ∧ Inv s B' G A := by
  induction B generalizing G A F with
  | nil =>
    cases G with
    | nil => exact ⟨[], run, trivial⟩
    | cons p G => exact inv.elim
  | cons b B ih =>
    cases G with
    | nil => exact inv.elim
    | cons p G =>
      obtain ⟨eg, en, good, inv⟩ := inv
      have gt : b.g ≤ t+3 := eg ▸ top p List.mem_cons_self
      have top : ∀ p ∈ G, p.1 ≤ t+3 := fun p h => top p (List.mem_cons_of_mem _ h)
      change cond (Nat.ble (s+4) b.g) (forceNat (b.g-(s+3)) fun m => diff 1 (2^m) fun c => part m c h.K' b.l b.e fun l e =>
        h.close s B fun B => F (⟨b.g, b.P, b.need, l, e⟩::B)) (h.close s B fun B => F (b::B)) = true at run
      cases c : Nat.ble (s+4) b.g with
      | false =>
        rw [c, Bool.cond_false] at run
        obtain ⟨B', hF, inv'⟩ := ih top inv run
        refine ⟨_, hF, eg, en, ?_, inv'⟩
        have g4 : ¬ s+4 ≤ b.g := fun h => by rw [Nat.ble_eq.mpr h] at c; exact Bool.noConfusion c
        have : span b.g s = span b.g t := by unfold span; congr 2; omega
        unfold Good
        rw [this]; exact good
      | true =>
        have g4 := Nat.ble_eq.mp c
        obtain ⟨m, hm⟩ : ∃ m, m = b.g-(s+3) := ⟨_, rfl⟩
        rw [c, Bool.cond_true, forceNat_eq, ← hm, diff_eq] at run
        have P : (0:ℝ) < 2^m := by positivity
        have P1 : 1 ≤ 2^m := Nat.one_le_two_pow
        obtain ⟨l, e, q, near⟩ := gives_part (α := Bool) good m h.K' (c := ((1:ℕ):ℤ) - ((2^m : ℕ):ℤ)) (by
          have P1 : (1:ℤ) ≤ 2^m := by exact_mod_cast P1
          rw [abs_of_nonpos (by push_cast; omega)]; push_cast; omega) fun l e =>
          h.close s B fun B => F (⟨b.g, b.P, b.need, l, e⟩::B)
        rw [q] at run
        obtain ⟨B', hF, inv'⟩ := ih top inv run
        refine ⟨_, hF, eg, en, near.congr fun w _ => ?_, inv'⟩
        have s1 : span b.g t = 2^m*span b.g s := by
          rw [span, span, Nat.min_eq_right (by omega), Nat.min_eq_left (by omega), show b.g - 3 = m + s by omega, pow_add]; ring
        change 2^b.P*A 0 _ = 2^b.P*A 0 _
        rw [s1]
        congr 2; push_cast; field_simp; ring

theorem ring_far {h : Ring} {s : ℕ} {B : List Branch} {G : List (ℕ × ℕ)} {A : ℕ → ℝ → ℝ} (inv : Inv (s+1) B G A)
    (run : h.run s B = true) {q : ℕ} (hq : q < G.length) (all : ∀ j (hj : j < G.length), j ≤ q → s+4 ≤ G[j].1)
    {n : ℕ} (hn : n < 2^s) {d : ℝ} (hd : d = ((2^s+n : ℕ) : ℝ)/2^G[q].1) : Listed h.k h.S q n ∨ Clear G[q].2 (A q d/d) := by
  simp only [Ring.run, Bool.and_eq_true, Nat.ble_eq] at run
  obtain ⟨⟨⟨⟨E1, κk⟩, ks⟩, fit⟩, run⟩ := run
  obtain ⟨Fs, run, fns⟩ := fns_sound fit inv run
  obtain ⟨v, hv, need, Q, a, low, near, eq⟩ := fns q hq all
  obtain ⟨cb, cok, cw, cB, cE, run⟩ := mkComb_sound run
  obtain ⟨u, uk, uw, u2, -, uτ, run⟩ := mkLanes_sound run
  have r := node_far (T := h.T) uk (cb := cb) (one := Nat.beq h.κ 0) (fun _ => ⟨by rw [uτ]; exact cok, fun o => by
      rw [Nat.beq_eq] at o; rw [cB, cE, o]; exact ⟨rfl, E1⟩, by rw [cB, u2, ← pow_add, Nat.sub_add_cancel κk], by rw [cw, uw]⟩)
    (fun h => Bool.noConfusion h) (by rw [Nat.zero_add, pow_succ]; omega) run (n := n) (by rw [u2, ← pow_add, Nat.sub_add_cancel ks]; exact hn) hv near
  rw [u2] at r
  refine r.imp id fun r => ?_
  rw [need, Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.sub_add_cancel ks] at r
  refine Clear.nat r low ?_
  have S0 : (0:ℝ) < 2^s := by positivity
  have w1 : |(n:ℝ)/2^s - 1| ≤ 1 := by
    have : (n:ℝ) ≤ 2^s := by exact_mod_cast hn.le
    have : (n:ℝ)/2^s ≤ 1 := by rw [div_le_one S0]; exact this
    have : (0:ℝ) ≤ (n:ℝ)/2^s := by positivity
    rw [abs_le]; constructor <;> linarith
  have e : (2 + ((n:ℝ)/2^s - 1))*2^s = ((2^s+n : ℕ) : ℝ) := by push_cast; field_simp; ring
  have := eq _ w1 d (by rw [e, hd])
  rw [e] at this
  exact this

theorem branches_sound {neg : Bool} {S : List (ℕ × ℕ)} {k s : ℕ} (hS : ∀ p ∈ S, 3 ≤ p.1 ∧ p.1 ≤ s+3)
    (near : Near l e fun w => 2^(120+gain k)*amp neg k ((corner false + w)/8)) {F : List Branch → Bool}
    (run : branches neg S k l e F = true) : ∃ B, F B = true ∧ Inv s B S fun i => amp neg (k+1+i) := by
  induction S generalizing k l e F with
  | nil => exact ⟨[], run, trivial⟩
  | cons p S ih =>
    change descend neg false k l e (fun l e => forceNat (120 + gain (k+1)) fun P => branches neg S (k+1) l e fun B =>
      F (⟨p.1, P, p.2, l, e⟩::B)) = true at run
    obtain ⟨l', e', q, near'⟩ := gives_descend (α := Bool) neg false k near (fun _ => rfl) fun l e => forceNat (120 + gain (k+1)) fun P =>
      branches neg S (k+1) l e fun B => F (⟨p.1, P, p.2, l, e⟩::B)
    rw [q, forceNat_eq] at run
    obtain ⟨B, hF, inv⟩ := ih (fun p h => hS p (List.mem_cons_of_mem _ h)) near' run
    refine ⟨_, hF, rfl, rfl, near'.congr fun w _ => ?_, ?_⟩
    · obtain ⟨g3, gs⟩ := hS p List.mem_cons_self
      have : span p.1 s = 1/8 := by
        obtain ⟨m, hm⟩ : ∃ m, p.1 = m+3 := ⟨p.1-3, by omega⟩
        rw [span, hm, Nat.add_sub_cancel, Nat.min_eq_right (by omega), pow_add]
        field_simp; norm_num
      change _ = 2^(120+gain (k+1))*amp neg (k+1+0) ((1+w)*span p.1 s)
      rw [this, corner, Bool.cond_false]
      congr 2; push_cast; ring
    · convert inv using 3
      omega

theorem rings_clear {R : List Ring} {s : ℕ} (s21 : s ≤ 21) {B : List Branch} {G : List (ℕ × ℕ)} (top : ∀ p ∈ G, p.1 ≤ 24) {A : ℕ → ℝ → ℝ} (inv : Inv 21 B G A)
    (run : rings R s B = true) {i : ℕ} {h : Ring} (hi : R[i]? = some h) {s' : ℕ} (hs : s = s'+1+i) {q : ℕ} (hq : q < G.length)
    (all : ∀ j (hj : j < G.length), j ≤ q → s'+4 ≤ G[j].1) {n : ℕ} (hn : n < 2^s') {d : ℝ} (hd : d = ((2^s'+n : ℕ) : ℝ)/2^G[q].1) :
    Listed h.k h.S q n ∨ Clear G[q].2 (A q d/d) := by
  induction R generalizing s i with
  | nil => simp at hi
  | cons r R ih =>
    change (Nat.blt 0 s && (r.close s B fun B => r.run (s-1) B) && forceNat (s-1) fun s => rings R s B) = true at run
    rw [forceNat_eq] at run
    simp only [Bool.and_eq_true, Nat.blt_eq] at run
    obtain ⟨⟨s0, here⟩, more⟩ := run
    cases i with
    | zero =>
      obtain rfl : r = h := by simpa using hi
      obtain ⟨B', run, inv'⟩ := close_sound s21 top inv here
      obtain rfl : s = s'+1 := by omega
      exact ring_far inv' run hq all hn hd
    | succ i => exact ih (by omega) more (by simpa using hi) (by omega)

/-- **The rings** for the poles `-1, -2, ...` on one side. -/
theorem ringsOk_clear {neg : Bool} {G : List (ℕ × ℕ)} {R : List Ring} (len : R.length ≤ 21) {a c : ℕ} (run : ringsOk neg G R a c = true) {i : ℕ} (ai : a ≤ i)
    (ic : i < a+c) {h : Ring} (hi : R[i]? = some h) {s : ℕ} (hs : R.length = s+1+i) {q : ℕ} (hq : q < G.length)
    (all : ∀ j (hj : j < G.length), j ≤ q → s+4 ≤ G[j].1) {n : ℕ} (hn : n < 2^s) {d : ℝ} (hd : d = ((2^s+n : ℕ) : ℝ)/2^G[q].1) :
    Listed h.k h.S q n ∨ Clear G[q].2 (amp neg (q+1) d/d) := by
  simp only [ringsOk, ringsRun, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at run
  obtain ⟨hS, run⟩ := run
  obtain ⟨l, e, q', near⟩ := gives_root (α := Bool) neg false fun l e => branches neg G 0 l e fun B => rings ((R.drop a).take c) (R.length-a) B
  rw [q'] at run
  obtain ⟨B, run, inv⟩ := branches_sound (k := 0) (s := 21) hS near run
  have := rings_clear (by omega) (fun p h => (hS p h).2) inv run (i := i-a) (h := h)
    (by rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' ai]; exact hi) (s' := s) (by omega) hq all hn hd
  rwa [show 0+1+q = q+1 by omega] at this

/-! ### Small arguments -/

/-- The function of a binade: `2^(85-s)*A₀(d)/d`. -/
def Belongs (F : Fn) (b : Binade) : Prop := F.C = 1 ∧ F.need = b.need ∧ F.low = 0 ∧ ∃ a, Near F.L F.e a ∧
  ∀ w, |w| ≤ 1 → ∀ d : ℝ, d = (3+w)/2^(b.s+1) → 2^108/((3+w)*2^22) + a w/2^36 = amp0 b.neg d/d*2^((85:ℤ)-b.s)

theorem poly_sound {b : Binade} (hs : 7 ≤ b.s) (near : Near l e fun w => 2^120*amp0 b.neg ((1 + w)/64)) {F : Fn → Bool}
    (run : b.poly l e F = true) : ∃ v, F v = true ∧ Belongs v b := by
  have c : |((3:ℕ):ℤ) - ((2^(b.s-5) : ℕ) : ℤ)| + 1 ≤ 2^(b.s-5) := by
    have p2 : (4:ℤ) ≤ 2^(b.s-5) := by
      calc (4:ℤ) = 2^2 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast
    generalize (2:ℤ)^(b.s-5) = p at *
    have : |(3:ℤ) - p| ≤ p - 1 := by rw [abs_le]; constructor <;> omega
    linarith
  unfold Binade.poly at run
  rw [diff_eq] at run
  obtain ⟨l, e, q, near⟩ := gives_part (α := Bool) near (b.s-5) 7 c fun l e => List.rec (motive := fun _ => Bool) false (fun a l _ =>
    mulAdd a (-1) ((2^120 : Nat) : Int) fun a => divide 1 3 2 (a::l) e fun l e => F ⟨1, l, e, b.need, 0⟩) l
  rw [q] at run
  cases l with
  | nil => exact Bool.noConfusion run
  | cons a l =>
    change mulAdd a (-1) ((2^120 : Nat) : Int) (fun a => divide 1 3 2 (a::l) e fun l e => F ⟨1, l, e, b.need, 0⟩) = true at run
    rw [mulAdd_eq, show a + -1*((2^120 : ℕ) : ℤ) = a - ((2^120 : ℕ) : ℤ) by ring] at run
    obtain ⟨l', e', q, near⟩ := gives_divide (α := Bool) (near_sub near ((2^120 : ℕ) : ℤ)) (.inl rfl)
      (show 2 ≤ 3 by decide) 2 fun l e => F ⟨1, l, e, b.need, 0⟩
    rw [q] at run
    refine ⟨_, run, rfl, rfl, rfl, _, near, fun w hw d hd => ?_⟩
    have b3 := (width_pos (show 2 ≤ 3 by decide) hw).1
    push_cast at b3
    obtain ⟨m, hm⟩ : ∃ m, b.s = m+5 := ⟨b.s-5, by omega⟩
    have arg : (1 + (w + ((((3:ℕ):ℤ) - ((2^(b.s-5) : ℕ) : ℤ) : ℤ) : ℝ))/2^(b.s-5))/64 = d := by
      rw [hd, hm, Nat.add_sub_cancel, show m+5+1 = m+6 by omega, pow_add]; push_cast; field_simp; ring
    rw [arg]
    have z : (2:ℝ)^((85:ℤ)-b.s) = 2^86/2^(b.s+1) := by
      rw [eq_div_iff (by positivity), ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; congr 1; push_cast; ring
    rw [z]
    generalize amp0 b.neg d = y
    subst hd
    push_cast
    field_simp
    ring

theorem gather_sound {p n : List ℤ} {ep en : ℕ} (hp : Near p ep fun w => 2^120*amp0 false ((1 + w)/64))
    (hn : Near n en fun w => 2^120*amp0 true ((1 + w)/64)) {bs : List Binade} (hs : ∀ b ∈ bs, 7 ≤ b.s) {F : List Fn → Bool}
    (run : gather p ep n en bs F = true) : ∃ Fs, F Fs = true ∧ ∀ (q : ℕ) b, bs[q]? = some b → ∃ v, Fs[q]? = some v ∧ Belongs v b := by
  induction bs generalizing F with
  | nil => exact ⟨[], run, by simp⟩
  | cons b bs ih =>
    change b.poly (cond b.neg n p) (cond b.neg en ep) (fun v => gather p ep n en bs fun Fs => F (v::Fs)) = true at run
    have near : Near (cond b.neg n p) (cond b.neg en ep) fun w => 2^120*amp0 b.neg ((1 + w)/64) := by
      cases b.neg
      · exact hp
      · exact hn
    obtain ⟨v, run, bel⟩ := poly_sound (hs b List.mem_cons_self) near run
    obtain ⟨Fs, hF, rest⟩ := ih (fun b h => hs b (List.mem_cons_of_mem _ h)) run
    refine ⟨_, hF, fun q c hc => ?_⟩
    cases q with
    | zero => obtain rfl : b = c := by simpa using hc
              exact ⟨v, rfl, bel⟩
    | succ q => exact rest q c (by simpa using hc)

theorem polar_clear {κ E o : ℕ} {bs : List Binade} {m i : ℕ} {S : List Skips} (hs : ∀ b ∈ bs, 7 ≤ b.s) (run : polar κ E o bs m i S = true)
    {n : ℕ} (hn : n < m*2^16) {q : ℕ} {b : Binade} (hb : bs[q]? = some b) {d : ℝ} (hd : d = ((2^23+(i*2^16+n) : ℕ) : ℝ)/2^(23+b.s)) :
    Listed 16 S q n ∨ Clear b.need (amp0 b.neg d/d) := by
  simp only [polar, Bool.and_eq_true, Nat.ble_eq] at run
  obtain ⟨⟨κ16, i128⟩, run⟩ := run
  obtain ⟨p, ep, qp, hp⟩ := gives_small (α := Bool) false fun p ep => small true fun n en => gather p ep n en bs fun Fs =>
    mkComb 100 63 108 κ E fun cb => mkLanes 100 16 o 63 60 fun u => u.node cb true false (2^(16-κ)) (2^23) 6 36 Fs m i S
  rw [qp] at run
  obtain ⟨n', en, qn, hn'⟩ := gives_small (α := Bool) true fun n en => gather p ep n en bs fun Fs =>
    mkComb 100 63 108 κ E fun cb => mkLanes 100 16 o 63 60 fun u => u.node cb true false (2^(16-κ)) (2^23) 6 36 Fs m i S
  rw [qn] at run
  obtain ⟨Fs, run, all⟩ := gather_sound hp hn' hs run
  obtain ⟨v, hv, C1, need, low, a, near, eq⟩ := all q b hb
  obtain ⟨cb, cok, cw, cB, cE, run⟩ := mkComb_sound run
  obtain ⟨u, uk, uw, u2, -, uτ, run⟩ := mkLanes_sound run
  have r := node_far (T := 108) uk (cb := cb) (one := false) (fun _ => ⟨by rw [uτ]; exact cok, fun o => Bool.noConfusion o,
      by rw [cB, u2, ← pow_add, Nat.sub_add_cancel κ16], by rw [cw, uw]⟩)
    (fun h => Bool.noConfusion h) (by omega) run (n := n) (by rw [u2]; exact hn) hv near
  rw [u2] at r
  refine r.imp id fun r => ⟨(85:ℤ)-b.s, ?_⟩
  rw [need, low, C1] at r
  rw [show ((85:ℤ)-b.s-150).toNat = 0 by omega]
  have w1 : |((i*2^16+n : ℕ) : ℝ)/2^(6+16) - 1| ≤ 1 := by
    have : ((i*2^16+n : ℕ) : ℝ) ≤ 2^23 := by exact_mod_cast (show i*2^16+n ≤ 2^23 by omega)
    have : (0:ℝ) ≤ ((i*2^16+n : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor
    · have : (0:ℝ) ≤ ((i*2^16+n : ℕ) : ℝ)/2^(6+16) := by positivity
      linarith
    · have : ((i*2^16+n : ℕ) : ℝ)/2^(6+16) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; norm_num at *; linarith
      linarith
  have := eq _ w1 d (by
    rw [hd, show 23+b.s = 22+(b.s+1) by omega, pow_add _ 22, show 6+16 = 22 from rfl]; push_cast; field_simp; ring)
  rw [← this]
  convert r using 2
  push_cast; ring

end AsIfReal.Tgamma
