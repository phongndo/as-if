import AsIfReal.TgammaCell
import AsIfReal.GammaRef
import AsIf.MathCore.TgammaDrive

/-!
What the drivers in `AsIf/MathCore/TgammaDrive.lean` prove: at every input of a sweep that is not listed, the reference value of `|Γ|` is
far from the rounding midpoints.
-/

namespace AsIfReal.Tgamma
open AsIf AsIf.Tgamma AsIf.Poly AsIf.Sweep AsIf.EFT.Lane AsIfReal.Erf
open AsIf.Erf (total zoom)

set_option maxRecDepth 10000

/-! ### The reference -/

theorem ev_same (l : List ℤ) (x : ℝ) : GammaPoly.ev l x = ev l x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [GammaPoly.ev, ev, ih]

theorem ev_mirror (l : List ℤ) (x : ℝ) : ev (mirror l) x = ev l (-x) := by
  fun_induction mirror l with
  | case1 => rfl
  | case2 a => simp [ev]
  | case3 a b l ih => simp only [ev, ih]; push_cast; ring

/-- `R(t)` or `R(-t)`. -/
noncomputable def refl (neg : Bool) (t : ℝ) : ℝ := GammaPoly.R (cond neg (-t) t)

theorem ev_fine (x : ℝ) : ev fine x = 2^20*ev AsIf.GammaPoly.refR x := by
  unfold fine
  induction AsIf.GammaPoly.refR with
  | nil => simp [ev]
  | cons a l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ref_near (neg : Bool) : Near (ref neg) 0 fun t => 2^120*refl neg t := by
  intro t _
  have e : ev (ref neg) t = 2^120*refl neg t := by
    unfold ref refl GammaPoly.R
    cases neg
    · simp only [Bool.cond_false, ev_same, ev_fine]; ring
    · simp only [Bool.cond_true, ev_same, ev_mirror, ev_fine]; ring
  rw [e]; simp
/-- `d*|Γ(d)|` or `d*|Γ(-d)|`, with `R` for the gamma function on `[2, 3]`. -/
noncomputable def amp0 (neg : Bool) (d : ℝ) : ℝ := refl neg (d-1/2)/cond neg ((1-d)*(2-d)) (1+d)

/-- `d*|Γ(-k+d)|` or `d*|Γ(-k-d)|`. -/
noncomputable def amp (neg : Bool) : ℕ → ℝ → ℝ
  | 0, d => amp0 neg d
  | k+1, d => amp neg k d/((k+1) + cond neg d (-d))

/-! ### The operations -/

/-- The driver `run` passes on a polynomial near `f`. -/
def Gives {α : Type} (run : (List ℤ → ℕ → α) → α) (f : ℝ → ℝ) : Prop := ∀ F, ∃ l e, run F = F l e ∧ Near l e f

variable {α : Type} {l : List ℤ} {e : ℕ} {f g : ℝ → ℝ}

theorem Gives.congr {run : (List ℤ → ℕ → α) → α} (h : Gives run f) (eq : ∀ w, |w| ≤ 1 → f w = g w) : Gives run g := fun F => by
  obtain ⟨l, e, a, b⟩ := h F
  exact ⟨l, e, a, b.congr eq⟩

theorem Gives.bind {run : (List ℤ → ℕ → α) → α} {next : List ℤ → ℕ → (List ℤ → ℕ → α) → α} (h : Gives run f)
    (h' : ∀ l e, Near l e f → Gives (next l e) g) : Gives (fun F => run fun l e => next l e F) g := fun F => by
  beta_reduce
  obtain ⟨l, e, a, b⟩ := h fun l e => next l e F
  obtain ⟨l', e', a', b'⟩ := h' l e b F
  exact ⟨l', e', a.trans a', b'⟩

theorem gives_part (h : Near l e f) (g n : ℕ) {c : ℤ} (hc : |c| + 1 ≤ 2^g) :
    Gives (α := α) (part g c n l e) fun w => f ((w+c)/2^g) := fun _ => ⟨_, _, part_eq .., h.part n hc⟩

theorem gives_divide (h : Near l e f) {s : ℤ} (hs : s = 1 ∨ s = -1) {a : ℕ} (ha : 2 ≤ a) (r : ℕ) :
    Gives (α := α) (divide s a r l e) fun w => 2^r*f w/(a + s*w) := fun _ => ⟨_, _, divide_eq s (by omega) .., h.divide hs ha⟩

/-- The middle of a part. -/
theorem unit_mid {a b g : ℕ} (h1 : 1 ≤ a) (h2 : a + 1 ≤ 2*2^g) (e : b = 2^g) : |((a:ℤ) - (b:ℤ))| + 1 ≤ 2^g := by
  subst e
  have : |((a:ℤ) - ((2^g : ℕ) : ℤ))| ≤ 2^g - 1 := by
    rw [abs_le]
    have h2 : (a:ℤ) + 1 ≤ 2*2^g := by exact_mod_cast h2
    push_cast
    generalize (2:ℤ)^g = p at *
    constructor <;> omega
  linarith

/-- The positive divisors of the drivers. -/
theorem width_pos {a : ℕ} (ha : 2 ≤ a) {w : ℝ} (hw : |w| ≤ 1) : 0 < (a:ℝ) + w ∧ 0 < (a:ℝ) - w := by
  have : (2:ℝ) ≤ a := by exact_mod_cast ha
  constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2]

theorem gives_edge (neg : Bool) {s : ℕ} (hs : 1 ≤ s) (hn : neg = true → 2 ≤ s) :
    Gives (α := α) (edge neg s) fun w => 2^120*amp0 neg ((3+w)/2^(s+1)) := by
  have p2 : 2 ≤ 2^s := by calc 2 = 2^1 := rfl
                               _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
  have P : (0:ℝ) < 2^(s+1) := by positivity
  have c : |((3:ℕ):ℤ) - ((2^s : ℕ) : ℤ)| + 1 ≤ 2^(s+1) := by
    have p2 : (2:ℤ) ≤ 2^s := by exact_mod_cast p2
    rw [pow_succ]
    push_cast
    generalize (2:ℤ)^s = p at *
    have : |(3:ℤ) - p| ≤ p*2 - 1 := by rw [abs_le]; constructor <;> omega
    linarith
  have first : Gives (α := α) (fun F => diff 3 (2^s) fun c => part (s+1) c 25 (ref neg) 0 F) fun w => 2^120*refl neg ((3+w)/2^(s+1) - 1/2) := by
    intro F
    beta_reduce
    rw [diff_eq]
    refine (gives_part (ref_near neg) (s+1) 25 c).congr (fun w _ => ?_) F
    congr 2
    push_cast
    rw [pow_succ]; field_simp; ring
  cases neg with
  | false =>
    refine (first.bind fun l e h => gives_divide h (.inl rfl) (show 2 ≤ 2^(s+1)+3 by omega) (s+1)).congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 2^(s+1)+3 by omega) hw).1
    push_cast at b
    unfold amp0
    rw [Bool.cond_false]
    push_cast
    rw [show 1 + (3+w)/2^(s+1) = (2^(s+1) + 3 + w)/2^(s+1) by field_simp; ring, one_mul]
    field_simp
  | true =>
    have s2 := hn rfl
    have p4 : 4 ≤ 2^s := by calc 4 = 2^2 := rfl
                                 _ ≤ _ := Nat.pow_le_pow_right (by decide) s2
    have third := first.bind fun l e h => gives_divide h (.inr rfl) (show 2 ≤ 2^(s+1)-3 by rw [pow_succ]; omega) (s+1)
    refine (third.bind fun l e h => gives_divide h (.inr rfl) (show 2 ≤ 2^(s+2)-3 by rw [pow_succ, pow_succ]; omega) (s+1)).congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 2^(s+1)-3 by rw [pow_succ]; omega) hw).2
    have c := (width_pos (show 2 ≤ 2^(s+2)-3 by rw [pow_succ, pow_succ]; omega) hw).2
    rw [Nat.cast_sub (by rw [pow_succ]; omega)] at b
    rw [Nat.cast_sub (by rw [pow_succ, pow_succ]; omega)] at c
    push_cast at b c
    unfold amp0
    rw [Bool.cond_true, Nat.cast_sub (by rw [pow_succ]; omega), Nat.cast_sub (by rw [pow_succ, pow_succ]; omega)]
    push_cast
    have d1 : 1 - (3+w)/2^(s+1) = (2^(s+1) - 3 - w)/2^(s+1) := by field_simp; ring
    have d2 : 2 - (3+w)/2^(s+1) = (2^(s+2) - 3 - w)/2^(s+1) := by rw [pow_succ 2 (s+1)]; field_simp; ring
    rw [d1, d2, show (2:ℝ)^(s+1) - 3 + -1*w = 2^(s+1) - 3 - w by ring, show (2:ℝ)^(s+2) - 3 + -1*w = 2^(s+2) - 3 - w by ring]
    field_simp

/-- The left end of the two nodes at a pole, in units of 1/8. -/
def corner (high : Bool) : ℕ := cond high 3 1

theorem gives_root (neg high : Bool) :
    Gives (α := α) (root neg high) fun w => 2^120*amp0 neg ((corner high + w)/8) := by
  have a3 : 1 ≤ corner high ∧ corner high ≤ 3 := by cases high <;> simp [corner]
  have first : Gives (α := α) (fun F => forceNat (corner high) fun a => diff a 4 fun c => part 3 c 25 (ref neg) 0 F)
      fun w => 2^120*refl neg ((corner high + w)/8 - 1/2) := by
    intro F
    beta_reduce
    rw [forceNat_eq, diff_eq]
    refine (gives_part (ref_near neg) 3 25 ?_).congr (fun w _ => ?_) F
    · have := a3.1; have := a3.2
      have : |((corner high:ℕ):ℤ) - ((4:ℕ):ℤ)| ≤ 3 := by rw [abs_le]; constructor <;> push_cast <;> omega
      linarith
    · congr 2; push_cast; ring
  have shape (F : List ℤ → ℕ → α) : root neg high F = forceNat (corner high) fun a => diff a 4 fun c => part 3 c 25 (ref neg) 0 fun l e =>
      cond neg (divide (-1) (8-a) 3 l e fun l e => divide (-1) (16-a) 3 l e F) (divide 1 (8+a) 3 l e F) := rfl
  intro F
  rw [shape, forceNat_eq]
  have first' : Gives (α := α) (fun F => diff (corner high) 4 fun c => part 3 c 25 (ref neg) 0 F) _ := fun F => by
    beta_reduce
    have := first F; beta_reduce at this; rwa [forceNat_eq] at this
  cases neg with
  | false =>
    refine (first'.bind fun l e h => gives_divide h (.inl rfl) (show 2 ≤ 8 + corner high by omega) 3).congr (fun w hw => ?_) F
    have b := (width_pos (show 2 ≤ 8 + corner high by omega) hw).1
    push_cast at b
    unfold amp0
    rw [Bool.cond_false]
    push_cast
    rw [show 1 + ((corner high:ℝ)+w)/8 = (8 + corner high + w)/8 by ring]
    field_simp; norm_num
  | true =>
    have third := first'.bind fun l e h => gives_divide h (.inr rfl) (show 2 ≤ 8 - corner high by omega) 3
    refine (third.bind fun l e h => gives_divide h (.inr rfl) (show 2 ≤ 16 - corner high by omega) 3).congr (fun w hw => ?_) F
    have b := (width_pos (show 2 ≤ 8 - corner high by omega) hw).2
    have c := (width_pos (show 2 ≤ 16 - corner high by omega) hw).2
    rw [Nat.cast_sub (by omega)] at b c
    push_cast at b c
    unfold amp0
    rw [Bool.cond_true, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [show 1 - ((corner high:ℝ)+w)/8 = (8 - corner high - w)/8 by ring, show 2 - ((corner high:ℝ)+w)/8 = (16 - corner high - w)/8 by ring,
      show (8:ℝ) - corner high + -1*w = 8 - corner high - w by ring, show (16:ℝ) - corner high + -1*w = 16 - corner high - w by ring]
    field_simp; norm_num

theorem gain_step (k : ℕ) : gain k ≤ gain (k+1) := by
  unfold gain
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))

theorem gives_descend (neg high : Bool) (k : ℕ) {z : ℝ → ℝ} (h : Near l e fun w => 2^(120+gain k)*amp neg k (z w))
    (hz : ∀ w, z w = (corner high + w)/8) : Gives (α := α) (descend neg high k l e) fun w => 2^(120+gain (k+1))*amp neg (k+1) (z w) := by
  have a3 : 1 ≤ corner high ∧ corner high ≤ 3 := by cases high <;> simp [corner]
  have g := gain_step k
  obtain ⟨r, hr⟩ : ∃ r, gain (k+1) = gain k + r := ⟨_, (Nat.add_sub_cancel' g).symm⟩
  have er : 3 + gain (k+1) - gain k = 3 + r := by omega
  have shape (F : List ℤ → ℕ → α) : descend neg high k l e F = forceNat (3 + gain (k+1) - gain k) fun r =>
    cond neg (divide 1 (8*(k+1) + corner high) r l e F) (divide (-1) (8*(k+1) - corner high) r l e F) := rfl
  intro F
  rw [shape, forceNat_eq, er, hr]
  cases neg with
  | false =>
    refine (gives_divide h (.inr rfl) (show 2 ≤ 8*(k+1) - corner high by omega) (3+r)).congr (fun w hw => ?_) F
    have b := (width_pos (show 2 ≤ 8*(k+1) - corner high by omega) hw).2
    rw [Nat.cast_sub (by omega)] at b
    push_cast at b
    rw [amp, Bool.cond_false, Nat.cast_sub (by omega), hz]
    push_cast
    rw [show (k:ℝ) + 1 + -(((corner high:ℝ)+w)/8) = (8*(k+1) - corner high - w)/8 by ring,
      show 8*((k:ℝ)+1) - corner high + -1*w = 8*(k+1) - corner high - w by ring, ← add_assoc, pow_add _ (120 + gain k), pow_add _ 3]
    field_simp; norm_num
  | true =>
    refine (gives_divide h (.inl rfl) (show 2 ≤ 8*(k+1) + corner high by omega) (3+r)).congr (fun w hw => ?_) F
    have b := (width_pos (show 2 ≤ 8*(k+1) + corner high by omega) hw).1
    push_cast at b
    rw [amp, Bool.cond_true, hz]
    push_cast
    rw [show (k:ℝ) + 1 + ((corner high:ℝ)+w)/8 = (8*(k+1) + corner high + w)/8 by ring,
      show 8*((k:ℝ)+1) + corner high + 1*w = 8*(k+1) + corner high + w by ring, ← add_assoc, pow_add _ (120 + gain k), pow_add _ 3]
    field_simp; norm_num

theorem gives_pole (neg high : Bool) (k : ℕ) :
    Gives (α := α) (pole neg high k) fun w => 2^(120+gain k)*amp neg k ((corner high + w)/8) := by
  induction k with
  | zero => exact gives_root neg high
  | succ k ih => exact ih.bind fun l e h => gives_descend neg high k h fun _ => rfl

theorem gives_small (neg : Bool) : Gives (α := α) (small neg) fun w => 2^120*amp0 neg ((1 + w)/64) := by
  refine ((gives_root neg false).bind fun l e h => gives_part h 3 12 (c := -7) (by norm_num)).congr fun w _ => ?_
  congr 2
  simp only [corner, Bool.cond_false]; push_cast; ring

/-! ### The recurrence -/

theorem times_near {a : ℕ} {M : ℕ} (hM : 0 < M) (l : List ℤ) (c : ℤ) {w : ℝ} (hw : |w| ≤ 1) :
    |ev (times a M c l) w - ((a + w)*ev l w + c)/M| ≤ l.length + 1 := by
  induction l generalizing c with
  | nil =>
    have := floor_near c hM
    simp only [times, ev, List.length_nil]
    rw [mul_zero, mul_zero, add_zero, zero_add, Nat.cast_zero, zero_add]
    exact this
  | cons p l ih =>
    have a1 := floor_near (a*p + c) hM
    have a2 := unit_mul hw (ih p)
    have M0 : (0:ℝ) < M := by exact_mod_cast hM
    simp only [times, ev, List.length_cons]
    have e : (((a*p + c)/(M:ℤ) : ℤ) : ℝ) + w*ev (times a M p l) w - ((a + w)*(p + w*ev l w) + c)/M =
        (((a*p + c)/(M:ℤ) : ℤ) : ℝ) - ((a*p + c : ℤ) : ℝ)/M + w*(ev (times a M p l) w - ((a + w)*ev l w + p)/M) := by
      push_cast; field_simp; ring
    rw [e]
    push_cast
    refine (abs_add_le _ _).trans ?_
    have s := add_le_add a1 a2
    push_cast at s ⊢
    linarith

theorem timesF_eq {a M : ℕ} (hM : 0 < M) (l : List ℤ) (c : ℤ) (F : List ℤ → α) : timesF a M l c F = F (times a M c l) := by
  induction l generalizing c F with
  | nil => simp only [timesF, divI_eq hM, times]
  | cons p l ih =>
    change mulAdd c a p (fun q => divI M q fun q => timesF a M l p fun l => F (q::l)) = _
    rw [mulAdd_eq, divI_eq hM, ih, times]
    congr 3; ring

theorem gives_expand (h : Near l e f) (a r : ℕ) : Gives (α := α) (expand a r l e) fun w => (a + w)*f w/2^r := fun F => by
  refine ⟨times a (2^r) 0 l, e*(a+1)/2^r + l.length + 2, ?_, fun w hw => ?_⟩
  · simp only [expand, forceNat_eq, timesF_eq (Nat.pow_pos (n := r) (show 0 < 2 by decide))]
  · have P : (0:ℝ) < 2^r := by positivity
    have a1 := times_near (a := a) (M := 2^r) (by positivity) l 0 hw
    have b := h w hw
    have aw : |(a:ℝ) + w| ≤ a + 1 := by
      have := abs_add_le (a:ℝ) w
      rw [Nat.abs_cast] at this; linarith
    have b2 := mul_le_mul aw b (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b2
    have k := Nat.lt_div_mul_add (a := e*(a+1)) (show 0 < 2^r by positivity)
    have k : ((e*(a+1) : ℕ) : ℝ) < ((e*(a+1)/2^r : ℕ) : ℝ)*2^r + 2^r := by exact_mod_cast k
    have b3 : |((a:ℝ) + w)*(ev l w - f w)/2^r| ≤ ((e*(a+1)/2^r : ℕ) : ℝ) + 1 := by
      rw [abs_div, abs_of_pos P, div_le_iff₀ P]
      push_cast at k ⊢
      linarith
    push_cast at a1 ⊢
    have e : ev (times a (2^r) 0 l) w - (a + w)*f w/2^r = ev (times a (2^r) 0 l) w - ((a + w)*ev l w + 0)/2^r + (a + w)*(ev l w - f w)/2^r := by ring
    rw [e]
    linarith [abs_add_le (ev (times a (2^r) 0 l) w - ((a + w)*ev l w + 0)/2^r) ((a + w)*(ev l w - f w)/2^r)]

theorem gives_cut (h : Near l e f) (n : ℕ) : Gives (α := α) (AsIf.Tgamma.cut n l e) f := fun F => by
  refine ⟨l.take n, total (l.drop n) + e, by simp only [AsIf.Tgamma.cut, totalF_eq, Cell.forceInts_eq], fun w hw => ?_⟩
  have a := ev_split n l hw
  have b := h w hw
  push_cast
  linarith [abs_sub_le (ev (l.take n) w) (ev l w) (f w)]

/-- The factors of `climb`. -/
noncomputable def factors : List ℕ → ℕ → ℝ → ℝ
  | [], _, _ => 1
  | r::rs, a, w => (a + w)/2^r*factors rs (a+2) w

theorem gives_climb (rs : List ℕ) (a : ℕ) (h : Near l e f) : Gives (α := α) (climb rs a l e) fun w => f w*factors rs a w := by
  induction rs generalizing a l e f with
  | nil => exact fun F => ⟨l, e, rfl, h.congr fun w _ => by simp [factors]⟩
  | cons r rs ih =>
    have next := (gives_expand (α := α) h a r).bind fun l e h => gives_cut h 25
    refine (next.bind fun l e h => ih (a+2) h).congr fun w _ => ?_
    simp only [factors]; ring

/-! ### Nodes without a pole -/

def _root_.AsIf.Tgamma.Plain.part (h : Plain) (N : ℕ) : ℕ × List Skips := h.S.getD (N/2^(h.γ₂+1+h.k) - h.a₀) (0, [])
/-- The number `N` of a node is in the lists. -/
def _root_.AsIf.Tgamma.Plain.Lists (h : Plain) (N : ℕ) : Prop := Listed h.k (h.part N).2 0 (N%2^(h.γ₂+1+h.k))

/-- What `third` divides by. -/
def past (third : Bool) (w : ℝ) : ℝ := cond third (3 + w) 1

theorem gives_past (third : Bool) (hl : Near l e f) {γ a K : ℕ} (ha : a < 2^γ) :
    Gives (α := α) (fun F => diff (2*a+1) (2^γ) fun c => AsIf.Tgamma.part γ c K l e fun l e =>
      cond third (divide 1 (2*2^γ+2*a+1) γ l e F) (F l e)) fun w => f ((w + (2*(a:ℝ)+1-2^γ))/2^γ)/past third ((w + (2*(a:ℝ)+1-2^γ))/2^γ) := by
  have first : Gives (α := α) (fun F => diff (2*a+1) (2^γ) fun c => AsIf.Tgamma.part γ c K l e F) fun w => f ((w + (2*(a:ℝ)+1-2^γ))/2^γ) := by
    intro F
    beta_reduce
    rw [diff_eq]
    refine (gives_part hl γ K (unit_mid (by omega) (by omega) rfl)).congr (fun w _ => ?_) F
    push_cast; rfl
  cases third with
  | false => exact first.congr fun w _ => by simp [past]
  | true =>
    refine (first.bind fun l e h => gives_divide h (.inl rfl) (show 2 ≤ 2*2^γ+2*a+1 by have := Nat.pow_pos (n := γ) (show 0 < 2 by decide); omega) γ).congr fun w hw => ?_
    have b := (width_pos (show 2 ≤ 2*2^γ+2*a+1 by have := Nat.pow_pos (n := γ) (show 0 < 2 by decide); omega) hw).1
    push_cast at b
    unfold past
    rw [Bool.cond_true]
    push_cast
    rw [show 3 + (w + (2*(a:ℝ)+1-2^γ))/2^γ = (2*2^γ + 2*a + 1 + w)/2^γ by field_simp; ring, one_mul]
    field_simp

theorem smooth_far {u : Lanes} (uk : u.Ok) {third : Bool} {γ₁ K γ₂ δ low : ℕ} (hl : Near l e f) {S : List (ℕ × List Skips)} {a₀ : ℕ}
    (h : u.smooth third γ₁ K γ₂ δ low l e S a₀ = true) {a : ℕ} (ha : a < S.length) (top : a₀ + a < 2^γ₁) {n : ℕ} (hn : n < 2^(γ₂+1)*2^u.k) :
    Listed u.k (S.getD a (0, [])).2 0 n ∨
      ∃ w, w = ((n:ℝ)/2^(γ₂+u.k) - 1 + (2*((a₀+a : ℕ):ℝ) + 1 - 2^γ₁))/2^γ₁ ∧ FarAt (S.getD a (0, [])).1 low (f w/past third w/2^δ) := by
  induction S generalizing a₀ a with
  | nil => simp at ha
  | cons p S ih =>
    have shape : u.smooth third γ₁ K γ₂ δ low l e (p::S) a₀ = ((diff (2*a₀+1) (2^γ₁) fun c => AsIf.Tgamma.part γ₁ c K l e fun l e =>
      cond third (divide 1 (2*2^γ₁+2*a₀+1) γ₁ l e fun l e => u.node noComb false false 0 0 γ₂ δ [⟨0, l, e, p.1, low⟩] (2^(γ₂+1)) 0 p.2)
        (u.node noComb false false 0 0 γ₂ δ [⟨0, l, e, p.1, low⟩] (2^(γ₂+1)) 0 p.2)) && u.smooth third γ₁ K γ₂ δ low l e S (a₀+1)) := rfl
    rw [shape, Bool.and_eq_true] at h
    cases a with
    | succ a =>
      have := ih h.2 (a := a) (by simpa using ha) (by omega)
      rwa [show a₀ + 1 + a = a₀ + (a + 1) by omega] at this
    | zero =>
      obtain ⟨l', e', q, near⟩ := gives_past (α := Bool) third hl (γ := γ₁) (a := a₀) (K := K) (by omega)
        (fun l e => u.node noComb false false 0 0 γ₂ δ [⟨0, l, e, p.1, low⟩] (2^(γ₂+1)) 0 p.2)
      have h := q.symm.trans h.1
      have r := node_far (T := 0) uk (fun h => Bool.noConfusion h) (by simp) (by omega) h hn (q := 0) (F := ⟨0, l', e', p.1, low⟩) rfl near
      refine r.imp id fun r => ⟨_, rfl, ?_⟩
      have e : ((0:ℕ):ℝ)*2^0/((0 + 0*2^u.k + n : ℕ):ℝ) = 0 := by simp
      rw [e, zero_add, Nat.zero_mul, Nat.zero_add] at r
      exact r

/-- **A node without a pole.** -/
theorem plain_far {h : Plain} (hl : Near l e f) (run : h.run l e = true) {N : ℕ} (hN : h.Covers N) :
    h.Lists N ∨ FarAt (h.part N).1 h.low (f ((N:ℝ)/2^(h.γ₁+h.γ₂+h.k) - 1)/past h.third ((N:ℝ)/2^(h.γ₁+h.γ₂+h.k) - 1)/2^h.δ) := by
  simp only [Plain.run, Bool.and_eq_true, Nat.ble_eq] at run
  obtain ⟨len, run⟩ := run
  obtain ⟨u, uk, -, u2, -, -, run⟩ := mkLanes_sound run
  obtain ⟨B, hB⟩ : ∃ B, B = h.γ₂+1+h.k := ⟨_, rfl⟩
  have P : 0 < 2^B := by positivity
  have split := Nat.div_add_mod N (2^B)
  unfold Plain.Covers at hN
  rw [← hB] at hN
  have hn : N%2^B < 2^(h.γ₂+1)*2^u.k := by rw [u2, ← pow_add, ← hB]; exact Nat.mod_lt _ P
  have r := smooth_far uk hl run (a := N/2^B - h.a₀) (by omega) (by omega) hn
  unfold Plain.Lists Plain.part
  rw [← hB]
  rw [u2] at r
  refine r.imp id fun ⟨w, hw, r⟩ => ?_
  have e : w = (N:ℝ)/2^(h.γ₁+h.γ₂+h.k) - 1 := by
    have : (N:ℝ) = 2^B*((N/2^B : ℕ):ℝ) + ((N%2^B : ℕ):ℝ) := by exact_mod_cast split.symm
    rw [hw, this, show h.a₀ + (N/2^B - h.a₀) = N/2^B by omega, hB, show h.γ₁+h.γ₂+h.k = h.γ₁ + (h.γ₂+h.k) by omega, show h.γ₂+1+h.k = h.γ₂+h.k+1 by omega, pow_add _ h.γ₁, pow_succ]
    field_simp; ring
  rw [e] at r
  exact r

end AsIfReal.Tgamma
