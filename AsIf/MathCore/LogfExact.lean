import AsIf.MathCore.LogTools
import AsIf.MathCore.Trace

/-!
A sharper error analysis for the logarithms. `Program.check` gives each operation its own rounding
error. Here a fast two-sum and the fused error of a product count as exact when the models show
that they are: the first operand dominates, and no factor is tiny.
-/

namespace AsIf.LogTools
open Real32 Model Model.Model MathCore Program EFT EFT.Lane

/-- One operation, or a pattern whose residual is exact. -/
inductive Macro
  | op (o : Op)
  /-- Three registers: `s = a+b`, `s-a`, and the error `b-(s-a)` of `s`. -/
  | fast (a b : Nat)
  /-- Three registers: `p = a*b`, `-p`, and the error of `p`. -/
  | prod (a b : Nat)

def Macro.ops (n : Nat) : Macro → List Op
  | .op o => [o]
  | .fast a b => [.add a b, .sub n a, .sub b (n+1)]
  | .prod a b => [.mul a b, .neg n, .fused a b (n+1)]

def expand : Nat → List Macro → List Op
  | _, [] => []
  | n, m::p => m.ops n ++ expand (n + ((m.ops n).map width).sum) p

/-- The value is at least `r` in size, with a known sign. -/
noncomputable def far (r : Nat) (M : Model) : Bool :=
  Nat.blt 0 (least M) && Nat.ble r (least M) || Nat.blt 0 (least M.neg') && Nat.ble r (least M.neg')

/-- The model of a rounding error, and of a value with a new rounding error. -/
def noise (s n : Nat) : Model := ⟨[], [(slack s, 64^n)], 0⟩
noncomputable def noisy (M : Model) (s n : Nat) : Model := ⟨merge M.pos [(slack s, 64^n)], M.neg, M.rem⟩

noncomputable def saneM (ms : List Model) : Macro → Bool
  | .op o => sane ms o
  | .fast a b => Nat.blt a ms.length && Nat.blt b ms.length && far (at' ms b).size (at' ms a)
  | .prod a b => Nat.blt a ms.length && Nat.blt b ms.length && far floor (at' ms a) && far floor (at' ms b)

noncomputable def idealM (T : Nat) (ms : List Model) : Macro → Model
  | .op o => ideal T ms o
  | .fast a b => (at' ms a).add (at' ms b)
  | .prod a b => (at' ms a).mul T (at' ms b)

noncomputable def nextM (M : Model) (ms : List Model) : Macro → List Model
  | .op o => next M ms.length o
  | .fast _ b => [noisy M M.size ms.length, noisy (at' ms b) M.size ms.length, noise M.size ms.length]
  | .prod _ _ => [noisy M M.size ms.length, (noisy M M.size ms.length).neg', noise M.size ms.length]

noncomputable def checkM (T : Nat) : List Macro → List Model → (List Model → Bool) → Bool
  | [], ms, f => f ms
  | o::p, ms, f => Nat.blt ms.length symbols && saneM ms o && forceModel ((idealM T ms o).trimmed T) fun M =>
      Nat.ble M.size (2^250) && forceModels (nextM M ms o) fun new =>
        new.all (fun N => Nat.ble N.size limit) && checkM T p (ms ++ new) f

variable {ρ : Nat → Rat} {ms : List Model} {ws : List W}

theorem run_append (p q : List Op) (l : List W) : run (p ++ q) l = run q (run p l) := by
  induction p generalizing l with
  | nil => rfl
  | cons o p ih => exact ih _

theorem far_sound (h : Bounded ρ) {M : Model} {v : Rat} (m : Holds ρ M v) {r : Nat} (ok : far r M = true) :
    (r:Rat) ≤ v*unit ∨ (r:Rat) ≤ -v*unit := by
  simp only [far, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
  rcases ok with ⟨p, le⟩ | ⟨p, le⟩
  · have := least_sound h m p
    have : (r:Rat) ≤ (least M : Nat) := Rat.natCast_le_natCast.mpr le
    exact .inl (by grind)
  · have := least_sound h (neg_sound m) p
    have : (r:Rat) ≤ (least M.neg' : Nat) := Rat.natCast_le_natCast.mpr le
    exact .inr (by grind)

theorem small_of_size (h : Bounded ρ) {M : Model} {v : Rat} (m : Holds ρ M v) (ok : M.size ≤ limit) :
    -(M.size/unit) ≤ v ∧ v ≤ M.size/unit ∧ (M.size:Rat)/unit ≤ 2^100 := by
  have up := unit_pos
  have b := size_sound h m
  have ok : ((M.size : Nat) : Rat) ≤ (limit : Nat) := Rat.natCast_le_natCast.mpr ok
  rw [show ((limit : Nat) : Rat) = 2^100*unit by decide +kernel] at ok
  have e : (M.size:Rat)/unit*unit = M.size := by grind
  unfold Within at b
  refine ⟨?_, ?_, ?_⟩ <;> refine Rat.le_of_mul_le_mul_right ?_ up <;> grind

theorem sub_finite (h : Bounded ρ) {a b : W} (ha : finite a) (hb : finite b) {M : Model}
    (m : Holds ρ M (rv a - rv b)) (ok : M.size ≤ limit) : finite (sub a b) := by
  obtain ⟨lo, hi, top⟩ := small_of_size h m ok
  exact (sub_close ha hb top lo hi).1

theorem val_of_rv {a : W} {z : Int} (h : rv a = (z:Rat)/2^149) : val a = z := by
  unfold rv at h
  have : (val a : Rat) = z := by grind
  exact_mod_cast this

/-- Both residual operations of a fast two-sum are exact. -/
theorem fast_exact {a b : W} (ha : finite a) (hb : finite b) (order : (val b).natAbs ≤ (val a).natAbs)
    (hs : finite (add a b)) (hv : finite (sub (add a b) a)) :
    rv (sub (add a b) a) = rv (add a b) - rv a ∧ (finite (sub b (sub (add a b) a)) →
      rv (sub b (sub (add a b) a)) = rv a + rv b - rv (add a b)) := by
  have s := (add_result ha hb).spec hs
  have d := ((sub_result hs ha).spec hv).exact (s.difference (fits ha) (fits hb) order)
  refine ⟨by unfold rv; rw [d]; push_cast; grind, fun he => ?_⟩
  have := (fastTwoSum (fits ha) (fits hb) order s ((sub_result hs ha).spec hv) ((sub_result hb hv).spec he)).2
  have : ((val (add a b) + val (sub b (sub (add a b) a)) : Int) : Rat) = ((val a + val b : Int) : Rat) :=
    congrArg _ this
  unfold rv
  push_cast at this
  grind

theorem dvd_of_far {w : W} (h : (floor:Rat) ≤ rv w*unit ∨ (floor:Rat) ≤ -rv w*unit) : (2^86 : Int) ∣ val w := by
  have e : ((floor : Nat) : Rat) = 1/2^40*unit := by decide +kernel
  rw [e] at h
  rcases h with h | h
  · exact dvd_of_large (Rat.le_of_mul_le_mul_right h unit_pos)
  · rw [← rv_neg] at h
    have := dvd_of_large (Rat.le_of_mul_le_mul_right h unit_pos)
    rwa [neg_val, Int.dvd_neg] at this

/-- The fused error of a product is exact when no factor is tiny. -/
theorem prod_exact {a b : W} (ha : finite a) (hb : finite b) (hp : finite (mul a b))
    (da : (2^86 : Int) ∣ val a) (db : (2^86 : Int) ∣ val b) :
    finite (prodError a b) ∧ rv (prodError a b) = rv a * rv b - rv (mul a b) := by
  have r := product_result ha hb hp
  obtain ⟨x, hx⟩ := da
  obtain ⟨y, hy⟩ := db
  have eq := r.exact.mpr ⟨2^23*x*y, by
    rw [hx, hy]
    change _ = (2^149 : Int)*_
    grind⟩
  refine ⟨r.low, ?_⟩
  have eq : ((val a * val b : Int) : Rat) = ((2^149 * (val (mul a b) + val (prodError a b)) : Int) : Rat) :=
    congrArg _ eq
  unfold rv
  push_cast at eq
  grind

theorem noisy_sound {M : Model} {t v w : Rat} {s n : Nat} (m : Holds ρ M w)
    (e : Holds ρ (noise s n) (t - v)) : Holds ρ (noisy M s n) (w + (v - t)) := by
  simp only [Holds, poly, noisy, noise, sum_merge, sum] at *
  unfold Within at *
  constructor <;> grind

theorem get_old {l k : List W} {i : Nat} (h : i < l.length) : get (l ++ k) i = get l i := by
  simp only [Program.get, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem get_new {l : List W} {w : W} : get (l ++ [w]) l.length = w := by simp [Program.get]

/-- After one macro the words follow the new models, for a suitable value of the new symbol. -/
theorem macro_follows (T : Nat) {ρ₀ : Nat → Rat} (b : Bounded ρ₀) {o : Macro} (few : ms.length < symbols)
    (start : ∀ ρ, Bounded ρ → (∀ i < ms.length, ρ i = ρ₀ i) → Follows ρ ms ws)
    (sane : saneM ms o = true) (room : ((idealM T ms o).trimmed T).size ≤ limit)
    (rooms : (nextM ((idealM T ms o).trimmed T) ms o).all (fun N => Nat.ble N.size limit) = true) :
    ∃ x, Within x 1 ∧ ∀ ρ, Bounded ρ → (∀ i < ms.length, ρ i = ρ₀ i) → ρ ms.length = x →
      Follows ρ (ms ++ nextM ((idealM T ms o).trimmed T) ms o) (run (o.ops ws.length) ws) := by
  have f₀ := start ρ₀ b fun _ _ => rfl
  have len := f₀.1
  match o, sane, room, rooms with
  | .op o, sane, room, _ =>
    exact ⟨_, symbol_within (step_close b T f₀ sane room).2, fun ρ hb agree s =>
      step_follows hb T (start ρ hb agree) few sane room s⟩
  | .fast a c, sane, room, rooms =>
    have ideal := fun {ρ} (hb : Bounded ρ) (f : Follows ρ ms ws) =>
      trimmed_sound hb T (Model.add_sound (f.2 a).2 (f.2 c).2)
    simp only [idealM, nextM, saneM, Bool.and_eq_true, Nat.blt_eq] at sane room rooms ⊢
    obtain ⟨⟨la, lc⟩, sane⟩ := sane
    rw [len] at la lc
    generalize ((at' ms a).add (at' ms c)).trimmed T = M at *
    obtain ⟨lo, hi, top⟩ := small_of_size b (ideal b f₀) room
    obtain ⟨fs, near⟩ := add_close (f₀.2 a).1 (f₀.2 c).1 top lo hi
    refine ⟨_, symbol_within near, fun ρ hb agree s => ?_⟩
    have f := start ρ hb agree
    have r := rounded_sound few (ideal hb f) s
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.ble_eq] at rooms
    obtain ⟨-, r1, r2⟩ := rooms
    have order : (val (get ws c)).natAbs ≤ (val (get ws a)).natAbs := by
      have u := size_sound hb (f.2 c).2
      have l := far_sound hb (f.2 a).2 sane
      unfold rv at u l
      have key {x y z : Rat} (h : Within (x/2^149*unit) z) (g : z ≤ y/2^149*unit) : -y ≤ x ∧ x ≤ y := by
        have p : (0:Rat) < unit/2^149 := by decide +kernel
        unfold Within at h
        constructor <;> refine Rat.le_of_mul_le_mul_right ?_ p <;> grind
      rcases l with l | l
      · have := key u l
        have a1 : -(val (get ws a)) ≤ val (get ws c) := by exact_mod_cast this.1
        have a2 : val (get ws c) ≤ val (get ws a) := by exact_mod_cast this.2
        omega
      · have := key u (y := -(val (get ws a) : Rat)) (by grind)
        have a1 : -(-(val (get ws a))) ≤ val (get ws c) := by exact_mod_cast this.1
        have a2 : val (get ws c) ≤ -(val (get ws a)) := by exact_mod_cast this.2
        omega
    generalize hA : get ws a = A at *
    generalize hC : get ws c = C at *
    have mC : Holds ρ (at' ms c) (rv C) := by rw [← hC]; exact (f.2 c).2
    have fA : finite A := by rw [← hA]; exact (f.2 a).1
    have fC : finite C := by rw [← hC]; exact (f.2 c).1
    -- The first difference is `C` minus the rounding error.
    have m1 : Holds ρ (noisy (at' ms c) M.size ms.length) (rv (add A C) - rv A) := by
      have := noisy_sound mC r.2
      rwa [show rv C + (rv (add A C) - (rv A + rv C)) = rv (add A C) - rv A by grind] at this
    have fv := sub_finite hb fs fA m1 r1
    obtain ⟨e1, e2⟩ := fast_exact fA fC order fs fv
    have m2 : Holds ρ (noise M.size ms.length) (rv C - rv (sub (add A C) A)) := by
      rw [e1, show rv C - (rv (add A C) - rv A) = rv A + rv C - rv (add A C) by grind]
      exact r.2
    have fe := sub_finite hb fC fv m2 r2
    have e2 := e2 fe
    have g := ((f.append fs r.1).append fv (by rw [e1]; exact m1)).append fe (by rw [e2]; exact r.2)
    have words : run (Macro.ops ws.length (.fast a c)) ws =
        ((ws ++ [add A C]) ++ [sub (add A C) A]) ++ [sub C (sub (add A C) A)] := by
      have l1 : ws.length + 1 = (ws ++ [add A C]).length := by simp
      simp only [Macro.ops, run, exec, hA, hC, get_new, get_old la]
      rw [l1, get_new, get_old (by simp; omega), get_old lc, hC]
    rw [words]
    simpa [noisy, noise] using g
  | .prod a c, sane, room, rooms =>
    have ideal := fun {ρ} (hb : Bounded ρ) (f : Follows ρ ms ws) =>
      trimmed_sound hb T (mul_sound hb T (f.2 a).2 (f.2 c).2)
    simp only [idealM, nextM, saneM, Bool.and_eq_true, Nat.blt_eq] at sane room ⊢
    obtain ⟨⟨⟨la, lc⟩, sa⟩, sc⟩ := sane
    rw [len] at la lc
    generalize ((at' ms a).mul T (at' ms c)).trimmed T = M at *
    obtain ⟨lo, hi, top⟩ := small_of_size b (ideal b f₀) room
    obtain ⟨fs, near⟩ := mul_close (f₀.2 a).1 (f₀.2 c).1 top lo hi
    refine ⟨_, symbol_within near, fun ρ hb agree s => ?_⟩
    have f := start ρ hb agree
    have r := rounded_sound few (ideal hb f) s
    have low := prod_exact (f.2 a).1 (f.2 c).1 fs (dvd_of_far (far_sound hb (f.2 a).2 sa))
      (dvd_of_far (far_sound hb (f.2 c).2 sc))
    generalize hA : get ws a = A at *
    generalize hC : get ws c = C at *
    have g := ((f.append fs r.1).append (finite_neg fs) (by rw [rv_neg]; exact neg_sound r.1)).append
      low.1 (by rw [low.2]; exact r.2)
    have words : run (Macro.ops ws.length (.prod a c)) ws =
        ((ws ++ [mul A C]) ++ [neg (mul A C)]) ++ [prodError A C] := by
      have l1 : ws.length + 1 = (ws ++ [mul A C]).length := by simp
      simp only [Macro.ops, run, exec, hA, hC, get_new]
      rw [l1, get_new, get_old (i := c) (by simp; omega), get_old lc,
        get_old (i := a) (by simp; omega), get_old la, hA, hC]
      rfl
    rw [words]
    simpa [noisy, noise] using g

theorem nextM_length (M : Model) (o : Macro) : 0 < (nextM M ms o).length ∧
    (nextM M ms o).length = ((o.ops ms.length).map width).sum := by
  cases o with
  | op o => cases o <;> simp [nextM, next, Macro.ops, width]
  | _ => simp [nextM, Macro.ops, width]

theorem room_le : 2^250 ≤ limit := by decide +kernel

theorem checkM_sound (T : Nat) (p : List Macro) (f : List Model → Bool) {ρ₀ : Nat → Rat}
    (b : Bounded ρ₀) (start : ∀ ρ, Bounded ρ → (∀ i < ms.length, ρ i = ρ₀ i) → Follows ρ ms ws)
    (ok : checkM T p ms f = true) :
    ∃ ρ ms', Bounded ρ ∧ (∀ i < ms.length, ρ i = ρ₀ i) ∧ Follows ρ ms' (run (expand ws.length p) ws) ∧
      f ms' = true := by
  induction p generalizing ms ws ρ₀ with
  | nil => exact ⟨ρ₀, ms, b, fun _ _ => rfl, start ρ₀ b fun _ _ => rfl, ok⟩
  | cons o p ih =>
    simp only [checkM, forceModel_eq, forceModels_eq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at ok
    obtain ⟨⟨few, sane⟩, room, rooms, ok⟩ := ok
    have len := (start ρ₀ b fun _ _ => rfl).1
    obtain ⟨x, hx, step⟩ := macro_follows T b few start sane (Nat.le_trans room room_le) rooms
    have b₁ : Bounded fun i => if i = ms.length then x else ρ₀ i := by
      intro i
      by_cases e : i = ms.length
      · simpa [e] using hx
      · simpa [e] using b i
    have more := nextM_length (ms := ms) ((idealM T ms o).trimmed T) o
    obtain ⟨ρ, ms', hb, agree, follows, last⟩ := ih (ws := run (o.ops ws.length) ws) b₁ (by
      intro ρ hb agree
      rw [List.length_append] at agree
      exact step ρ hb (fun i lt => by rw [agree i (by omega), ite_eq_right (by omega)])
        (by rw [agree _ (by omega), ite_eq_left rfl])) ok
    rw [List.length_append] at agree
    refine ⟨ρ, ms', hb, fun i lt => by rw [agree i (by omega), ite_eq_right (by omega)], ?_, last⟩
    rw [run_length] at follows
    rw [expand, run_append]
    exact follows

/-- Analyze a program of macros for inputs in intervals. -/
noncomputable def analyzeM (T : Nat) (p : List Macro) (l : List (Int × Nat)) (f : List Model → Bool) : Bool :=
  forceModels (inputs 0 l) fun ms => checkM T p ms f

theorem analyzeM_sound {T : Nat} {p : List Macro} {l : List (Int × Nat)} {f : List Model → Bool}
    (ok : analyzeM T p l f = true) (few : l.length ≤ symbols) {ws : List W} (h : Inside ws l) :
    ∃ ρ ms, Bounded ρ ∧ Follows ρ ms (run (expand l.length p) ws) ∧ f ms = true := by
  unfold analyzeM at ok
  rw [forceModels_eq] at ok
  obtain ⟨ρ, ms, b, -, g, last⟩ := checkM_sound (ws := ws) T p f (symbols_bounded h) (fun ρ _ agree =>
    ⟨by rw [inputs_length, h.length], inputs_follow h 0 (by omega) (by
      rw [inputs_length] at agree
      intro i hi; rw [Nat.zero_add]; exact agree i hi)⟩) ok
  rw [h.length] at g
  exact ⟨ρ, ms, b, g, last⟩

end AsIf.LogTools
