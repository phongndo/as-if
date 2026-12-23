import AsIf.MathCore.LogfExact
import AsIf.MathCore.LogTools

/-! What the error analyses of the pair polynomials of `asinhf`, `acoshf` and `atanhf` share. -/

namespace AsIf.Asinh
open Real32 Model Model.Model MathCore Program LogTools

/-- Pairs with a high part from `2*lo` to `2*top`, in units of `2^-160`. -/
def span (lo top : Nat) : List (Int × Nat) := [(((lo + top : Nat) : Int), top - lo), (0, top/2^23)]

/-- Registers `i` and `j` hold the value of `S` within `gap`. Registers `u` and `v`, the summands of the last step, are at
most `big` and `small`. -/
noncomputable def polyOk (T gap big small i j u v : Nat) (S : Model) (ms : List Model) : Bool :=
  Nat.ble (at' ms u).size big && Nat.ble (at' ms v).size small && gapOk T gap ms i j S

theorem polyOk_sound {ρ : Nat → Rat} (b : Bounded ρ) {T gap big small i j u v : Nat} {ms : List Model} {ws : List W}
    (f : Follows ρ ms ws) {S : Model} {s : Rat} (h : Holds ρ S s) (ok : polyOk T gap big small i j u v S ms = true) :
    Within (rv (get ws v)*unit) small ∧ Within (rv (get ws u)*unit) big ∧
      Within ((rv (get ws i) + rv (get ws j) - s)*unit) gap := by
  unfold polyOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  exact ⟨reg_bound b f ok.1.2, reg_bound b f ok.1.1, gap_sound b f h ok.2⟩

/-- Register `k` lies within `r` of `c` and within `d` of `S`. The argument `X` is at most `m`. -/
noncomputable def lowOk (T k : Nat) (c : Int) (r d m : Nat) (X S : Model) (ms : List Model) : Bool :=
  Nat.ble ((at' ms k).add (Model.const (-c))).size r &&
    forceModel S (fun S => Nat.ble (((at' ms k).trimmed T).add S.neg').size d) && Nat.ble X.size m

theorem lowOk_sound {ρ : Nat → Rat} (b : Bounded ρ) {T k : Nat} {c : Int} {r d m : Nat} {ms : List Model} {ws : List W}
    (f : Follows ρ ms ws) {X S : Model} {x s : Rat} (hx : Holds ρ X x) (h : Holds ρ S s)
    (ok : lowOk T k c r d m X S ms = true) :
    Within (rv (get ws k)*unit - c) r ∧ Within ((rv (get ws k) - s)*unit) d ∧ Within (x*unit) m := by
  unfold lowOk at ok
  rw [Bool.and_eq_true, Bool.and_eq_true, forceModel_eq] at ok
  obtain ⟨⟨o1, o2⟩, o3⟩ := ok
  have t1 := (size_sound b (Model.add_sound (f.2 k).2 (const_sound (-c)))).mono (s := (r : Rat))
    (by exact_mod_cast Nat.ble_eq.mp o1)
  have t2 := (size_sound b (Model.add_sound (trimmed_sound b T (f.2 k).2) (neg_sound h))).mono (s := (d : Rat))
    (by exact_mod_cast Nat.ble_eq.mp o2)
  have t3 := (size_sound b hx).mono (s := (m : Rat)) (by exact_mod_cast Nat.ble_eq.mp o3)
  refine ⟨?_, ?_, t3⟩
  · have pos := unit_pos
    have e : ((-c : Int) : Rat)/unit*unit = ((-c : Int) : Rat) := by grind
    rwa [Rat.add_mul, e, Rat.intCast_neg, ← Rat.sub_eq_add_neg] at t1
  · rwa [← Rat.sub_eq_add_neg] at t2

/-- The polynomial with the tail `q`. -/
def seriesOn (q : Rat) : List Int → Rat → Rat
  | [], _ => q
  | c::l, x => (c:Rat)/2^100 + x*seriesOn q l x

theorem series_split (l k : List Int) (x : Rat) : series (l ++ k) x = seriesOn (series k x) l x := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [List.cons_append, series, seriesOn, ih]

noncomputable def hornerOn (T : Nat) (X Q : Model) : List Int → Model
  | [] => Q
  | c::l => forceModel (((X.mul T (hornerOn T X Q l)).add (Model.const (c*2^60))).trimmed T) id

theorem hornerOn_sound {ρ : Nat → Rat} (b : Bounded ρ) (T : Nat) {X Q : Model} {x q : Rat} (h : Holds ρ X x)
    (g : Holds ρ Q q) (l : List Int) : Holds ρ (hornerOn T X Q l) (seriesOn q l x) := by
  induction l with
  | nil => exact g
  | cons c l ih =>
    have t := trimmed_sound b T (Model.add_sound (mul_sound b T h ih) (const_sound (c*2^60)))
    have e : x*seriesOn q l x + ((c*2^60 : Int) : Rat)/unit = seriesOn q (c::l) x := by
      simp only [seriesOn]; unfold unit; push_cast; grind
    rw [e] at t
    simpa only [hornerOn, forceModel_eq, id] using t

/-- What an error `d` of the tail becomes after `n` products with an argument up to `m`. -/
def carry (m : Nat) : Nat → Nat → Nat
  | 0, d => d
  | n+1, d => m*carry m n d/2^160 + 1

theorem carry_sound {x q p : Rat} {m d : Nat} (hx : Within (x*unit) m) (hq : Within ((q-p)*unit) d) (l : List Int) :
    Within ((seriesOn q l x - seriesOn p l x)*unit) (carry m l.length d : Nat) := by
  induction l with
  | nil => exact hq
  | cons c l ih =>
    have t := hx.mul ih
    have le : m*carry m l.length d ≤ (m*carry m l.length d/2^160 + 1)*2^160 := by omega
    have le : (m:Rat)*(carry m l.length d : Nat) ≤ ((m*carry m l.length d/2^160 + 1 : Nat) : Rat)*unit := by
      unfold unit; exact_mod_cast le
    simp only [List.length_cons, carry, seriesOn]
    generalize ((m*carry m l.length d/2^160 + 1 : Nat) : Rat) = K at *
    generalize (m:Rat)*(carry m l.length d : Nat) = N at *
    generalize seriesOn q l x = A at *
    generalize seriesOn p l x = B at *
    have pos := unit_pos
    have e : ((c:Rat)/2^100 + x*A - ((c:Rat)/2^100 + x*B))*unit*unit = x*unit*((A-B)*unit) := by grind
    rw [← e] at t
    generalize ((c:Rat)/2^100 + x*A - ((c:Rat)/2^100 + x*B))*unit = Y at *
    unfold Within at *
    constructor <;> refine Rat.le_of_mul_le_mul_right ?_ pos <;> grind

end AsIf.Asinh
