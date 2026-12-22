import AsIf.Float.Program

/-!
The arithmetic of `as_if_cbrtf_cr` between its integer steps. The operands are
`z = m/2^23` in `[1,2)` and `X = z*2^r`. The value before the last rounding is
within `gap` of the cube root of `X`. This is stated with cubes, so that no real
number is needed.
-/

namespace AsIf.CbrtCore
open Grid Real32 Model Model.Model Program EFT EFT.Lane

/-- Registers 0 and 1 hold `z` and `X`. The value to round is `last`. -/
def program (r : Nat) : List Op := [
  .mul 0 0, .mul 2 2,                                          -- 2 z2, 3 z4
  .const 0x3f71988a, .const 0x3ee5b47d, .fused 4 0 5,          -- 6 p01
  .const 0x3ec01356, .const 0xbf27b293, .fused 7 0 8,          -- 9 p23
  .const 0x3cf1a313, .const 0xbe0e972b, .fused 10 0 11,        -- 12 p45
  .const 0xbb312a6b, .fused 13 2 12,                           -- 14 p46
  .fused 9 2 6, .fused 14 3 15,                                -- 16 yz
  .const (match r with | 0 => 0x3f800000 | 1 => 0x3fa14518 | _ => 0x3fcb2ff5),
  .mul 16 17,                                                  -- 18 y
  .twoProd 18 18,                                              -- 19 y2_hi, 20 y2_lo
  .twoProd 19 18, .fused 20 18 22,                             -- 21 y3_hi, 23 y3_lo
  .sub 21 1, .add 24 23,                                       -- 25 res
  .const 0x40400000, .mul 26 19, .const 0x3f800000, .div 28 27, -- 29 inv
  .mul 25 29, .mul 26 18, .mul 31 30, .fused 32 30 25,         -- 33 res_h
  .neg 33]

def last : Op := .fused 34 29 18

/-- `z` and `X` for `m = c + h*t`, with `t` the symbol 0. -/
def start (r c h : Nat) : List Model :=
  [⟨[(c*2^137, 0), (h*2^137, 1)], [], 0⟩, ⟨[(c*2^(137+r), 0), (h*2^(137+r), 1)], [], 0⟩]

/-- The distance to the cube root, in units of `2^-160`. It is one unit below the
separation that `CbrtGap` proves. -/
def gap : Nat := 31*2^115 - 1

/-- `|V^3 - X|` is small enough for `V` to be within `gap` of the root. -/
noncomputable def close (T : Nat) (ms : List Model) : Bool :=
  forceModel ((ideal T ms last).trimmed T) fun V =>
  forceModel ((V.mul T V).trimmed T) fun V2 =>
  forceNat ((V2.mul T V).add (at' ms 1).neg').size fun D =>
  forceNat V.least fun L =>
  Nat.blt gap L && Nat.ble (D*(one*one)) (3*L*gap*(L-gap))

noncomputable def block (T r c h : Nat) : Bool := check T (program r) (start r c h) (close T)

theorem cube_bounds {v x g d l : Rat} (near : Within (v*v*v + -x) d) (hg : 0 < g) (hl : g < l)
    (hv : l ≤ v) (ok : d ≤ 3*l*g*(l-g)) :
    (v-g)*(v-g)*(v-g) ≤ x ∧ x ≤ (v+g)*(v+g)*(v+g) := by
  have a := Rat.mul_nonneg (show 0 ≤ v-l by grind) (show 0 ≤ g by grind)
  have b := Rat.mul_nonneg a (show 0 ≤ v-g by grind)
  have c := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ l by grind) (show 0 ≤ g by grind))
    (show 0 ≤ v-l by grind)
  have e := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ v by grind) (show 0 ≤ g by grind))
    (show 0 ≤ g by grind)
  have f := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ g by grind) (show 0 ≤ g by grind))
    (show 0 ≤ g by grind)
  unfold Within at near
  constructor <;> grind

/-- What one block proves about the value `V` before the last rounding. -/
structure Near (r m : Nat) (z X : Word) : Prop where
  fa : finite (get (run (program r) [z, X]) 34)
  fb : finite (get (run (program r) [z, X]) 29)
  fc : finite (get (run (program r) [z, X]) 18)
  pos : (gap:Rat)/unit < exact (run (program r) [z, X]) last
  above : let v := exact (run (program r) [z, X]) last - gap/unit; v*v*v ≤ (m*2^r : Nat)/2^23
  below : let v := exact (run (program r) [z, X]) last + gap/unit; (m*2^r : Nat)/2^23 ≤ v*v*v

theorem block_sound {T r c h m : Nat} (ok : block T r c h = true) {z X : Word} (fz : finite z)
    (fX : finite X) (hh : 0 < h) (lo : c ≤ m+h) (hi : m ≤ c+h) (hz : rv z = (m:Rat)/2^23)
    (hX : rv X = ((m*2^r : Nat) : Rat)/2^23) : Near r m z X := by
  have hpos : (0:Rat) < h := by exact_mod_cast hh
  have lo : (c:Rat) ≤ m+h := by exact_mod_cast lo
  have hi : (m:Rat) ≤ c+h := by exact_mod_cast hi
  let ρ₀ : Nat → Rat := fun i => if i = 0 then ((m:Rat)-c)/h else 0
  have b : Bounded ρ₀ := by
    intro i
    by_cases e : i = 0
    · simp only [ρ₀, e, ↓reduceIte]
      have : (h:Rat)*(((m:Rat)-c)/h) = m-c := by grind
      constructor <;> apply Rat.le_of_mul_le_mul_left _ hpos <;> grind
    · simp only [ρ₀, e, ↓reduceIte]
      constructor <;> decide +kernel
  have model {ρ : Nat → Rat} {w : Word} {k : Nat} (hρ : ρ 0 = ρ₀ 0)
      (hw : rv w = ((m*2^k : Nat) : Rat)/2^23) :
      Holds ρ ⟨[(c*2^(137+k), 0), (h*2^(137+k), 1)], [], 0⟩ (rv w) := by
    have one : mono ρ 1 = ((m:Rat)-c)/h := by
      rw [show (1:Nat) = 64^0 from rfl, mono_symbol (by decide), hρ]; rfl
    simp only [Holds, poly, sum, mono_zero, one, hw]
    have e : (h:Rat)*(((m:Rat)-c)/h) = m-c := by grind
    rw [show 2^(137+k) = 2^137*2^k from Nat.pow_add ..]
    generalize ((m:Rat)-c)/h = y at *
    unfold unit
    push_cast
    generalize (2:Rat)^k = p
    exact within_of_eq (by grind) 0
  obtain ⟨ρ, ms, bρ, _, f, last⟩ := check_sound (ws := [z, X]) T (program r) (close T) b (by
    intro ρ _ agree
    have e : ρ 0 = ρ₀ 0 := agree 0 (by simp [start])
    refine ⟨rfl, fun i => ?_⟩
    match i with
    | 0 => exact ⟨fz, model (k := 0) e (by simpa using hz)⟩
    | 1 => exact ⟨fX, model e hX⟩
    | i+2 =>
      refine ⟨by change finite 0; unfold finite; decide, ?_⟩
      change Holds ρ ⟨[], [], 0⟩ (rv 0)
      simp only [Holds, poly, sum, show rv 0 = 0 by decide +kernel]
      constructor <;> decide +kernel) ok
  have sane : sane ms CbrtCore.last = true := rfl
  have ideal := trimmed_sound bρ T (ideal_sound bρ T f sane)
  simp only [close, forceModel_eq, forceNat_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at last
  generalize (Program.ideal T ms CbrtCore.last).trimmed T = V at *
  generalize hv : exact (run (program r) [z, X]) CbrtCore.last = v at *
  obtain ⟨wide, ok⟩ := last
  have cube := size_sound bρ (add_sound (mul_sound bρ T (trimmed_sound bρ T
    (mul_sound bρ T ideal ideal)) ideal) (neg_sound (f.2 1).2))
  have least := Model.least_sound bρ ideal (Nat.lt_of_le_of_lt (Nat.zero_le _) wide)
  rw [get_run _ (show 1 < [z, X].length by simp)] at cube
  change Within ((v*v*v + -rv X)*unit) _ at cube
  rw [hX] at cube
  have up := unit_pos
  generalize ((((V.mul T V).trimmed T).mul T V).add (at' ms 1).neg').size = d at *
  have g0 : (0:Rat) < (gap:Rat)/unit := by decide +kernel
  have near : Within (v*v*v + -(((m*2^r : Nat) : Rat)/2^23)) ((d:Rat)/unit) := by
    have : unit*((d:Rat)/unit) = d := by grind
    constructor <;> apply Rat.le_of_mul_le_mul_left _ up <;> unfold Within at cube <;> grind
  have wide' : (gap:Rat)/unit < (V.least:Rat)/unit := by
    have : (gap:Rat) < V.least := by exact_mod_cast wide
    have a : unit*((gap:Rat)/unit) = gap := by grind
    have b : unit*((V.least:Rat)/unit) = V.least := by grind
    apply Rat.not_le.mp
    intro no
    have := Rat.mul_le_mul_of_nonneg_left no (Rat.le_of_lt up)
    grind
  have hv' : (V.least:Rat)/unit ≤ v := by
    have b : unit*((V.least:Rat)/unit) = V.least := by grind
    apply Rat.le_of_mul_le_mul_left _ up
    grind
  have small : (d:Rat)/unit ≤ 3*((V.least:Rat)/unit)*(gap/unit)*((V.least:Rat)/unit - gap/unit) := by
    have ok := Rat.natCast_le_natCast.mpr ok
    rw [Rat.natCast_mul, Rat.natCast_mul one, Rat.natCast_mul (3*V.least*gap),
      cast_sub (Nat.le_of_lt wide), Rat.natCast_mul (3*V.least), Rat.natCast_mul 3, one_eq] at ok
    generalize (V.least:Rat) = l at *
    generalize (gap:Rat) = g at *
    have cancel : (0:Rat) < unit*unit*unit := Rat.mul_pos (Rat.mul_pos up up) up
    apply Rat.le_of_mul_le_mul_left _ cancel
    have : unit*unit*unit*((d:Rat)/unit) = d*(unit*unit) := by grind
    rw [this]
    have : unit*unit*unit*(3*(l/unit)*(g/unit)*(l/unit - g/unit)) = 3*l*g*(l-g) := by grind
    rw [this]
    exact ok
  have ⟨lower, upper⟩ := cube_bounds near g0 wide' hv' small
  exact ⟨(f.2 34).1, (f.2 29).1, (f.2 18).1, by rw [hv]; grind, by rw [hv]; exact lower,
    by rw [hv]; exact upper⟩

end AsIf.CbrtCore
