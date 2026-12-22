import AsIf.Float.Poly

/-!
The seed polynomial `P` of `as_if_rcbrtf_cr`, before rounding: `m*(P(m) ± 2^-18)^3` lies within
`2^-15` of `1` for every significand `m = M/2^23` in `[1, 2)`. Exact arithmetic on 64 cells.
-/

namespace AsIf.Rcbrt
open Poly

/-- `2^168*P(M/2^23)` as a polynomial in `M`, from the binary32 coefficients of the source. -/
def seedQ : List Int := [15742311*2^145, -1033927*2^126, 16389815*2^99, -10503579*2^76,
  16480941*2^51, -1803595*2^29, 10809057]

/-- `l` at the argument `L`. -/
def comp (L : List Int) : List Int → List Int
  | [] => []
  | k :: l => add [k] (mul L (comp L l))

theorem eval_comp (L l : List Int) (x : Int) : eval (comp L l) x = eval l (eval L x) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp [comp, eval_add, eval_mul, ih, eval]

/-- The cell of the `M = c + j` with `|j| ≤ 2^16`. -/
def seedCell (c : Nat) : Bool :=
  let q := comp [(c : Int), 1] seedQ
  let up := add q [2^150]
  let dn := add q [-2^150]
  positive (add [2^527 + 2^512] (scale (-1) (mul [(c : Int), 1] (mul (mul up up) up)))) (2^16) &&
    positive (add (mul [(c : Int), 1] (mul (mul dn dn) dn)) [-(2^527 - 2^512)]) (2^16) &&
    positive dn (2^16)

set_option maxRecDepth 100000 in
theorem seed_ok : (List.range 64).all (fun k => seedCell (2^23 + 2^16 + k*2^17)) = true := by
  decide +kernel

set_option exponentiation.threshold 600 in
theorem seedCell_sound {c : Nat} (ok : seedCell c = true) {j : Int} (hj : j.natAbs ≤ 2^16) :
    let p : Rat := eval seedQ (c + j) / 2^168
    let a : Rat := ((c + j : Int) : Rat)/2^23
    1/2^18 ≤ p ∧ a*(p + 1/2^18)*(p + 1/2^18)*(p + 1/2^18) ≤ 1 + 1/2^15 ∧
      1 - 1/2^15 ≤ a*(p - 1/2^18)*(p - 1/2^18)*(p - 1/2^18) := by
  simp only [seedCell, Bool.and_eq_true] at ok
  have up := positive_sound ok.1.1 hj
  have dn := positive_sound ok.1.2 hj
  have p0 := positive_sound ok.2 hj
  have line : eval [(c : Int), 1] j = c + j := by simp [eval]
  simp only [eval_add, eval_mul, eval_scale, eval_comp, line] at up dn p0
  generalize eval seedQ (c + j) = v at *
  generalize (c : Int) + j = k at *
  simp only [eval] at up dn p0
  have up := Rat.intCast_le_intCast.mpr up
  have dn := Rat.intCast_le_intCast.mpr dn
  have p0 := Rat.intCast_le_intCast.mpr p0
  push_cast at up dn p0
  dsimp only
  refine ⟨by grind, ?_, ?_⟩ <;> grind

theorem seed_sound {M : Nat} (lo : 2^23 ≤ M) (hi : M < 2^24) :
    let p : Rat := eval seedQ M / 2^168
    let a : Rat := (M : Rat)/2^23
    1/2^18 ≤ p ∧ a*(p + 1/2^18)*(p + 1/2^18)*(p + 1/2^18) ≤ 1 + 1/2^15 ∧
      1 - 1/2^15 ≤ a*(p - 1/2^18)*(p - 1/2^18)*(p - 1/2^18) := by
  have hk : (M - 2^23)/2^17 < 64 := by omega
  have ok := List.all_eq_true.mp seed_ok _ (List.mem_range.mpr hk)
  have h := seedCell_sound ok (j := (M : Int) - (2^23 + 2^16 + (M - 2^23)/2^17*2^17 : Nat))
    (by omega)
  have e : (((2^23 + 2^16 + (M - 2^23)/2^17*2^17 : Nat) : Int) +
      ((M : Int) - (2^23 + 2^16 + (M - 2^23)/2^17*2^17 : Nat))) = M := by omega
  rw [e, Rat.intCast_natCast] at h
  exact h

end AsIf.Rcbrt
