import AsIf.Float.Packed
import AsIf.Float.Poly

/-!
Cube roots stay away from odd integers. For consecutive integers `m` the root of
`K*m` is followed by a cubic polynomial with a proved error `e`. Its values are
compared with the odd multiples of `2^s` in packed lanes. The checker computes
the polynomials itself. Only the inputs to be skipped are supplied, and nothing
is claimed about those.
-/

namespace AsIf.CbrtGap
open Packed Poly

theorem cube_mono {a b : Int} (h : a ≤ b) : a*a*a ≤ b*b*b := by
  have sq (x : Int) : 0 ≤ x*x := by
    rcases Int.le_total 0 x with p | p
    · exact Int.mul_nonneg p p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos p p
  have := Int.mul_nonneg (Int.sub_nonneg_of_le h)
    (Int.add_nonneg (sq (2*a+b)) (Int.mul_nonneg (show (0:Int) ≤ 3 by decide) (sq b)))
  grind

/-- Newton steps for the cube root of `a`. Nothing depends on convergence. -/
def newton (a : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => newton a k ((2*x + a/(x*x))/3)

/-- The bounds `(q-e)^3 ≤ K*(c+j) ≤ (q+e)^3` for `|j| ≤ h`, as coefficients in `j`. -/
def follows (K c e h : Nat) (q : List Int) : Bool :=
  let line : List Int := [(K*c : Nat), (K : Nat)]
  let up := add q [(e : Int)]
  let dn := add q [-(e : Int)]
  positive (add (mul (mul up up) up) (scale (-1) line)) h &&
    positive (add line (scale (-1) (mul (mul dn dn) dn))) h

theorem follows_sound {K c e h : Nat} {q : List Int} (ok : follows K c e h q) {j : Int}
    (hj : j.natAbs ≤ h) :
    let v := eval q j
    (v-e)*(v-e)*(v-e) ≤ K*(c+j) ∧ K*(c+j) ≤ (v+e)*(v+e)*(v+e) := by
  rw [follows, Bool.and_eq_true] at ok
  have up := positive_sound ok.1 hj
  have dn := positive_sound ok.2 hj
  simp only [eval_add, eval_mul, eval_scale, eval] at up dn
  dsimp only
  grind

/-- One block of `2*h` inputs from `m`, for the root `x` at its center. -/
def block (t : Moments) (w s T K e h m x : Nat) (l : List Nat) : Bool :=
  let c := m+h
  let c1 := x/(3*c)
  let c2 := x/(9*c*c)
  let c3 := 5*x/(81*c*c*c)
  let low := c1*h + c2*(h*h) + c3*(h*h*h)
  Nat.ble low x && Nat.ble (3*(h*h)*c3) c1 && Nat.ble e T && l.all (Nat.ble m) &&
  follows K c e h [(x : Int), (c1 : Int), -(c2 : Int), (c3 : Int)] &&
  apart t w s (2*T) ((x-low + T + 2^s) % 2^(s+1)) (c1 - 3*(h*h)*c3) (c2 + 3*h*c3) c3 (2*h)
    (l.map (· - m))

/-- `K*m` is not within `g` of the cube of any odd multiple of `2^s`. -/
def Far (s g K m : Nat) : Prop := ∀ z : Int, z % 2 = 1 →
  let a := z*2^s
  (a+g)*(a+g)*(a+g) ≤ K*m ∨ (K*m : Int) ≤ (a-g)*(a-g)*(a-g)

theorem block_sound {t : Moments} {w s T K e h m x : Nat} {l : List Nat} (ht : t.Of w (2*h))
    (ok : block t w s T K e h m x l) {i : Nat} (hi : i < 2*h) (hl : m+i ∉ l) :
    Far s (T-e) K (m+i) := by
  simp only [block, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at ok
  generalize hc1 : x/(3*(m+h)) = c1 at ok
  generalize hc2 : x/(9*(m+h)*(m+h)) = c2 at ok
  generalize hc3 : 5*x/(81*(m+h)*(m+h)*(m+h)) = c3 at ok
  obtain ⟨⟨⟨⟨⟨low, slope⟩, small⟩, start⟩, near⟩, far⟩ := ok
  have near := follows_sound near (j := (i:Int)-h) (by omega)
  have far := apart_sound ht far hi (by
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have := start y hy
    exact hl (by rwa [show m+i = y by omega]))
  dsimp only at near
  rw [show (((m+h : Nat) : Int) + ((i:Int)-h)) = ((m+i : Nat) : Int) by omega] at near
  generalize hv : eval _ _ = v at near
  have shape : (cubic ((x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) % 2^(s+1))
      (c1 - 3*(h*h)*c3) (c2 + 3*h*c3) c3 (2*h) i : Int) =
      v + T + 2^s - 2^(s+1) *
        (((x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) / 2^(s+1) : Nat) : Int) := by
    have split := Nat.mod_add_div (x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) (2^(s+1))
    generalize (x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) / 2^(s+1) = u at split ⊢
    generalize (x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) % 2^(s+1) = a at split ⊢
    have split : (a:Int) + 2^(s+1)*u = x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s := by
      have := congrArg (Nat.cast (R := Int)) split
      push_cast [Int.natCast_sub low] at this
      grind
    rw [← hv]
    simp only [cubic, eval]
    push_cast [Int.natCast_sub slope, Int.natCast_sub (Nat.le_of_lt hi)]
    grind
  intro z hz
  dsimp only
  have away : (T:Int) ≤ v - z*2^s ∨ (T:Int) ≤ z*2^s - v := by
    apply Decidable.byContradiction
    intro no
    have range : 0 < v - z*2^s + T ∧ v - z*2^s + T < 2*T := by omega
    have top := Nat.mod_lt (cubic ((x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) % 2^(s+1))
      (c1 - 3*(h*h)*c3) (c2 + 3*h*c3) c3 (2*h) i) (Nat.pow_pos (by decide : 0 < 2) (n := s+1))
    generalize cubic _ _ _ _ _ _ = y at *
    generalize (x - (c1*h + c2*(h*h) + c3*(h*h*h)) + T + 2^s) / 2^(s+1) = u at *
    have cast : ((y % 2^(s+1) : Nat) : Int) = (v - z*2^s + T) % 2^(s+1) := by
      push_cast
      rw [shape, show v + T + 2^s - 2^(s+1)*(u:Int) =
        (v - z*2^s + T) + 2^(s+1)*((z+1)/2 - u) by
          have : z = 2*((z+1)/2) - 1 := by omega
          generalize (z+1)/2 = k at *
          rw [this, Int.pow_succ]
          grind, Int.add_mul_emod_self_left]
    have wide : ((2^(s+1) : Nat) : Int) = 2^(s+1) := by push_cast; rfl
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at cast
    omega
  rcases away with above | below
  · exact .inl (Int.le_trans (cube_mono (by omega)) near.1)
  · exact .inr (Int.le_trans near.2 (cube_mono (by omega)))

/-- Consecutive blocks. Each root starts from the previous one. -/
def blocks (t : Moments) (w s T K e h : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | n+1, m, x, l =>
    force (newton (K*(m+h)) 4 x) fun x =>
    force (m+2*h) fun next =>
    block t w s T K e h m x (l.takeWhile (Nat.blt · next)) &&
      blocks t w s T K e h n next x (l.dropWhile (Nat.blt · next))

theorem blocks_sound {t : Moments} {w s T K e h n m x : Nat} {l : List Nat}
    (ht : t.Of w (2*h)) (ok : blocks t w s T K e h n m x l) {i : Nat} (lo : m ≤ i)
    (hi : i < m + 2*h*n) (hl : i ∉ l) : Far s (T-e) K i := by
  induction n generalizing m x l with
  | zero => omega
  | succ n ih =>
    simp only [blocks, force_eq, Bool.and_eq_true] at ok
    rw [Nat.mul_succ] at hi
    by_cases here : i < m+2*h
    · have := block_sound ht ok.1 (i := i-m) (by omega) (by
        rw [show m+(i-m) = i by omega]
        exact fun mem => hl ((List.takeWhile_sublist _).subset mem))
      rwa [show m+(i-m) = i by omega] at this
    · exact ih ok.2 (by omega) (by omega) fun mem => hl ((List.dropWhile_sublist _).subset mem)

end AsIf.CbrtGap
