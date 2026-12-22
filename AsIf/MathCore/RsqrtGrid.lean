import AsIf.Float.Sweep
import AsIf.MathCore.RsqrtTools

/-!
`1/sqrt a` stays away from the midpoints of binary32. The arguments are `a = m*2^r/2^23`.
A cell of `2^17` consecutive `m` has one Taylor polynomial of `1/sqrt a`. Exact arithmetic
bounds its error, and a sweep compares it with all midpoints. Nothing depends on how the
polynomials were found, and nothing is claimed about the listed inputs.
-/

namespace AsIf.Rsqrt
open Packed Poly

/-- Polynomials have the unit `2^-150` and the error `2^-50`. -/
def err : Nat := 2^100

/-- The distance `2^-43 + 2^-49` that the sweep proves. -/
def dist : Nat := 2^107 + 2^101

/-- Half of a cell. -/
def half : Nat := 2^16

/-- `a*p^2 = 1` in these units, for `a = K*m/2^23` and `p = q/2^150`. -/
def target : Nat := 2^323

/-- Newton steps for the square root of `N`. Nothing depends on convergence. -/
noncomputable def sqrtN {α : Type} (N : Nat) : Nat → Nat → (Nat → α) → α
  | 0, x, f => f x
  | n+1, x, f => Sweep.forceNat ((x + N/x)/2) fun x => sqrtN N n x f

/-- The coefficients of `x*(1 + j/c)^(-1/2)` from the power `k` on, given the one of `j^k`. -/
noncomputable def taylor {α : Type} (c : Nat) : Nat → Nat → Nat → (List Int → α) → α
  | 0, _, _, f => f []
  | n+1, k, x, f => Sweep.forceNat (x*(2*k+1)/(2*(k+1)*c)) fun y =>
    taylor c n (k+1) y fun l => f ((bif Nat.beq (k%2) 0 then (x:Int) else -(x:Int)) :: l)

/-- `K*(c+j)*(q-err)^2 ≤ target ≤ K*(c+j)*(q+err)^2` and `err ≤ q` for `|j| ≤ half`. -/
def follows (K c : Nat) (q : List Int) : Bool :=
  let line : List Int := [(K*c : Nat), (K : Nat)]
  let up := add q [(err : Int)]
  let dn := add q [-(err : Int)]
  positive (add (mul (mul up up) line) [-(target : Int)]) half &&
    positive (add [(target : Int)] (scale (-1) (mul (mul dn dn) line))) half && positive dn half

/-- The cell with center `c` and `1/sqrt` near `x/2^150` there. -/
noncomputable def cell (s : Moments) (K c x : Nat) (l : List Nat) : Bool :=
  taylor c 7 0 x fun q => follows K c q &&
    Sweep.sweep s 98 12 65 60 dist 32 (Sweep.move (-(half : Int)) q) l

/-- Consecutive cells with their skipped inputs, as offsets. -/
noncomputable def cells (s : Moments) (K : Nat) : List (List Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | l::ls, c, x => sqrtN (target/(K*c)) 6 x fun x =>
    cell s K c x l && Sweep.forceNat (c + 2*half) fun c => cells s K ls c x

/-- The skipped inputs, for cells that start at `b`. -/
def skipped : List (List Nat) → Nat → List Nat
  | [], _ => []
  | l::ls, b => l.map (b + ·) ++ skipped ls (b + 2*half)

/-- Group `g` of eight cells. Each group is a separate computation, which limits the memory. -/
def group (ls : List (List Nat)) (g : Nat) : List (List Nat) := (ls.drop (8*g)).take 8

noncomputable def clear (K : Nat) (ls : List (List Nat)) (g : Nat) : Bool :=
  Sweep.forceMoments (moments 98 12) fun s => cells s K (group ls g) (2^23 + g*2^20 + half) (2^150)

/-- All skipped inputs. -/
def points (ls : List (List Nat)) : List Nat :=
  (List.range 8).flatMap fun g => skipped (group ls g) (2^23 + g*2^20)

/-! Soundness. -/

theorem sqrtN_eq {α : Type} (N n x : Nat) : ∃ y, ∀ f : Nat → α, sqrtN N n x f = f y := by
  induction n generalizing x with
  | zero => exact ⟨x, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨y, h⟩ := ih ((x + N/x)/2)
    exact ⟨y, fun f => by rw [sqrtN, Sweep.forceNat_eq, h]⟩

theorem taylor_eq {α : Type} (c n k x : Nat) : ∃ l, ∀ f : List Int → α, taylor c n k x f = f l := by
  induction n generalizing k x with
  | zero => exact ⟨[], fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l, h⟩ := ih (k+1) (x*(2*k+1)/(2*(k+1)*c))
    exact ⟨_, fun f => by rw [taylor, Sweep.forceNat_eq, h]⟩

/-- No odd multiple `z/2^25` is near `1/sqrt a`. -/
def Far (a : Rat) : Prop := ∀ z : Nat, z % 2 = 1 →
  a*((z:Rat)/2^25)*((z:Rat)/2^25) ≤ 1 - 1/2^42 ∨ 1 + 1/2^42 ≤ a*((z:Rat)/2^25)*((z:Rat)/2^25)

theorem far_of {a p z : Rat} (a1 : 1 ≤ a) (z0 : 0 ≤ z) (p0 : 1/2^50 ≤ p)
    (lo : a*(p - 1/2^50)*(p - 1/2^50) ≤ 1) (hi : 1 ≤ a*(p + 1/2^50)*(p + 1/2^50))
    (h : p + (1/2^43 + 1/2^49) ≤ z ∨ z + (1/2^43 + 1/2^49) ≤ p) :
    a*z*z ≤ 1 - 1/2^42 ∨ 1 + 1/2^42 ≤ a*z*z := by
  have a0 : 0 ≤ a := by grind
  have az := Rat.mul_nonneg a0 z0
  rcases h with h | h
  · right
    -- `w` lies between.
    obtain ⟨w, hw⟩ : ∃ w, w = z - (1/2^43 + 1/2^50) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by grind
    have d := Rat.mul_nonneg a0 (Rat.mul_nonneg (show 0 ≤ w - (p + 1/2^50) by grind)
      (show 0 ≤ w + (p + 1/2^50) by grind))
    have one : 1 ≤ a*w*w := by grind
    have aw := Rat.mul_nonneg a0 w0
    have big : 1 ≤ a*w := by
      apply Rat.not_lt.mp
      intro lt
      have x := Rat.mul_nonneg (show 0 ≤ 1 - a*w by grind) w0
      have y := Rat.mul_nonneg (show 0 ≤ a - 1 by grind) w0
      grind
    have := Rat.mul_nonneg a0 (show (0:Rat) ≤ (1/2^43 + 1/2^50)*(1/2^43 + 1/2^50) by decide +kernel)
    rw [show z = w + (1/2^43 + 1/2^50) by grind]
    grind
  · left
    obtain ⟨w, hw⟩ : ∃ w, w = z + (1/2^43 + 1/2^50) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by grind
    have d := Rat.mul_nonneg a0 (Rat.mul_nonneg (show 0 ≤ (p - 1/2^50) - w by grind)
      (show 0 ≤ w + (p - 1/2^50) by grind))
    have one : a*w*w ≤ 1 := by grind
    have sq := Rat.mul_nonneg a0 (show (0:Rat) ≤ (1/2^43 + 1/2^50)*(1/2^43 + 1/2^50) by decide +kernel)
    have form : a*w*w = a*z*z + 2*(1/2^43 + 1/2^50)*(a*z) +
      a*((1/2^43 + 1/2^50)*(1/2^43 + 1/2^50)) := by rw [hw]; grind
    by_cases c : 1 - 1/2^10 ≤ a*z
    · grind
    · have x := Rat.mul_nonneg (show 0 ≤ a - 1 by grind) (Rat.mul_nonneg z0 z0)
      have y := Rat.mul_nonneg (show 0 ≤ (1 - 1/2^10) - a*z by grind) z0
      have w := Rat.mul_nonneg (show 0 ≤ (1 - 1/2^10) - a*z by grind) (show 0 ≤ (1 - 1/2^10) + a*z by grind)
      have v := Rat.mul_nonneg (show 0 ≤ a - 1 by grind) (Rat.mul_nonneg az z0)
      grind

theorem follows_sound {K c : Nat} {q : List Int} (ok : follows K c q = true) {j : Int}
    (hj : j.natAbs ≤ half) :
    let p : Rat := eval q j/2^150
    let a : Rat := (K*(c+j) : Int)/2^23
    1/2^50 ≤ p ∧ a*(p - 1/2^50)*(p - 1/2^50) ≤ 1 ∧ 1 ≤ a*(p + 1/2^50)*(p + 1/2^50) := by
  simp only [follows, Bool.and_eq_true] at ok
  have up := positive_sound ok.1.1 hj
  have dn := positive_sound ok.1.2 hj
  have p0 := positive_sound ok.2 hj
  simp only [eval_add, eval_mul, eval_scale, eval] at up dn p0
  generalize eval q j = v at *
  have line : ((K*c : Nat) : Int) + j*((K : Nat) + j*0) = K*(c+j) := by push_cast; grind
  rw [line] at up dn
  generalize (K:Int)*(c+j) = k at *
  have up := Rat.intCast_le_intCast.mpr up
  have dn := Rat.intCast_le_intCast.mpr dn
  have p0 := Rat.intCast_le_intCast.mpr p0
  have e1 : ((err : Int) : Rat) = 2^100 := by decide +kernel
  have e2 : ((target : Int) : Rat) = 2^323 := by decide +kernel
  push_cast [e1, e2] at up dn p0
  dsimp only
  refine ⟨by grind, ?_, ?_⟩ <;> grind

theorem cell_sound {s : Moments} (hs : s.Of 98 (2^12)) {K c x : Nat} {l : List Nat}
    (ok : cell s K c x l = true) (hc : half ≤ c) {n : Nat} (hn : n < 2^17) (hl : n ∉ l)
    (big : 2^23 ≤ K*(c - half + n)) : Far (((K*(c - half + n) : Nat) : Rat)/2^23) := by
  obtain ⟨q, hq⟩ := taylor_eq (α := Bool) c 7 0 x
  rw [cell, hq, Bool.and_eq_true] at ok
  have h16 : half = 2^16 := rfl
  have near := follows_sound ok.1 (j := (n:Int) - half) (by omega)
  have e : ((K:Int)*(c + ((n:Int) - half)) : Int) = ((K*(c - half + n) : Nat) : Int) := by
    push_cast [Int.natCast_sub hc]; grind
  dsimp only at near
  rw [e, Rat.intCast_natCast] at near
  have a1 : (1:Rat) ≤ ((K*(c - half + n) : Nat) : Rat)/2^23 := by
    have : ((2^23 : Nat) : Rat) ≤ ((K*(c - half + n) : Nat) : Rat) := Rat.natCast_le_natCast.mpr big
    rw [show ((2^23 : Nat) : Rat) = 2^23 by decide +kernel] at this
    grind
  generalize K*(c - half + n) = k at *
  intro z hz
  have far := Sweep.sweep_sound hs ok.2 (m := n) (by omega) hl (z := (z:Int)) (by omega)
  rw [Sweep.eval_move, show (n:Int) + -(half:Int) = n - half by omega] at far
  generalize eval q ((n:Int) - half) = v at *
  have z0 : (0:Rat) ≤ (z:Rat)/2^25 := by
    have : (0:Rat) ≤ z := by exact_mod_cast Nat.zero_le z
    grind
  refine far_of a1 z0 near.1 near.2.1 near.2.2 ?_
  have d : dist = 2^107 + 2^101 := rfl
  rcases (show v + (2^107 + 2^101) ≤ z*2^125 ∨ (z:Int)*2^125 + (2^107 + 2^101) ≤ v by omega) with h | h
  · left
    have h := Rat.intCast_le_intCast.mpr h
    push_cast at h
    grind
  · right
    have h := Rat.intCast_le_intCast.mpr h
    push_cast at h
    grind

theorem cells_sound {s : Moments} (hs : s.Of 98 (2^12)) {K b : Nat} {ls : List (List Nat)} {x : Nat}
    (ok : cells s K ls (b + half) x = true) {m : Nat} (lo : b ≤ m) (hi : m < b + 2^17*ls.length)
    (hl : m ∉ skipped ls b) (big : 2^23 ≤ K*m) : Far (((K*m : Nat) : Rat)/2^23) := by
  induction ls generalizing b x with
  | nil => simp at hi; omega
  | cons l ls ih =>
    obtain ⟨y, hy⟩ := sqrtN_eq (α := Bool) (target/(K*(b + half))) 6 x
    rw [cells, hy, Sweep.forceNat_eq, Bool.and_eq_true] at ok
    rw [skipped, List.mem_append, not_or] at hl
    have h16 : half = 2^16 := rfl
    rw [List.length_cons] at hi
    by_cases here : m < b + 2^17
    · have e : b + half - half + (m - b) = m := by omega
      have := cell_sound hs ok.1 (by omega) (n := m - b) (by omega)
        (fun mem => hl.1 (List.mem_map.mpr ⟨_, mem, by omega⟩)) (by rwa [e])
      rwa [e] at this
    · exact ih (b := b + 2*half) (by rw [show b + 2*half + half = b + half + 2*half by omega]; exact ok.2)
        (by omega) (by omega) hl.2

theorem clear_sound {K : Nat} {ls : List (List Nat)} (ok : ∀ g < 8, clear K ls g = true)
    (len : ls.length = 64) {m : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hl : m ∉ points ls)
    (hK : 0 < K) : Far (((K*m : Nat) : Rat)/2^23) := by
  have hg : (m - 2^23)/2^20 < 8 := by omega
  have c := ok _ hg
  rw [clear, Sweep.forceMoments_eq] at c
  refine cells_sound (moments_of 98 12) c (by omega) ?_ (fun mem => hl ?_)
    (Nat.le_trans lo (Nat.le_mul_of_pos_left m hK))
  · unfold group
    rw [List.length_take, List.length_drop, len]
    omega
  · exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, mem⟩

end AsIf.Rsqrt
