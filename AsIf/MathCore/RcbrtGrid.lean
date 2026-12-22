import AsIf.Float.Sweep

/-!
`1/cbrt a` stays away from the midpoints of binary32. The arguments are `a = K*m/2^23` with
`K = 2^r` and `r < 3`. A cell of `2^17` consecutive `m` has one Taylor polynomial of `a^(-1/3)`.
Exact arithmetic bounds its error, and a sweep compares it with all midpoints. Nothing depends
on how the polynomials were found, and nothing is claimed about the listed inputs.
-/

namespace AsIf.Rcbrt
open Packed Poly

/-- Polynomials have the unit `2^-150` and the error `2^-50`. -/
def err : Nat := 2^100

/-- The distance `2^-44 + 2^-50` that the sweep proves. -/
def dist : Nat := 2^106 + 2^100

/-- Half of a cell. -/
def half : Nat := 2^16

/-- `a*p^3 = 1` in these units, for `a = K*m/2^23` and `p = q/2^150`. -/
def target : Nat := 2^473

/-- Newton steps for the cube root of `N`. Nothing depends on convergence. -/
noncomputable def cbrtN {α : Type} (N : Nat) : Nat → Nat → (Nat → α) → α
  | 0, x, f => f x
  | n+1, x, f => Sweep.forceNat ((2*x + N/(x*x))/3) fun x => cbrtN N n x f

/-- The coefficients of `x*(1 + j/c)^(-1/3)` from the power `k` on, given the one of `j^k`. -/
noncomputable def taylor {α : Type} (c : Nat) : Nat → Nat → Nat → (List Int → α) → α
  | 0, _, _, f => f []
  | n+1, k, x, f => Sweep.forceNat (x*(3*k+1)/(3*(k+1)*c)) fun y =>
    taylor c n (k+1) y fun l => f ((bif Nat.beq (k%2) 0 then (x:Int) else -(x:Int)) :: l)

/-- `K*(c+j)*(q-err)^3 ≤ target ≤ K*(c+j)*(q+err)^3` and `err ≤ q` for `|j| ≤ half`. -/
def follows (K c : Nat) (q : List Int) : Bool :=
  let line : List Int := [(K*c : Nat), (K : Nat)]
  let up := add q [(err : Int)]
  let dn := add q [-(err : Int)]
  positive (add (mul (mul (mul up up) up) line) [-(target : Int)]) half &&
    positive (add [(target : Int)] (scale (-1) (mul (mul (mul dn dn) dn) line))) half &&
    positive dn half

/-- The cell with center `c` and `1/cbrt` near `x/2^150` there. -/
noncomputable def cell (s : Moments) (K c x : Nat) (l : List Nat) : Bool :=
  taylor c 7 0 x fun q => follows K c q &&
    Sweep.sweep s 98 12 65 60 dist 32 (Sweep.move (-(half : Int)) q) l

/-- Consecutive cells with their skipped inputs, as offsets. -/
noncomputable def cells (s : Moments) (K : Nat) : List (List Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | l::ls, c, x => cbrtN (target/(K*c)) 6 x fun x =>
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

theorem cbrtN_eq {α : Type} (N n x : Nat) : ∃ y, ∀ f : Nat → α, cbrtN N n x f = f y := by
  induction n generalizing x with
  | zero => exact ⟨x, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨y, h⟩ := ih ((2*x + N/(x*x))/3)
    exact ⟨y, fun f => by rw [cbrtN, Sweep.forceNat_eq, h]⟩

theorem taylor_eq {α : Type} (c n k x : Nat) : ∃ l, ∀ f : List Int → α, taylor c n k x f = f l := by
  induction n generalizing k x with
  | zero => exact ⟨[], fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l, h⟩ := ih (k+1) (x*(3*k+1)/(3*(k+1)*c))
    exact ⟨_, fun f => by rw [taylor, Sweep.forceNat_eq, h]⟩

/-- `1/cbrt a` lies in `[u, w]`, an interval shorter than `2^-49`, and every odd multiple of
`2^-25` is at least `2^-44` outside it. -/
def Far (a : Rat) : Prop := ∃ u w : Rat, 0 ≤ u ∧ a*u*u*u ≤ 1 ∧ 1 ≤ a*w*w*w ∧ w - u ≤ 1/2^49 ∧
  ∀ z : Nat, z % 2 = 1 → (z:Rat)/2^25 + 1/2^44 ≤ u ∨ w + 1/2^44 ≤ (z:Rat)/2^25

theorem follows_sound {K c : Nat} {q : List Int} (ok : follows K c q = true) {j : Int}
    (hj : j.natAbs ≤ half) :
    let p : Rat := eval q j/2^150
    let a : Rat := (K*(c+j) : Int)/2^23
    0 ≤ p - 1/2^50 ∧ a*(p - 1/2^50)*(p - 1/2^50)*(p - 1/2^50) ≤ 1 ∧
      1 ≤ a*(p + 1/2^50)*(p + 1/2^50)*(p + 1/2^50) := by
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
  have e2 : ((target : Int) : Rat) = 2^473 := by decide +kernel
  push_cast [e1, e2] at up dn p0
  dsimp only
  refine ⟨by grind, ?_, ?_⟩ <;> grind

theorem cell_sound {s : Moments} (hs : s.Of 98 (2^12)) {K c x : Nat} {l : List Nat}
    (ok : cell s K c x l = true) (hc : half ≤ c) {n : Nat} (hn : n < 2^17) (hl : n ∉ l) :
    Far (((K*(c - half + n) : Nat) : Rat)/2^23) := by
  obtain ⟨q, hq⟩ := taylor_eq (α := Bool) c 7 0 x
  rw [cell, hq, Bool.and_eq_true] at ok
  have h16 : half = 2^16 := rfl
  have near := follows_sound ok.1 (j := (n:Int) - half) (by omega)
  have e : ((K:Int)*(c + ((n:Int) - half)) : Int) = ((K*(c - half + n) : Nat) : Int) := by
    push_cast [Int.natCast_sub hc]; grind
  dsimp only at near
  rw [e, Rat.intCast_natCast] at near
  generalize ((K*(c - half + n) : Nat) : Rat) = k at *
  generalize hv : eval q ((n:Int) - half) = v at near
  refine ⟨(v:Rat)/2^150 - 1/2^50, (v:Rat)/2^150 + 1/2^50, near.1, near.2.1, near.2.2, by grind,
    fun z hz => ?_⟩
  have far := Sweep.sweep_sound hs ok.2 (m := n) (by omega) hl (z := (z:Int)) (by omega)
  rw [Sweep.eval_move, show (n:Int) + -(half:Int) = n - half by omega, hv] at far
  have d : dist = 2^106 + 2^100 := rfl
  rcases (show v + (2^106 + 2^100) ≤ z*2^125 ∨ (z:Int)*2^125 + (2^106 + 2^100) ≤ v by omega) with h | h
  · right
    have h := Rat.intCast_le_intCast.mpr h
    push_cast at h
    grind
  · left
    have h := Rat.intCast_le_intCast.mpr h
    push_cast at h
    grind

theorem cells_sound {s : Moments} (hs : s.Of 98 (2^12)) {K b : Nat} {ls : List (List Nat)} {x : Nat}
    (ok : cells s K ls (b + half) x = true) {m : Nat} (lo : b ≤ m) (hi : m < b + 2^17*ls.length)
    (hl : m ∉ skipped ls b) : Far (((K*m : Nat) : Rat)/2^23) := by
  induction ls generalizing b x with
  | nil => simp at hi; omega
  | cons l ls ih =>
    obtain ⟨y, hy⟩ := cbrtN_eq (α := Bool) (target/(K*(b + half))) 6 x
    rw [cells, hy, Sweep.forceNat_eq, Bool.and_eq_true] at ok
    rw [skipped, List.mem_append, not_or] at hl
    have h16 : half = 2^16 := rfl
    rw [List.length_cons] at hi
    by_cases here : m < b + 2^17
    · have e : b + half - half + (m - b) = m := by omega
      have := cell_sound hs ok.1 (by omega) (n := m - b) (by omega)
        (fun mem => hl.1 (List.mem_map.mpr ⟨_, mem, by omega⟩))
      rwa [e] at this
    · exact ih (b := b + 2*half) (by rw [show b + 2*half + half = b + half + 2*half by omega]; exact ok.2)
        (by omega) (by omega) hl.2

theorem clear_sound {K : Nat} {ls : List (List Nat)} (ok : ∀ g < 8, clear K ls g = true)
    (len : ls.length = 64) {m : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) (hl : m ∉ points ls) :
    Far (((K*m : Nat) : Rat)/2^23) := by
  have hg : (m - 2^23)/2^20 < 8 := by omega
  have c := ok _ hg
  rw [clear, Sweep.forceMoments_eq] at c
  refine cells_sound (moments_of 98 12) c (by omega) ?_ (fun mem => hl ?_)
  · unfold group
    rw [List.length_take, List.length_drop, len]
    omega
  · exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hg, mem⟩

end AsIf.Rcbrt
