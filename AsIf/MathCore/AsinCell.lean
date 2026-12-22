import AsIf.MathCore.ExpCell
import AsIf.MathCore.AlgTools

/-!
A walk over the rounding midpoints of an inverse trigonometric function. The midpoint `t` is the
result for the input `sin t` or `cos t`, so the function is wrong only if an input word lies within
the arithmetic error of that number. A cell covers consecutive midpoints. The kernel shows that the
Taylor polynomial stays away from all input words, except at listed midpoints, and runs the
function on the words next to those.
-/

namespace AsIf.Arc
open Packed Poly Sweep EFT.Lane MathCore
set_option exponentiation.threshold 6000
open Cell (moveI moveI_eq stretchI stretchI_eq stretch affine eval_affine forceInts forceInts_eq ones)

instance (w : W) : Decidable (finite w) := by unfold finite; infer_instance

/-! The Taylor polynomial at the numerators `m` of `m/2^g`. -/

/-- The coefficients of `2^(g*n) * p(m/2^g)`. -/
def lineFrom (g : Nat) : Nat → List Int → List Int
  | _, [] => []
  | n, c::l => c*2^(g*n) :: lineFrom g (n-1) l

/-- The midpoints `(m0+2*i)/2^g` for `i < n`. The inputs near them are multiples of `2^-h`, and those
within `d/2^88` matter. The kernel tests blocks of `2^k` midpoints with a polynomial with `deg`
coefficients in units of `2^-e`, which moves it by at most `c/2^88`. `skip` lists the midpoints with
such an input. For `k = 0` all of them are checked. -/
structure Cell where
  cos : Bool
  g : Nat
  m0 : Nat
  n : Nat
  h : Nat
  d : Nat
  k : Nat
  deg : Nat
  e : Nat
  c : Nat
  skip : List Nat

variable (T : Bool → List Int) (u : Cell)

/-- The Taylor polynomials have 36 coefficients in units of `2^-160`. -/
def Cell.unit : Nat := 160 + 35*u.g

/-- The polynomial in `i`, in units of `2^-u.unit`. -/
def Cell.line : List Int := affine 1 2 u.m0 (lineFrom u.g 35 (T u.cos))

noncomputable def Cell.withLine {α : Type} (f : List Int → α) : α :=
  moveI u.m0 (lineFrom u.g 35 (T u.cos)) fun p => stretchI 2 1 p f

theorem Cell.withLine_eq {α : Type} (f : List Int → α) : u.withLine T f = f (u.line T) := by
  simp only [Cell.withLine, moveI_eq, stretchI_eq]; rfl

/-- `d/2^88` in the unit of the polynomial. -/
def Cell.near : Nat := u.d*2^(u.unit-88)

/-- One step of the grid of the inputs. -/
def Cell.step : Nat := 2^(u.unit-u.h)

/-! Cut the polynomial to a low degree and a short unit. -/

noncomputable def low {α : Type} (M : Nat) : Nat → List Int → (List Int → α) → α
  | 0, _, f => f []
  | _, [], f => f []
  | n+1, c::l, f => forceInt (c/(M:Int)) fun c => low M n l fun l => f (c::l)

def cutList (M : Nat) : Nat → List Int → List Int
  | 0, _ => []
  | _, [] => []
  | n+1, c::l => c/(M:Int) :: cutList M n l

theorem low_eq {α : Type} (M n : Nat) (l : List Int) (f : List Int → α) :
    low M n l f = f (cutList M n l) := by
  induction n generalizing l f with
  | zero => cases l <;> rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons c l => simp only [low, forceInt_eq, ih, cutList]

/-- What the cut may change for arguments up to `B`. -/
def loss (M B : Nat) : Nat → List Int → Nat
  | _, [] => 0
  | 0, l => size l B
  | n+1, _::l => M + B*loss M B n l

theorem cut_near {M B : Nat} (hM : 0 < M) (n : Nat) (l : List Int) {i : Nat} (hi : i ≤ B) :
    (eval l i - M*eval (cutList M n l) i).natAbs ≤ loss M B n l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [eval, cutList]
    | cons c l =>
      simp only [cutList, eval, loss, Int.mul_zero, Int.sub_zero]
      exact size_bound (c::l) (x := i) (by omega)
  | succ n ih =>
    cases l with
    | nil => simp [eval, cutList]
    | cons c l =>
      simp only [cutList, eval, loss]
      have := ih l
      have m := Int.mul_ediv_add_emod c M
      have a := Int.emod_nonneg c (show (M:Int) ≠ 0 by omega)
      have b := Int.emod_lt_of_pos c (show (0:Int) < M by omega)
      have e : c + (i:Int) * eval l i - M * (c / M + i * eval (cutList M n l) i) =
          c % M + i * (eval l i - M*eval (cutList M n l) i) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_left_comm (M:Int) i]; omega
      rw [e]
      have p := Nat.mul_le_mul hi this
      rw [show i * (eval l i - M*eval (cutList M n l) i).natAbs =
        ((i:Int) * (eval l i - M*eval (cutList M n l) i)).natAbs by
          rw [Int.natAbs_mul, Int.natAbs_natCast]] at p
      generalize (i:Int) * (eval l i - M*eval (cutList M n l) i) = y at *
      omega

/-- Add a constant. -/
def raise (c : Int) : List Int → List Int
  | [] => []
  | a::l => (a+c)::l

theorem eval_raise (c : Int) {l : List Int} (h : l ≠ []) (x : Int) :
    eval (raise c l) x = eval l x + c := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp only [raise, eval]; omega

def Cell.blocks : Nat := (u.n + 2^u.k - 1)/2^u.k

/-- The shape of the lanes. -/
def Cell.t : Nat := 3*u.k + 26
def Cell.w : Nat := 6*u.k + 28

/-- No listed input: the sweep over the odd multiples of half a step. -/
noncomputable def Cell.clear : Bool :=
  Nat.beq u.k 0 || u.withLine T fun p =>
    Nat.ble u.e u.unit && Nat.ble 88 u.e && Nat.ble (u.h+1+u.t) u.e && Nat.ble 4 u.deg &&
    forceNat (2^(u.unit-u.e)) fun M => forceNat (loss M (u.blocks*2^u.k) u.deg p) fun R =>
    Nat.ble R (u.c*2^(u.unit-88)) && low M u.deg p fun q => !q.isEmpty &&
    forceMoments (moments u.w u.k) fun s =>
    sweep s u.w u.k (u.e-u.h-1-u.t) u.t ((u.d+u.c)*2^(u.e-88)) u.blocks
      (raise (2^(u.e-u.h-1)) q) u.skip

theorem Cell.clear_sound {u : Cell} (h : u.clear T = true) (hk : u.k ≠ 0) {i : Nat} (hi : i < u.n)
    (hs : i ∉ u.skip) (N : Int) : u.near ≤ (eval (u.line T) i - N*u.step).natAbs := by
  unfold Cell.clear at h
  rw [Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h
  · exact absurd h hk
  rw [Cell.withLine_eq] at h
  simp only [forceNat_eq, low_eq, forceMoments_eq, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, d4⟩, r, full, h⟩ := h
  have block : i < u.blocks*2^u.k := by
    have := Nat.lt_div_mul_add (a := u.n + 2^u.k - 1) (Nat.pow_pos (n := u.k) (show 0 < 2 by decide))
    unfold Cell.blocks
    omega
  have M0 : 0 < 2^(u.unit-u.e) := Nat.pow_pos (by decide)
  have near := Nat.le_trans (cut_near M0 u.deg (u.line T) (Nat.le_of_lt block)) r
  have ne : cutList (2^(u.unit-u.e)) u.deg (u.line T) ≠ [] := by
    intro n
    rw [n] at full
    cases full
  have far := sweep_sound (moments_of u.w u.k) h block hs (z := 2*N+1) (by omega)
  rw [eval_raise _ ne, show u.e-u.h-1-u.t+u.t = u.e-u.h-1 by omega] at far
  generalize eval (cutList (2^(u.unit-u.e)) u.deg (u.line T)) i = q at *
  generalize eval (u.line T) i = P at *
  unfold Cell.near Cell.step
  -- Everything in the long unit.
  have s1 : (2:Int)^(u.e-u.h) = 2*2^(u.e-u.h-1) := by
    have := Int.pow_succ (2:Int) (u.e-u.h-1)
    rw [show (u.e-u.h-1).succ = u.e-u.h by omega] at this
    omega
  have s2 : 2^(u.unit-u.h) = 2^(u.unit-u.e)*2^(u.e-u.h) := by rw [← Nat.pow_add]; congr 1; omega
  have s3 : 2^(u.unit-88) = 2^(u.unit-u.e)*2^(u.e-88) := by rw [← Nat.pow_add]; congr 1; omega
  have e : q + 2^(u.e-u.h-1) - (2*N+1)*2^(u.e-u.h-1) = q - N*2^(u.e-u.h) := by rw [s1]; grind
  rw [e] at far
  rw [s3] at near ⊢
  rw [s2]
  generalize 2^(u.e-88) = D at *
  generalize 2^(u.unit-u.e) = M at *
  have g : ((2^(u.e-u.h) : Nat) : Int) = 2^(u.e-u.h) := by push_cast; rfl
  rw [Int.natCast_mul, g]
  generalize (2:Int)^(u.e-u.h) = H at *
  have f2 := Nat.mul_le_mul_left M far
  rw [show M * (q - N*H).natAbs = (M*(q - N*H) : Int).natAbs by
    rw [Int.natAbs_mul, Int.natAbs_natCast]] at f2
  have e2 : (M:Int)*(q - N*H) = M*q - N*(M*H) := by grind
  rw [e2] at f2
  have e3 : M*((u.d+u.c)*D) = u.d*(M*D) + u.c*(M*D) := by grind
  rw [e3] at f2
  generalize u.c*(M*D) = X at *
  generalize M*D = X' at *
  generalize N*((M:Int)*H) = Y at *
  generalize (M:Int)*q = Z at *
  omega

/-! The words next to a listed midpoint. -/

noncomputable def evalI {α : Type} : List Int → Int → (Int → α) → α
  | [], _, f => f 0
  | c::l, x, f => evalI l x fun r => forceInt (c + x*r) f

theorem evalI_eq {α : Type} (l : List Int) (x : Int) (f : Int → α) : evalI l x f = f (eval l x) := by
  induction l generalizing f with
  | nil => rfl
  | cons c l ih => simp only [evalI, ih, forceInt_eq, eval]

/-- A word that may have the value `N/2^h`. The caller compares its value. -/
noncomputable def wordAt (N : Int) (h : Nat) : W :=
  BitVec.ofNat 32 (roundOnce (N.natAbs*2^(298-h)) + cond (decide (N < 0)) (2^31) 0)

/-- `good` holds for the word with the value `N/2^h`, if there is one in a normal binade below 1. -/
noncomputable def goodAt (good : W → Bool) (N : Int) (h : Nat) : Bool :=
  Nat.blt N.natAbs (2^23) || Nat.ble (2^h) N.natAbs ||
    forceWord (wordAt N h) fun w => decide (val w = N*2^(149-h)) && decide (finite w) && good w

theorem goodAt_sound {good : W → Bool} {N : Int} {h : Nat} (g : goodAt good N h = true)
    (lo : 2^23 ≤ N.natAbs) (hi : N.natAbs < 2^h) {x : W} (fx : finite x)
    (e : val x = N*2^(149-h)) : good x = true := by
  simp only [goodAt, forceWord_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    decide_eq_true_eq] at g
  rcases g with (g | g) | ⟨⟨v, f⟩, g⟩
  · omega
  · omega
  · have ne : val x ≠ 0 := by
      rw [e]
      have : (2:Int)^(149-h) ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
      exact Int.mul_ne_zero (by omega) this
    rwa [word_eq fx f (e.trans v.symm) ne]

/-- All numbers `N` with `N*S` within `D` of `P`. -/
noncomputable def around (f : Int → Bool) (P : Int) (D S : Nat) : Bool :=
  forceInt ((P-D)/(S:Int)) fun a => forceInt ((P+D)/(S:Int)) fun b =>
  (List.range (b-a+1).toNat).all fun j => f (a+j)

theorem around_sound {f : Int → Bool} {P : Int} {D S : Nat} (h : around f P D S = true)
    (hS : 0 < S) {N : Int} (near : (P - N*S).natAbs < D) : f N = true := by
  simp only [around, forceInt_eq, List.all_eq_true, List.mem_range] at h
  have s : (0:Int) < S := by omega
  have a : (P-D)/(S:Int) ≤ N := by
    have := Int.ediv_le_ediv s (show P-D ≤ N*S by omega)
    rwa [Int.mul_ediv_cancel _ (by omega)] at this
  have b : N ≤ (P+D)/(S:Int) := (Int.le_ediv_iff_mul_le s).mpr (by omega)
  have := h (N - (P-D)/(S:Int)).toNat (by omega)
  rwa [show (P-D)/(S:Int) + ((N - (P-D)/(S:Int)).toNat : Int) = N by omega] at this

/-- The listed midpoints. -/
def Cell.hits : List Nat := if u.k = 0 then List.range u.n else u.skip

noncomputable def Cell.hitsOk (good : W → Bool) : Bool :=
  u.withLine T fun p => forceNat u.near fun D => forceNat u.step fun S =>
  u.hits.all fun i => Nat.ble u.n i || evalI p i fun P => around (fun N => goodAt good N u.h) P D S

/-- The inputs near the cell are at least `2^(23-h)` in size, so they are multiples of `2^-h`. -/
noncomputable def Cell.ends : Bool :=
  Nat.blt 0 u.n && Nat.beq (u.m0 % 2) 1 && Nat.ble 88 u.unit && Nat.ble u.h 149 && u.withLine T fun p =>
  evalI p 0 fun a => evalI p (u.n-1 : Nat) fun b => forceNat (2^23*u.step + u.near) fun c =>
    (decide ((c:Int) ≤ a) && decide ((c:Int) ≤ b)) || (decide (a ≤ -(c:Int)) && decide (b ≤ -(c:Int)))

/-- **An input within the tolerance of a midpoint is fine.** -/
theorem Cell.sound {u : Cell} {good : W → Bool} (cl : u.clear T = true)
    (ho : u.hitsOk T good = true) {i : Nat} (hi : i < u.n) {N : Int}
    (near : (eval (u.line T) i - N*u.step).natAbs < u.near) (lo : 2^23 ≤ N.natAbs)
    (hN : N.natAbs < 2^u.h) {x : W} (fx : finite x) (e : val x = N*2^(149-u.h)) :
    good x = true := by
  have mem : i ∈ u.hits := by
    unfold Cell.hits
    split
    · exact List.mem_range.mpr hi
    · rename_i hk
      apply Decidable.byContradiction
      intro n
      have := Cell.clear_sound T cl hk hi n N
      omega
  unfold Cell.hitsOk at ho
  rw [Cell.withLine_eq] at ho
  simp only [forceNat_eq, evalI_eq, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at ho
  rcases ho i mem with h | h
  · omega
  · exact goodAt_sound (around_sound h (Nat.pow_pos (by decide)) near) lo hN fx e

/-- The result `y` for the input `x`: `x` lies between the sines of the two midpoints next to `y`, or
between their cosines, which fall. `2^-r` is the error of the polynomial. No result is above `top`. -/
noncomputable def between (T : Bool → List Int) (cos : Bool) (r top : Nat) (x y : W) : Bool :=
  forceNat y.toNat fun i => Nat.blt 0 i && Nat.ble i top &&
  forceInt (val x*2^5261) fun X => forceNat (2^(5410-r)) fun E =>
  evalI (lineFrom 150 35 (T cos)) (mid (i-1) : Nat) fun a =>
  evalI (lineFrom 150 35 (T cos)) (mid i : Nat) fun b =>
    cond cos (decide (X + E ≤ a) && decide (b + E ≤ X)) (decide (a + E ≤ X) && decide (X + E ≤ b))

theorem between_spec {T : Bool → List Int} {cos : Bool} {r top : Nat} {x y : W}
    (h : between T cos r top x y = true) : 0 < y.toNat ∧ y.toNat ≤ top ∧
      let P := fun i => eval (lineFrom 150 35 (T cos)) (mid i : Nat)
      let E := ((2^(5410-r) : Nat) : Int)
      if cos = true then val x*2^5261 + E ≤ P (y.toNat-1) ∧ P y.toNat + E ≤ val x*2^5261
      else P (y.toNat-1) + E ≤ val x*2^5261 ∧ val x*2^5261 + E ≤ P y.toNat := by
  simp only [between, forceNat_eq, forceInt_eq, evalI_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  have h := h.2
  cases cos <;> simpa using h

/-! Cells that cover all odd numerators from `a` to `b`. -/

def cover (g b : Nat) : Nat → List Cell → Bool
  | a, [] => Nat.ble b a
  | a, u::l => Nat.beq u.g g && Nat.ble u.m0 a && cover g b (u.m0+2*u.n) l

theorem cover_sound {g a b : Nat} {l : List Cell} (h : cover g b a l = true)
    (odd : ∀ u ∈ l, u.m0 % 2 = 1) {z : Nat} (hz : z % 2 = 1) (lo : a ≤ z) (hi : z < b) :
    ∃ u ∈ l, u.g = g ∧ ∃ i < u.n, z = u.m0 + 2*i := by
  induction l generalizing a with
  | nil => simp only [cover, Nat.ble_eq] at h; omega
  | cons u l ih =>
    simp only [cover, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    have o := odd u List.mem_cons_self
    by_cases c : z < u.m0 + 2*u.n
    · exact ⟨u, List.mem_cons_self, h.1.1, (z-u.m0)/2, by omega, by omega⟩
    · obtain ⟨v, m, r⟩ := ih h.2 (fun v hv => odd v (List.mem_cons_of_mem _ hv)) (by omega)
      exact ⟨v, List.mem_cons_of_mem _ m, r⟩

/-- A long list is checked in pieces of `c` elements, one theorem each. -/
theorem all_pieces {α : Type} {p : α → Bool} {l : List α} (c n : Nat) (h : l.length ≤ n*c)
    (each : ∀ i < n, ((l.drop (i*c)).take c).all p = true) : l.all p = true := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [this]; rfl
  | succ n ih =>
    rw [← List.take_append_drop c l, List.all_append, Bool.and_eq_true]
    constructor
    · simpa using each 0 (by omega)
    · refine ih (by rw [List.length_drop, Nat.succ_mul] at *; omega) fun i hi => ?_
      have := each (i+1) (by omega)
      rwa [Nat.succ_mul, Nat.add_comm, ← List.drop_drop] at this

end AsIf.Arc
