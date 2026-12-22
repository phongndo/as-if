import AsIf.Float.Fast32
import AsIf.Float.Sweep

/-!
Many short sweeps in a row. When inputs are far apart, one polynomial serves few of them, so a
binade of inputs is cut into cells. A cell gives a polynomial for the inputs from `start` on, in
units that make the rounding midpoints odd multiples of `2^(v+t)`. All cells of a family share
the lanes and one ascending list of skipped inputs. Nothing here depends on the function.
-/

namespace AsIf.Cell
open Packed Poly Sweep EFT.Lane

/-! Polynomials, with every coefficient evaluated once. -/

noncomputable def forceInts {α : Type} : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => forceInt a fun a => forceInts l fun l => f (a::l)

theorem forceInts_eq {α : Type} (l : List Int) (f : List Int → α) : forceInts l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [forceInts, forceInt_eq, ih]

noncomputable def blendI {α : Type} (s : Int) : List Int → List Int → (List Int → α) → α
  | a::x, b::y, f => forceInt (a + s*b) fun c => blendI s x y fun l => f (c::l)
  | x, _, f => f x

theorem blendI_eq {α : Type} (s : Int) (x y : List Int) (f : List Int → α) :
    blendI s x y f = f (blend s x y) := by
  induction x generalizing y f with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => simp only [blendI, forceInt_eq, ih, blend]

/-- `Sweep.move`, the coefficients of `p(x + s)`. -/
noncomputable def moveI {α : Type} (s : Int) : List Int → (List Int → α) → α
  | [], f => f []
  | a::l, f => moveI s l fun q => blendI s (a::q) q f

theorem moveI_eq {α : Type} (s : Int) (l : List Int) (f : List Int → α) :
    moveI s l f = f (move s l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [moveI, ih, blendI_eq, move]

/-- The coefficients of `a * p(c*x)`. -/
def stretch (c : Int) : Int → List Int → List Int
  | _, [] => []
  | a, b::l => a*b :: stretch c (a*c) l

theorem eval_stretch (c a : Int) (l : List Int) (x : Int) :
    eval (stretch c a l) x = a * eval l (c*x) := by
  induction l generalizing a with
  | nil => simp [stretch, eval]
  | cons b l ih => simp only [stretch, eval, ih]; grind

noncomputable def stretchI {α : Type} (c : Int) : Int → List Int → (List Int → α) → α
  | _, [], f => f []
  | a, b::l, f => forceInt (a*b) fun d => forceInt (a*c) fun a => stretchI c a l fun l => f (d::l)

theorem stretchI_eq {α : Type} (c a : Int) (l : List Int) (f : List Int → α) :
    stretchI c a l f = f (stretch c a l) := by
  induction l generalizing a f with
  | nil => rfl
  | cons b l ih => simp only [stretchI, forceInt_eq, ih, stretch]

/-- The coefficients of `a * p(c*x + s)`. -/
def affine (a c s : Int) (l : List Int) : List Int := stretch c a (move s l)

theorem eval_affine (a c s : Int) (l : List Int) (x : Int) :
    eval (affine a c s l) x = a * eval l (c*x + s) := by
  rw [affine, eval_stretch, eval_move]

/-! Lanes for polynomials of any degree. One step tests a whole cell, without moving the
polynomial, in wider lanes than those of `Sweep.sweep`. -/

/-- The packed powers `i^m, i^(m+1), ...` of the lane number, `d` of them. -/
def spec (w n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | m, d+1 => pack w (fun i => i^m) n :: spec w n (m+1) d

def dot : List Nat → List Nat → Nat
  | c::l, s::S => c*s + dot l S
  | _, _ => 0

theorem dot_spec {w n d : Nat} (l : List Nat) (m : Nat) (h : l.length ≤ d) :
    dot l (spec w n m d) = pack w (fun i => i^m * valueN l i) n := by
  induction l generalizing m d with
  | nil => simp [dot, valueN, pack_const 0]
  | cons c l ih =>
    cases d with
    | zero => simp at h
    | succ d =>
      rw [spec, dot, ih _ (by simpa using h), ← pack_mul, ← pack_add]
      apply pack_congr
      intro i _
      rw [valueN, Nat.pow_succ]; grind

/-- The coefficients of `p + (n+x)*l(x)`. -/
def up (n : Nat) : Nat → List Nat → List Nat
  | p, [] => [p]
  | p, a::l => (n*a+p) :: up n a l

theorem value_up (n p : Nat) (l : List Nat) (x : Nat) :
    valueN (up n p l) x = p + (n+x)*valueN l x := by
  induction l generalizing p with
  | nil => simp [up, valueN]
  | cons a l ih => simp only [up, valueN, ih]; grind

theorem up_length (n p : Nat) (l : List Nat) : (up n p l).length = l.length + 1 := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [up, ih]

/-- Twice as many lanes. `r` holds the coefficients of `(n+x)^m`. -/
noncomputable def double {α : Type} (n b : Nat) (S : List Nat) : List Nat → List Nat → (List Nat → α) → α
  | _, [], f => f []
  | r, s::T, f => forceNat (s + b*dot r S) fun s => forceList (up n 0 r) fun r =>
    double n b S r T fun l => f (s::l)

theorem double_eq {α : Type} {w n d e m : Nat} {r : List Nat} (hr : ∀ x, valueN r x = (n+x)^m)
    (len : r.length = m+1) (he : m+e = d) (f : List Nat → α) :
    double n (2^(w*n)) (spec w n 0 d) r (spec w n m e) f = f (spec w (2*n) m e) := by
  induction e generalizing m r f with
  | zero => rfl
  | succ e ih =>
    simp only [spec, double, forceNat_eq, forceList_eq]
    rw [ih (m := m+1) (fun x => by rw [value_up, hr, Nat.pow_succ]; grind) (by rw [up_length, len])
      (by omega), dot_spec _ _ (by omega), Nat.two_mul, pack_append]
    simp only [Nat.pow_zero, Nat.one_mul, hr]

/-- The powers below `d` for `2^k` lanes. -/
noncomputable def powers {α : Type} (w d : Nat) : Nat → (List Nat → α) → α
  | 0, f => f (spec w 1 0 d)
  | k+1, f => powers w d k fun S => forceNat (2^k) fun n => forceNat (2^(w*n)) fun b =>
    double n b S [1] S f

theorem powers_eq {α : Type} (w d k : Nat) (f : List Nat → α) :
    powers w d k f = f (spec w (2^k) 0 d) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [powers, ih, forceNat_eq]
    rw [double_eq (m := 0) (by simp [valueN]) rfl (by omega), ← Nat.pow_succ']

/-- The value of the polynomial with `d` coefficients 1. -/
def ones (B : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 1 + B*ones B d

theorem value_le {b B i : Nat} (hi : i ≤ B) (l : List Nat) (h : ∀ a ∈ l, a ≤ b) :
    valueN l i ≤ b*ones B l.length := by
  induction l with
  | nil => simp [valueN]
  | cons a l ih =>
    have := Nat.mul_le_mul hi (ih fun c hc => h c (List.mem_cons_of_mem _ hc))
    have := h a List.mem_cons_self
    simp only [valueN, List.length_cons, ones]
    grind

/-- The conditions on the sizes. -/
def roomy (w B t G d : Nat) : Bool :=
  Nat.blt (2^t + G + 2^(t+1)*ones B d + 2^t*cap) (2^w) && Nat.ble (t+2) w && Nat.ble (2*G) (2^(t+1))

noncomputable def divs {α : Type} (M V : Nat) : List Int → (List Nat → α) → α
  | [], f => f []
  | a::l, f => forceNat (residue M a/V) fun c => divs M V l fun l => f (c::l)

theorem divs_eq {α : Type} (M V : Nat) (l : List Int) (f : List Nat → α) :
    divs M V l f = f (l.map fun a => residue M a/V) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [divs, forceNat_eq, ih, List.map_cons]

theorem pack_mod {w n m : Nat} {f : Nat → Nat} (le : m ≤ n) (h : ∀ i < m, f i < 2^w) :
    pack w f n % 2^(w*m) = pack w f m := by
  rw [show n = m + (n-m) by omega, pack_append, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pack_lt h)]

/-- `p(i)` is at least `D` from every odd multiple of `2^(v+t)` for `i < m ≤ 2^k`, unless `i` is in
`l`. `S` holds the packed powers. Lanes from `m` on are dropped: they belong to the next cell,
where the midpoints may be twice as far apart, so a mark could move them onto a midpoint. -/
noncomputable def once (S : List Nat) (w k v t D m : Nat) (p : List Int) (l : List Nat) : Bool :=
  forceNat (D/2^v + 1 + ones (2^k) p.length) fun G =>
  divs (2^(v+t+1)) (2^v) p fun q =>
  roomy w (2^k) t G p.length && Nat.ble l.length cap && l.all (Nat.blt · (2^k)) &&
  Nat.ble m (2^k) && forceNat (2^(w*m)) fun T =>
  clear (t+1) (2*G) (S.headD 0 % T) (((2^t+G)*S.headD 0 + dot q S + marks w (2^t) l) % T)

/-- What the bits below `2^v` and the multiples of `2^(v+t+1)` contribute. -/
theorem split_value {v t : Nat} (i : Nat) (p : List Int) : ∃ (U : Int) (F : Nat),
    eval p i = 2^v*(2^(t+1)*U + valueN (p.map fun a => residue (2^(v+t+1)) a/2^v) i) + F ∧
      ∀ B, i ≤ B → F ≤ 2^v*ones B p.length := by
  induction p with
  | nil => exact ⟨0, 0, by simp [eval, valueN], by simp⟩
  | cons c p ih =>
    obtain ⟨U, F, e, b⟩ := ih
    have pos : 0 < 2^(v+t+1) := Nat.pow_pos (by decide)
    have V0 : 0 < 2^v := Nat.pow_pos (by decide)
    refine ⟨c / (2^(v+t+1) : Nat) + i*U, residue (2^(v+t+1)) c % 2^v + i*F, ?_, fun B hB => ?_⟩
    · have a := Int.mul_ediv_add_emod c (2^(v+t+1) : Nat)
      rw [← residue_cast pos] at a
      have d : ((2^v * (residue (2^(v+t+1)) c/2^v) + residue (2^(v+t+1)) c%2^v : Nat) : Int) =
        residue (2^(v+t+1)) c := by rw [Nat.div_add_mod]
      simp only [eval, List.map_cons, valueN, e]
      generalize residue (2^(v+t+1)) c = k at *
      push_cast at a d ⊢
      rw [show v+t+1 = v+(t+1) by omega, Int.pow_add] at a ⊢
      grind
    · have := Nat.mod_lt (residue (2^(v+t+1)) c) V0
      have := Nat.mul_le_mul hB (b B hB)
      simp only [List.length_cons, ones]
      grind

theorem once_sound {w k v t D m d : Nat} {p : List Int} {l : List Nat} (hd : p.length ≤ d)
    (pos : 0 < d) (h : once (spec w (2^k) 0 d) w k v t D m p l = true) {i : Nat} (hi : i < m)
    (hl : i ∉ l) {z : Int} (hz : z % 2 = 1) : D ≤ (eval p i - z*2^(v+t)).natAbs := by
  simp only [once, forceNat_eq, divs_eq, roomy, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨size, wide⟩, small⟩, few⟩, inside⟩, real⟩, h⟩ := h
  have head : (spec w (2^k) 0 d).headD 0 = pack w (fun _ => 1) (2^k) := by
    cases d with
    | zero => omega
    | succ d => simp [spec]
  generalize hG : D/2^v + 1 + ones (2^k) p.length = G at *
  obtain ⟨U, F, shape, low⟩ := split_value (v := v) (t := t) i p
  have low := low _ (Nat.le_of_lt (Nat.lt_of_lt_of_le hi real))
  have res : ∀ a ∈ p.map (fun a => residue (2^(v+t+1)) a/2^v), a ≤ 2^(t+1) := by
    intro a ha
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    apply Nat.le_of_lt
    apply Nat.div_lt_of_lt_mul
    rw [← Nat.pow_add, show v+(t+1) = v+t+1 by omega]
    have pos : 0 < 2^(v+t+1) := Nat.pow_pos (by decide)
    have := residue_cast pos c
    have := Int.emod_lt_of_pos c (show (0:Int) < (2^(v+t+1) : Nat) by exact_mod_cast pos)
    omega
  have fit : ∀ j < m, 2^t + G + j^0 * valueN (p.map fun a => residue (2^(v+t+1)) a/2^v) j +
      2^t * List.count j l < 2^w := fun j hj => by
    have := value_le (Nat.le_of_lt (Nat.lt_of_lt_of_le hj real)) _ res
    rw [List.length_map] at this
    have := Nat.mul_le_mul_left (2^t) (Nat.le_trans (List.count_le_length (a := j) (l := l)) few)
    simp only [Nat.pow_zero, Nat.one_mul]
    omega
  rw [head, dot_spec _ _ (by simpa using hd), marks_eq _ inside, ← pack_const, ← pack_add,
    ← pack_add, pack_mod real fit,
    pack_mod real fun _ _ => Nat.one_lt_two_pow (by omega)] at h
  have h := clear_sound wide small fit h hi
  simp only [Nat.pow_zero, Nat.one_mul, List.count_eq_zero.mpr hl, Nat.mul_zero, Nat.add_zero] at h
  generalize valueN (p.map fun a => residue (2^(v+t+1)) a/2^v) i = L at *
  generalize ones (2^k) p.length = O at *
  have V0 : 0 < 2^v := Nat.pow_pos (by decide)
  have cut := Nat.lt_mul_div_succ D V0
  apply Nat.le_of_not_lt
  intro close
  obtain ⟨z', rfl⟩ : ∃ z', z = 2*z'+1 := ⟨z/2, by omega⟩
  -- The distance from the midpoint, in units of the lanes.
  generalize hY : 2^(t+1)*(U - z') + L - 2^t = Y
  have two : (2:Int)^(t+1) = 2*2^t := by rw [Int.pow_succ]; omega
  have key : (2:Int)^v*Y = (eval p i - (2*z'+1)*2^(v+t)) - F := by
    rw [shape, ← hY, two, Int.pow_add]; grind
  have bound : (F:Int) ≤ 2^v*O := by exact_mod_cast low
  have cut : (D:Int) < 2^v*((D/2^v : Nat) + 1) := by exact_mod_cast cut
  have room : (((D/2^v : Nat) : Int) + 1 + O) = G := by exact_mod_cast hG
  have Vpos : (0:Int) < 2^v := by exact_mod_cast V0
  have mul : (2:Int)^v*G = 2^v*((D/2^v : Nat) + 1) + 2^v*O := by rw [← room]; grind
  have O0 : (0:Int) ≤ 2^v*O := by omega
  have hiY : Y < G := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    omega
  have loY : -(G:Int) < Y := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    rw [Int.mul_neg]
    omega
  have cast : ((2^t + G + L : Nat) : Int) = (Y + G) + 2^(t+1)*(1 - (U - z')) := by
    push_cast; rw [← hY, two]; grind
  have res : (((2^t + G + L) % 2^(t+1) : Nat) : Int) = Y + G := by
    push_cast at cast ⊢
    rw [cast, Int.add_mul_emod_self_left]
    have small : (2*G : Int) ≤ 2^(t+1) := by exact_mod_cast small
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-! Families of cells. -/

/-- The inputs `start + n` for `n < size`. The value of input `start + n` is
`a * p(c*n + s)`, and it must be at least `D` from every odd multiple of `2^(v+t)`. -/
structure Cell where
  start : Nat
  size : Nat
  a : Int
  c : Int
  s : Int
  p : List Int
  v : Nat
  D : Nat

/-- The skipped inputs from `a` to `b`, counted from `a`. -/
noncomputable def ownN {α : Type} (a b : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | x::l, f => cond (Nat.ble a x)
    (cond (Nat.blt x b) (ownN a b l fun l => f (Nat.sub x a :: l)) (f [])) (ownN a b l f)

/-- The shape of the lanes: `2^k` lanes of `t + 3*k + 2` bits. -/
abbrev width (k t : Nat) : Nat := t + 3*k + 2

noncomputable def Cell.clear (m : Moments) (k t : Nat) (skip : List Nat) (x : Cell) : Bool :=
  forceNat x.start fun start => forceNat ((x.size + 2^k - 1)/2^k) fun blocks => forceInt x.a fun a =>
  forceInt x.c fun c => forceInt x.s fun s => forceNat x.v fun v => forceNat x.D fun D =>
  ownN start (start + blocks*2^k) skip fun l =>
  moveI s x.p fun p => stretchI c a p fun p => sweep m (width k t) k v t D blocks p l

theorem ownN_eq {α : Type} (a b : Nat) (l : List Nat) (f : List Nat → α) : ∃ r : List Nat,
    ownN a b l f = f r ∧ ∀ x ∈ r, a + x ∈ l := by
  induction l generalizing f with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x l ih =>
    simp only [ownN]
    cases h : Nat.ble a x with
    | false =>
      obtain ⟨r, e, m⟩ := ih f
      exact ⟨r, e, fun y hy => List.mem_cons_of_mem _ (m y hy)⟩
    | true =>
      have le := Nat.ble_eq.mp h
      cases Nat.blt x b with
      | false => exact ⟨[], rfl, by simp⟩
      | true =>
        obtain ⟨r, e, m⟩ := ih fun l => f (Nat.sub x a :: l)
        refine ⟨Nat.sub x a :: r, e, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · rw [show a + Nat.sub x a = x from Nat.add_sub_cancel' le]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (m y hy)

theorem Cell.clear_sound {m : Moments} {k t : Nat} (hm : m.Of (width k t) (2^k)) {skip : List Nat}
    {x : Cell} (h : x.clear m k t skip = true) {n : Nat} (hn : n < x.size)
    (hs : x.start + n ∉ skip) {z : Int} (hz : z % 2 = 1) :
    x.D ≤ (x.a * eval x.p (x.c*n + x.s) - z*2^(x.v+t)).natAbs := by
  simp only [Cell.clear, forceNat_eq, forceInt_eq, moveI_eq, stretchI_eq] at h
  obtain ⟨r, e, mem⟩ := ownN_eq x.start (x.start + (x.size + 2^k - 1)/2^k*2^k) skip fun l =>
    sweep m (width k t) k x.v t x.D ((x.size + 2^k - 1)/2^k) (stretch x.c x.a (move x.s x.p)) l
  rw [e] at h
  have hn : n < (x.size + 2^k - 1)/2^k*2^k := by
    have := Nat.lt_div_mul_add (a := x.size + 2^k - 1) (Nat.pow_pos (n := k) (show 0 < 2 by decide))
    omega
  have := sweep_sound hm h hn (fun c => hs (mem n c)) hz
  rwa [show stretch x.c x.a (move x.s x.p) = affine x.a x.c x.s x.p from rfl, eval_affine] at this

/-- The shape of the wide lanes for `d` coefficients. -/
abbrev wide (k t d : Nat) : Nat := t + (d-1)*k + 2

/-- The same statement for a cell of at most `2^k` inputs, in one step. -/
noncomputable def Cell.clearOnce (S : List Nat) (k t d : Nat) (skip : List Nat) (x : Cell) : Bool :=
  forceNat x.start fun start => forceInt x.a fun a => forceInt x.c fun c => forceInt x.s fun s =>
  forceNat x.v fun v => forceNat x.D fun D =>
  forceNat x.size fun size => Nat.ble x.p.length d && Nat.blt 0 d &&
  ownN start (start + size) skip fun l =>
  moveI s x.p fun p => stretchI c a p fun p => once S (wide k t d) k v t D size p l

theorem stretch_length (c a : Int) (l : List Int) : (stretch c a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp [stretch, ih]

theorem Cell.clearOnce_sound {k t d : Nat} {skip : List Nat} {x : Cell}
    (h : x.clearOnce (spec (wide k t d) (2^k) 0 d) k t d skip = true) {n : Nat}
    (hn : n < x.size) (hs : x.start + n ∉ skip) {z : Int} (hz : z % 2 = 1) :
    x.D ≤ (x.a * eval x.p (x.c*n + x.s) - z*2^(x.v+t)).natAbs := by
  simp only [Cell.clearOnce, forceNat_eq, forceInt_eq, moveI_eq, stretchI_eq, Bool.and_eq_true,
    Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨len, pos⟩, h⟩ := h
  obtain ⟨r, e, mem⟩ := ownN_eq x.start (x.start + x.size) skip fun l =>
    once (spec (wide k t d) (2^k) 0 d) (wide k t d) k x.v t x.D x.size (stretch x.c x.a (move x.s x.p)) l
  rw [e] at h
  have := once_sound (by rwa [stretch_length, move_length]) pos h hn (fun c => hs (mem n c)) hz
  rwa [show stretch x.c x.a (move x.s x.p) = affine x.a x.c x.s x.p from rfl, eval_affine] at this

/-- A test for the cells `i, ..., i+n-1` of a family. -/
noncomputable def every (test : Cell → Bool) (f : Nat → Cell) : Nat → Nat → Bool
  | _, 0 => true
  | i, n+1 => test (f i) && forceNat (Nat.succ i) fun i => every test f i n

theorem every_sound {test : Cell → Bool} {f : Nat → Cell} {i n : Nat}
    (h : every test f i n = true) {j : Nat} (lo : i ≤ j) (hi : j < i+n) : test (f j) = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [every, forceNat_eq, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le lo with lt | rfl
    · exact ih h.2 lt (by omega)
    · exact h.1

/-- Joins two parts. The kernel keeps every number of a theorem until it is checked, so a long
family is proved in parts of a few hundred cells, one theorem each. -/
theorem every_append {test : Cell → Bool} {f : Nat → Cell} {i n m : Nat}
    (h : every test f i n = true) (g : every test f (i+n) m = true) :
    every test f i (n+m) = true := by
  induction n generalizing i with
  | zero => simpa using g
  | succ n ih =>
    simp only [every, forceNat_eq, Bool.and_eq_true] at h
    rw [Nat.succ_add]
    simp only [every, forceNat_eq, Bool.and_eq_true]
    exact ⟨h.1, ih h.2 (by rwa [show i + (n+1) = i.succ + n by omega] at g)⟩

end AsIf.Cell
