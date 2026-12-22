import AsIf.Float.Packed
import AsIf.Float.Poly

/-!
A polynomial stays away from rounding midpoints. The inputs are consecutive integers.
Values are in units that make the midpoints the odd multiples of `2^W`. The checker
moves the polynomial from block to block, cuts it to a cubic and tests all inputs of
a block at once in packed lanes. Coefficients may have any sign, because only their
residues modulo `2^(W+1)` matter. Nothing is claimed about the listed inputs.
-/

namespace AsIf.Sweep
open Packed Poly

/-! Coefficients of `p(x + s)`. -/

/-- `x + s*y`, where `y` is not longer than `x`. -/
def blend (s : Int) : List Int → List Int → List Int
  | a::x, b::y => (a + s*b) :: blend s x y
  | x, _ => x

def move (s : Int) : List Int → List Int
  | [] => []
  | a::l => blend s (a :: move s l) (move s l)

theorem blend_length (s : Int) (x y : List Int) : (blend s x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y <;> simp [blend, ih]

theorem move_length (s : Int) (l : List Int) : (move s l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [move, blend_length, ih]

theorem eval_blend (s : Int) {x y : List Int} (h : y.length ≤ x.length) (t : Int) :
    eval (blend s x y) t = eval x t + s * eval y t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [blend, eval]
  | cons a x ih =>
    cases y with
    | nil => simp [blend, eval]
    | cons b y => simp only [blend, eval, ih (by simpa using h)]; grind

theorem eval_move (s : Int) (l : List Int) (t : Int) : eval (move s l) t = eval l (t+s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [move, eval_blend s (by simp), eval, eval, ih]; grind

/-- The coefficients of `p(x + n*s)`. -/
def moves (s : Int) (l : List Int) : Nat → List Int
  | 0 => l
  | n+1 => move s (moves s l n)

theorem eval_moves (s : Int) (l : List Int) (n : Nat) (t : Int) :
    eval (moves s l n) t = eval l (t + n*s) := by
  induction n generalizing t with
  | zero => simp [moves]
  | succ n ih => rw [moves, eval_move, ih]; congr 1; push_cast; grind

/-! The same steps on residues. -/

def residue (M : Nat) (a : Int) : Nat := (a % M).toNat

theorem residue_cast {M : Nat} (h : 0 < M) (a : Int) : (residue M a : Int) = a % M := by
  unfold residue
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem residue_add {M : Nat} (h : 0 < M) (a b s : Int) (n : Nat) (e : s = n) :
    residue M (a + s*b) = (residue M a + n * residue M b) % M := by
  apply Int.ofNat.inj
  change ((residue M (a + s*b) : Nat) : Int) = (((residue M a + n * residue M b) % M : Nat) : Int)
  push_cast
  rw [residue_cast h, residue_cast h, residue_cast h, e]
  simp [Int.add_emod, Int.mul_emod]

noncomputable def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f (Nat.succ n)) n

theorem forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

/-- `blend` on residues. The result is a list of literals. -/
noncomputable def blendN {α : Type} (M s : Nat) : List Nat → List Nat → (List Nat → α) → α
  | a::x, b::y, f => forceNat (Nat.mod (Nat.add a (Nat.mul s b)) M) fun c =>
      blendN M s x y fun l => f (c::l)
  | x, _, f => f x

noncomputable def moveN {α : Type} (M s : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | a::l, f => moveN M s l fun q => blendN M s (a::q) q f

theorem blendN_eq {α : Type} {M s : Nat} (h : 0 < M) (x y : List Int) (f : List Nat → α) :
    blendN M s (x.map (residue M)) (y.map (residue M)) f = f ((blend s x y).map (residue M)) := by
  induction x generalizing y f with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [List.map_cons, blendN, forceNat_eq, blend, ih, residue_add h a b s s rfl]
      rfl

theorem moveN_eq {α : Type} {M s : Nat} (h : 0 < M) (l : List Int) (f : List Nat → α) :
    moveN M s (l.map (residue M)) f = f ((move s l).map (residue M)) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, moveN, ih, move]
    exact blendN_eq h (a :: move s l) (move s l) f

/-! A bound for the terms that the cubic drops. -/

/-- Entry by entry, `x` is at most `y` in size. -/
def Below : List Int → List Int → Prop
  | [], [] => True
  | a::x, b::y => (-b ≤ a ∧ a ≤ b) ∧ Below x y
  | _, _ => False

theorem Below.refl_abs : (l : List Int) → Below l (l.map fun a => (a.natAbs : Int))
  | [] => trivial
  | a::l => ⟨by dsimp only; omega, refl_abs l⟩

theorem Below.blend {s : Int} (hs : 0 ≤ s) {x y a b : List Int} (h : Below x a) (g : Below y b) :
    Below (blend s x y) (blend s a b) := by
  induction x generalizing y a b with
  | nil => cases a <;> cases y <;> cases b <;> simp_all [Below, Sweep.blend]
  | cons c x ih =>
    cases a with
    | nil => exact h.elim
    | cons d a =>
      cases y <;> cases b
      · exact h
      · exact g.elim
      · exact g.elim
      · rename_i e y k b
        refine ⟨?_, ih h.2 g.2⟩
        have := Int.mul_le_mul_of_nonneg_left g.1.1 hs
        have := Int.mul_le_mul_of_nonneg_left g.1.2 hs
        have := h.1
        grind

theorem Below.move {s : Int} (hs : 0 ≤ s) {x a : List Int} (h : Below x a) :
    Below (move s x) (move s a) := by
  induction x generalizing a with
  | nil => cases a <;> simp_all [Below, Sweep.move]
  | cons c x ih =>
    cases a with
    | nil => exact h.elim
    | cons d a => exact Below.blend hs ⟨h.1, ih h.2⟩ (ih h.2)

theorem Below.moves {s : Int} (hs : 0 ≤ s) {x a : List Int} (h : Below x a) (n : Nat) :
    Below (moves s x n) (moves s a n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.move hs

def Nonneg (l : List Int) : Prop := ∀ a ∈ l, 0 ≤ a

theorem Below.trans {x y z : List Int} (h : Below x y) (g : Below y z) : Below x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [Below]
  | cons a x ih =>
    cases y with
    | nil => exact h.elim
    | cons b y =>
      cases z with
      | nil => exact g.elim
      | cons c z =>
        have := h.1
        have := g.1
        exact ⟨by omega, ih h.2 g.2⟩

theorem Nonneg.blend {s : Int} (hs : 0 ≤ s) {x y : List Int} (h : Nonneg x) (g : Nonneg y) :
    Nonneg (blend s x y) ∧ Below x (blend s x y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [Sweep.blend, Nonneg, Below]
  | cons a x ih =>
    have ha := h a (by simp)
    have hx : Nonneg x := fun c hc => h c (by simp [hc])
    cases y with
    | nil =>
      have : Below (a::x) (a::x) := by
        have r := Below.refl_abs (a::x)
        rwa [show (a::x).map (fun a => (a.natAbs : Int)) = a::x from by
          conv => rhs; rw [← List.map_id (a::x)]
          exact List.map_congr_left fun c hc => Int.natAbs_of_nonneg (h c hc)] at r
      exact ⟨h, this⟩
    | cons b y =>
      have hb := Int.mul_nonneg hs (g b (by simp))
      obtain ⟨i, j⟩ := ih hx (y := y) fun c hc => g c (by simp [hc])
      refine ⟨fun c hc => ?_, ⟨by omega, by omega⟩, j⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · exact i c hc

theorem Nonneg.move {s : Int} (hs : 0 ≤ s) {l : List Int} (h : Nonneg l) :
    Nonneg (move s l) ∧ Below l (move s l) := by
  induction l with
  | nil => exact ⟨h, trivial⟩
  | cons a l ih =>
    have ha := h a (by simp)
    obtain ⟨i, j⟩ := ih fun c hc => h c (by simp [hc])
    have all : Nonneg (a :: Sweep.move s l) := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ha
      · exact i c hc
    have b := all.blend hs i
    exact ⟨b.1, Below.trans (y := a :: Sweep.move s l) ⟨by omega, j⟩ b.2⟩

theorem Nonneg.moves {s : Int} (hs : 0 ≤ s) {l : List Int} (h : Nonneg l) (n : Nat) :
    Nonneg (moves s l n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.move hs).1

theorem below_moves {s : Int} (hs : 0 ≤ s) {l : List Int} (h : Nonneg l) {b n : Nat} (le : b ≤ n) :
    Below (moves s l b) (moves s l n) := by
  induction n with
  | zero =>
    obtain rfl : b = 0 := by omega
    simpa [moves] using (Nonneg.blend hs h (y := []) (by simp [Nonneg])).2.trans
      (by cases l <;> exact (Nonneg.blend hs h (y := []) (by simp [Nonneg])).2)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (ih (by omega)).trans ((h.moves hs n).move hs).2
    · have := (Nonneg.blend hs (h.moves hs (n+1)) (y := []) (by simp [Nonneg])).2
      cases e : moves s l (n+1) <;> simpa [Sweep.blend, e] using this

theorem eval_below {x y : List Int} (h : Below x y) {i B : Int} (lo : 0 ≤ i) (hi : i ≤ B) :
    -eval y B ≤ eval x i ∧ eval x i ≤ eval y B := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Below, eval]
  | cons a x ih =>
    cases y with
    | nil => exact h.elim
    | cons b y =>
      obtain ⟨l1, l2⟩ := ih h.2
      have := h.1
      have p1 := Int.mul_le_mul_of_nonneg_left l1 lo
      have p2 := Int.mul_le_mul_of_nonneg_left l2 lo
      have p3 := Int.mul_le_mul_of_nonneg_right hi (show 0 ≤ eval y B by omega)
      simp only [eval]
      constructor <;> grind

/-- Exact steps for natural coefficients. -/
noncomputable def growN {α : Type} (s : Nat) : Nat → List Nat → (List Nat → α) → α
  | 0, l, f => f l
  | n+1, l, f => growN s n l fun l => moveN 0 s l f

def castAll (l : List Nat) : List Int := l.map fun n : Nat => (n : Int)

theorem blendN_zero (s : Nat) (x y : List Nat) : ∃ z : List Nat,
    castAll z = blend s (castAll x) (castAll y) ∧
    ∀ {α : Type} (f : List Nat → α), blendN 0 s x y f = f z := by
  induction x generalizing y with
  | nil => exact ⟨[], by cases y <;> rfl, fun f => by cases y <;> rfl⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨a::x, rfl, fun _ => rfl⟩
    | cons b y =>
      obtain ⟨z, e, h⟩ := ih y
      refine ⟨(a+s*b)::z, ?_, fun f => ?_⟩
      · simp only [castAll, List.map_cons, blend] at e ⊢
        rw [e]; push_cast; rfl
      · simp only [blendN, forceNat_eq, h]
        exact congrArg (fun c => f (c::z)) (Nat.mod_zero _)

theorem moveN_zero (s : Nat) (l : List Nat) : ∃ z : List Nat, castAll z = move s (castAll l) ∧
    ∀ {α : Type} (f : List Nat → α), moveN 0 s l f = f z := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨q, e, h⟩ := ih
    obtain ⟨z, e2, h2⟩ := blendN_zero s (a::q) q
    refine ⟨z, ?_, fun f => by simp only [moveN, h, h2]⟩
    rw [e2, e]
    simp only [castAll, List.map_cons, move] at e ⊢
    rw [e]

theorem growN_eq (s n : Nat) (l : List Nat) : ∃ z : List Nat,
    castAll z = moves s (castAll l) n ∧
    ∀ {α : Type} (f : List Nat → α), growN s n l f = f z := by
  induction n with
  | zero => exact ⟨l, rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨q, e, h⟩ := ih
    obtain ⟨z, e2, h2⟩ := moveN_zero s q
    exact ⟨z, by rw [e2, e, moves], fun f => by simp only [growN, h, h2]⟩

def valueN : List Nat → Nat → Nat
  | [], _ => 0
  | a::l, x => a + x * valueN l x

theorem valueN_cast (l : List Nat) (x : Nat) : (valueN l x : Int) = eval (castAll l) x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [valueN, castAll, List.map_cons, eval] at ih ⊢; push_cast; rw [ih]

/-- The terms from the fourth power on, at the end of a block. -/
def rest (B : Nat) (l : List Nat) : Nat := B*B*B*B * valueN (l.drop 4) B

theorem cut {c : List Int} {u : List Nat} (h : Below c (castAll u)) {a0 a1 a2 a3 : Int}
    {r : List Int} (e : c = a0::a1::a2::a3::r) {i B : Nat} (hi : i ≤ B) :
    (-(rest B u : Int) ≤ eval c i - (a0 + a1*i + a2*(i*i) + a3*(i*i*i))) ∧
      eval c i - (a0 + a1*i + a2*(i*i) + a3*(i*i*i)) ≤ rest B u := by
  subst e
  match u, h with
  | u0::u1::u2::u3::v, h =>
    have t := eval_below (x := r) (y := castAll v) h.2.2.2.2 (i := i) (B := B) (by omega) (by omega)
    have low : (0:Int) ≤ i*i*i*i := by exact_mod_cast Nat.zero_le _
    have up : ((i*i*i*i : Nat) : Int) ≤ (B*B*B*B : Nat) := by
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hi hi) hi) hi
    push_cast at up
    have y0 : 0 ≤ eval (castAll v) B := by rw [← valueN_cast]; omega
    have p1 := Int.mul_le_mul_of_nonneg_left t.1 low
    have p2 := Int.mul_le_mul_of_nonneg_left t.2 low
    have p3 := Int.mul_le_mul_of_nonneg_right up y0
    have eq : ((rest B (u0::u1::u2::u3::v) : Nat) : Int) = B*B*B*B * eval (castAll v) B := by
      simp only [rest, List.drop_succ_cons, List.drop_zero]
      push_cast
      rw [valueN_cast]
    rw [eq]
    simp only [eval]
    constructor <;> grind

/-! One block. -/

/-- The packed powers of the lane number and three masks, as literals. -/
structure Table where
  s0 : Nat
  s1 : Nat
  s2 : Nat
  s3 : Nat
  lo : Nat
  hi : Nat
  top : Nat

/-- `s` holds the powers for `B` lanes. Distances below `G` are refused modulo `2^(t+1)`. -/
def Table.Of (w B t G : Nat) (s : Table) : Prop :=
  Moments.Of w B ⟨s.s0, s.s1, s.s2, s.s3⟩ ∧ s.lo = (2^(t+1)-1)*s.s0 ∧
    s.hi = (2^(t+1)-2*G)*s.s0 ∧ s.top = 2^(t+1)*s.s0

/-- `1 + B + B^2 + B^3`. -/
def powers (B : Nat) : Nat := 1 + B + B*B + B*B*B

/-- At most this many inputs of a block may be skipped. -/
def cap : Nat := 64

/-- The conditions on the sizes, which do not depend on the block. -/
def fits (w B t G : Nat) : Bool :=
  Nat.blt (2^t + G + 2^(t+1)*powers B + 2^t*cap) (2^w) && Nat.ble (t+2) w &&
    Nat.ble (2*G) (2^(t+1))

noncomputable def lanes (s : Table) (w B V H P : Nat) (q l : List Nat) : Bool :=
  match q with
  | a::b::c::d::_ => l.all (Nat.blt · B) && Nat.ble l.length cap &&
    Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.add (Nat.div a V) P) s.s0) (Nat.mul (Nat.div b V) s.s1))
      (Nat.mul (Nat.div c V) s.s2)) (Nat.mul (Nat.div d V) s.s3)) (marks w H l)) s.lo) s.hi)
      s.top) s.top
  | _ => false

def cube (a0 a1 a2 a3 i : Nat) : Nat := a0 + a1*i + a2*(i*i) + a3*(i*i*i)

theorem cube_le {a0 a1 a2 a3 b c B i : Nat} (h0 : a0 ≤ c + b) (h1 : a1 ≤ b) (h2 : a2 ≤ b)
    (h3 : a3 ≤ b) (hi : i ≤ B) : cube a0 a1 a2 a3 i ≤ c + b*powers B := by
  have s := Nat.mul_le_mul hi hi
  have p1 := Nat.mul_le_mul h1 hi
  have p2 := Nat.mul_le_mul h2 s
  have p3 := Nat.mul_le_mul h3 (Nat.mul_le_mul s hi)
  unfold cube powers
  grind

theorem lanes_sound {s : Table} {w B t G : Nat} (hs : s.Of w B t G) (ok : fits w B t G = true)
    {V a b c d : Nat} {q l : List Nat} (ha : a/V < 2^(t+1)) (hb : b/V < 2^(t+1))
    (hc : c/V < 2^(t+1)) (hd : d/V < 2^(t+1))
    (h : lanes s w B V (2^t) (2^t+G) (a::b::c::d::q) l = true) {i : Nat} (hi : i < B)
    (hl : i ∉ l) :
    2*G ≤ cube (a/V + (2^t+G)) (b/V) (c/V) (d/V) i % 2^(t+1) := by
  simp only [fits, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at ok
  obtain ⟨⟨size, wide⟩, small⟩ := ok
  simp only [lanes, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨inside, few⟩, h⟩ := h
  obtain ⟨⟨h0, h1, h2, h3⟩, hlo, hhi, htop⟩ := hs
  dsimp only at h0 h1 h2 h3
  change Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add (Nat.add
      (Nat.mul (Nat.add (a/V) (2^t+G)) s.s0) (Nat.mul (b/V) s.s1))
      (Nat.mul (c/V) s.s2)) (Nat.mul (d/V) s.s3)) (marks w (2^t) l)) s.lo) s.hi)
      s.top) s.top = true at h
  generalize a/V = a0 at *
  generalize b/V = b0 at *
  generalize c/V = c0 at *
  generalize d/V = d0 at *
  have all : Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul (Nat.add a0 (2^t+G)) s.s0)
      (Nat.mul b0 s.s1)) (Nat.mul c0 s.s2)) (Nat.mul d0 s.s3)) (marks w (2^t) l) =
      pack w (fun i => cube (a0+(2^t+G)) b0 c0 d0 i + 2^t*l.count i) B := by
    change (a0+(2^t+G))*s.s0 + b0*s.s1 + c0*s.s2 + d0*s.s3 + marks w (2^t) l = _
    rw [h0, h1, h2, h3, marks_eq _ inside, ← pack_mul, ← pack_mul, ← pack_mul, ← pack_mul,
      ← pack_add, ← pack_add, ← pack_add, ← pack_add]
    apply pack_congr
    intro i _
    rw [cube, Nat.mul_one]
  rw [all, hlo, hhi, htop, h0] at h
  have := clear_sound (w := w) (t := t+1) (m := 2*G) (n := B)
    (f := fun i => cube (a0+(2^t+G)) b0 c0 d0 i + 2^t*l.count i) (by omega) small
    (fun j hj => by
      have := cube_le (b := 2^(t+1)) (c := 2^t+G) (a0 := a0+(2^t+G)) (by omega)
        (Nat.le_of_lt hb) (Nat.le_of_lt hc) (Nat.le_of_lt hd) (Nat.le_of_lt hj)
      have := Nat.mul_le_mul_left (2^t) (Nat.le_trans (List.count_le_length (a := j) (l := l)) few)
      omega) h hi
  simpa [List.count_eq_zero.mpr hl] using this

/-- From lanes to the polynomial. `v` low bits of each coefficient were dropped. -/
theorem apart {t v G D R k0 k1 k2 k3 : Nat} {c0 c1 c2 c3 y : Int} {i B : Nat} (hi : i < B)
    (room : (D+R)/2^v + 1 + powers B ≤ G) (small : 2*G ≤ 2^(t+1))
    (near : -(R:Int) ≤ y - (c0 + c1*i + c2*(i*i) + c3*(i*i*i)) ∧
      y - (c0 + c1*i + c2*(i*i) + c3*(i*i*i)) ≤ R)
    (h0 : residue (2^(v+t+1)) c0 = k0) (h1 : residue (2^(v+t+1)) c1 = k1)
    (h2 : residue (2^(v+t+1)) c2 = k2) (h3 : residue (2^(v+t+1)) c3 = k3)
    (h : 2*G ≤ cube (k0/2^v + (2^t+G)) (k1/2^v) (k2/2^v) (k3/2^v) i % 2^(t+1))
    {z : Int} (hz : z % 2 = 1) : D ≤ (y - z*2^(v+t)).natAbs := by
  apply Nat.le_of_not_lt
  intro close
  have pos : 0 < 2^(v+t+1) := Nat.pow_pos (by decide)
  have V0 : 0 < 2^v := Nat.pow_pos (by decide)
  have split {c : Int} {k : Nat} (e : residue (2^(v+t+1)) c = k) :
      ∃ (m : Int) (f : Nat), c = 2^v*(2^(t+1)*m + (k/2^v : Nat)) + f ∧ f < 2^v := by
    refine ⟨c / (2^(v+t+1) : Nat), k % 2^v, ?_, Nat.mod_lt _ V0⟩
    have a := Int.mul_ediv_add_emod c (2^(v+t+1) : Nat)
    rw [← residue_cast pos, e] at a
    have b : ((2^v * (k/2^v) + k%2^v : Nat) : Int) = k := by rw [Nat.div_add_mod]
    push_cast at a b ⊢
    rw [show v+t+1 = v+(t+1) by omega, Int.pow_add] at a ⊢
    grind
  obtain ⟨m0, f0, e0, l0⟩ := split h0
  obtain ⟨m1, f1, e1, l1⟩ := split h1
  obtain ⟨m2, f2, e2, l2⟩ := split h2
  obtain ⟨m3, f3, e3, l3⟩ := split h3
  generalize k0/2^v = g0 at *
  generalize k1/2^v = g1 at *
  generalize k2/2^v = g2 at *
  generalize k3/2^v = g3 at *
  -- What the dropped bits contribute.
  have low : f0 + f1*i + f2*(i*i) + f3*(i*i*i) ≤ 2^v*powers B := by
    have s := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hi)
    have p1 := Nat.mul_le_mul (Nat.le_of_lt l1) (Nat.le_of_lt hi)
    have p2 := Nat.mul_le_mul (Nat.le_of_lt l2) s
    have p3 := Nat.mul_le_mul (Nat.le_of_lt l3) (Nat.mul_le_mul s (Nat.le_of_lt hi))
    unfold powers
    grind
  have cut := Nat.lt_mul_div_succ (D+R) V0
  generalize hF : f0 + f1*i + f2*(i*i) + f3*(i*i*i) = F at low
  generalize hU : (m0 + m1*i + m2*(i*i) + m3*(i*i*i) : Int) = U
  generalize hL : cube g0 g1 g2 g3 i = L
  have shape : c0 + c1*i + c2*(i*i) + c3*(i*i*i) = 2^v*(2^(t+1)*U + L) + F := by
    rw [e0, e1, e2, e3, ← hU, ← hL, ← hF]
    unfold cube
    push_cast
    grind
  have shifted : cube (g0+(2^t+G)) g1 g2 g3 i = L + 2^t + G := by
    rw [← hL]; unfold cube; omega
  rw [shifted] at h
  obtain ⟨z', rfl⟩ : ∃ z', z = 2*z'+1 := ⟨z/2, by omega⟩
  -- The distance from the midpoint, in units of the lanes.
  generalize hY : 2^(t+1)*(U - z') + L - 2^t = Y
  have two : (2:Int)^(t+1) = 2*2^t := by rw [Int.pow_succ]; omega
  have key : (2:Int)^v*Y = (y - (2*z'+1)*2^(v+t)) - (y - (c0 + c1*i + c2*(i*i) + c3*(i*i*i))) - F := by
    rw [shape, ← hY, two, Int.pow_add]; grind
  have bound : (F:Int) ≤ 2^v*powers B := by exact_mod_cast low
  have cut : ((D:Int)+R) < 2^v*(((D+R)/2^v : Nat) + 1) := by exact_mod_cast cut
  have room : ((((D+R)/2^v : Nat) : Int) + 1 + powers B) ≤ G := by exact_mod_cast room
  have Vpos : (0:Int) < 2^v := by exact_mod_cast V0
  have mul := Int.mul_le_mul_of_nonneg_left room (Int.le_of_lt Vpos)
  have F0 : (0:Int) ≤ F := by omega
  generalize (((D+R)/2^v : Nat) : Int) = N at *
  have hiY : Y < G := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    have : (0:Int) ≤ 2^v*powers B := by omega
    grind
  have loY : -(G:Int) < Y := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt Vpos)
    grind
  have cast : ((L + 2^t + G : Nat) : Int) = (Y + G) + 2^(t+1)*(1 - (U - z')) := by
    push_cast; rw [← hY, two]; grind
  have res : (((L + 2^t + G) % 2^(t+1) : Nat) : Int) = Y + G := by
    push_cast at cast ⊢
    rw [cast, Int.add_mul_emod_self_left]
    have small : (2*G : Int) ≤ 2^(t+1) := by exact_mod_cast small
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-! All blocks. -/

noncomputable def forceList {α : Type} : List Nat → (List Nat → α) → α
  | [], f => f []
  | a::l, f => forceNat a fun a => forceList l fun l => f (a::l)

theorem forceList_eq {α : Type} (l : List Nat) (f : List Nat → α) : forceList l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [forceList, forceNat_eq, ih]

/-- Evaluate a list up to its first element. -/
noncomputable def forceHead {α : Type} (l : List Nat) (f : List Nat → α) : α :=
  match l with
  | [] => f []
  | a::l => f (a::l)

theorem forceHead_eq {α : Type} (l : List Nat) (f : List Nat → α) : forceHead l f = f l := by
  cases l <;> rfl

noncomputable def loop (s : Table) (w B V H P M : Nat) : Nat → List Nat → Nat → List Nat → Bool
  | 0, _, _, _ => true
  | n+1, q, p, l => forceNat (p+B) fun next =>
    lanes s w B V H P q ((l.takeWhile (Nat.blt · next)).map (· - p)) &&
      (l.takeWhile (Nat.blt · next)).all (Nat.ble p) &&
      moveN M B q fun q => forceHead (l.dropWhile (Nat.blt · next)) fun l =>
        loop s w B V H P M n q next l

/-- `p(m)` is at least `D` from every odd multiple of `2^(v+t)` for `m < n*2^k`, unless
`m` is in `l`. The powers of the lane number are supplied, because they serve many calls. -/
noncomputable def sweep (s : Moments) (w k v t D n : Nat) (p : List Int) (l : List Nat) : Bool :=
  forceNat (2^k) fun B => forceNat (2^v) fun V => forceNat (2^t) fun H =>
  forceNat (2^(v+t+1)) fun M => forceNat (2^(t+1)) fun N =>
  forceList (p.map Int.natAbs) fun a => growN B n a fun u =>
  forceNat ((D + rest B u)/V + 1 + powers B) fun G =>
  forceNat ((N-1)*s.s0) fun lo => forceNat ((N-2*G)*s.s0) fun hi => forceNat (N*s.s0) fun top =>
  forceNat (H+G) fun P =>
  forceList (p.map (residue M)) fun q =>
  fits w B t G && loop ⟨s.s0, s.s1, s.s2, s.s3, lo, hi, top⟩ w B V H P M n q 0 l

/-- Evaluate the packed powers once, for many sweeps. -/
noncomputable def forceMoments {α : Type} (s : Moments) (f : Moments → α) : α :=
  forceNat s.s0 fun a => forceNat s.s1 fun b => forceNat s.s2 fun c => forceNat s.s3 fun d =>
  f ⟨a, b, c, d⟩

theorem forceMoments_eq {α : Type} (s : Moments) (f : Moments → α) : forceMoments s f = f s := by
  simp only [forceMoments, forceNat_eq]

theorem loop_sound {s : Table} {w B t v D G R : Nat} (hs : s.Of w B t G)
    (ok : fits w B t G = true) (room : (D+R)/2^v + 1 + powers B ≤ G) {p : List Int} {n b : Nat}
    {l : List Nat} (tail : ∀ j < b+n, ∃ u : List Nat, rest B u ≤ R ∧
      Below (moves B p j) (castAll u))
    (h : loop s w B (2^v) (2^t) (2^t+G) (2^(v+t+1)) n ((moves B p b).map (residue (2^(v+t+1))))
      (b*B) l = true) {m : Nat} (lo : b*B ≤ m) (hi : m < (b+n)*B) (hl : m ∉ l) {z : Int}
    (hz : z % 2 = 1) : D ≤ (eval p m - z*2^(v+t)).natAbs := by
  have pos : 0 < 2^(v+t+1) := Nat.pow_pos (by decide)
  induction n generalizing b l with
  | zero => simp at hi; omega
  | succ n ih =>
    simp only [loop, forceNat_eq, forceHead_eq, Bool.and_eq_true, moveN_eq pos, List.all_eq_true,
      Nat.ble_eq] at h
    obtain ⟨⟨h, above⟩, more⟩ := h
    by_cases here : m < b*B + B
    · match e : moves B p b with
      | c0::c1::c2::c3::r =>
        rw [e] at h
        simp only [List.map_cons] at h
        have small (c : Int) : residue (2^(v+t+1)) c/2^v < 2^(t+1) := by
          apply Nat.div_lt_of_lt_mul
          rw [← Nat.pow_add, show v+(t+1) = v+t+1 by omega]
          have := residue_cast pos c
          have := Int.emod_lt_of_pos c (show (0:Int) < (2^(v+t+1) : Nat) by exact_mod_cast pos)
          omega
        have g := lanes_sound hs ok (small c0) (small c1) (small c2) (small c3) h
          (i := m - b*B) (by omega) (by
            intro mem
            obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
            have := above y hy
            exact hl (by rw [show m = y by omega]; exact (List.takeWhile_sublist _).subset hy))
        obtain ⟨u, ru, below⟩ := tail b (by omega)
        have c := cut below e (i := m - b*B) (B := B) (by omega)
        have at' : eval (moves B p b) ((m - b*B : Nat) : Int) = eval p m := by
          rw [eval_moves]
          congr 1
          push_cast [Int.natCast_sub lo]
          omega
        rw [at'] at c
        have ru : (rest B u : Int) ≤ R := by exact_mod_cast ru
        simp only [fits, Bool.and_eq_true, Nat.ble_eq] at ok
        exact apart (by omega) room ok.2 ⟨by omega, by omega⟩ rfl rfl rfl rfl g hz
      | [] | [_] | [_, _] | [_, _, _] => rw [e] at h; simp [lanes] at h
    · refine ih (b := b+1) (l := l.dropWhile (Nat.blt · (b*B+B))) (fun j hj => tail j (by omega)) ?_ (by rw [Nat.succ_mul]; omega)
        (by rwa [show b+1+n = b+(n+1) by omega]) fun mem => hl ((List.dropWhile_sublist _).subset mem)
      rw [Nat.succ_mul]
      exact more

theorem sweep_sound {s : Moments} {w k v t D n : Nat} (hs : s.Of w (2^k)) {p : List Int}
    {l : List Nat} (h : sweep s w k v t D n p l = true) {m : Nat} (hm : m < n*2^k) (hl : m ∉ l)
    {z : Int} (hz : z % 2 = 1) : D ≤ (eval p m - z*2^(v+t)).natAbs := by
  obtain ⟨u, eu, hu⟩ := growN_eq (2^k) n (p.map Int.natAbs)
  simp only [sweep, forceNat_eq, forceList_eq, hu, Bool.and_eq_true] at h
  have abs : castAll (p.map Int.natAbs) = p.map fun a => (a.natAbs : Int) := by
    simp [castAll, List.map_map, Function.comp_def]
  have non : Nonneg (castAll (p.map Int.natAbs)) := by
    intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    omega
  refine loop_sound (b := 0) (R := rest (2^k) u) ⟨hs, rfl, rfl, rfl⟩ h.1 (Nat.le_refl _) ?_
    (by simpa [moves] using h.2) (by omega) (by simpa using hm) hl hz
  intro j hj
  refine ⟨u, Nat.le_refl _, ?_⟩
  rw [eu]
  have base : Below p (castAll (p.map Int.natAbs)) := abs ▸ Below.refl_abs p
  have pos : (0:Int) ≤ (2^k : Nat) := Int.natCast_nonneg _
  exact (base.moves pos j).trans (below_moves pos non (by omega))

end AsIf.Sweep
