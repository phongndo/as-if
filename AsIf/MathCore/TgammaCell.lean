import AsIf.MathCore.GammaPoly
import AsIf.MathCore.ErffPoly

/-!
Integer polynomials in the kernel, faster than with the operations of `Int`: a step looks at the signs once and
then computes with `Nat`. Every function calls its last argument with the result, evaluated once, and its
`_eq` lemma names the result.
-/

namespace AsIf.Tgamma
open Poly Sweep EFT.Lane
open Erf (total zoom floorAll)
open Arc (lineFrom)

variable {α : Type}

noncomputable abbrev pos (n : Nat) (f : Int → α) : α :=
  Nat.rec (motive := fun _ => α) (f (.ofNat 0)) (fun n _ => f (.ofNat (Nat.succ n))) n
noncomputable abbrev neg (n : Nat) (f : Int → α) : α :=
  Nat.rec (motive := fun _ => α) (f (.negSucc 0)) (fun n _ => f (.negSucc (Nat.succ n))) n

theorem pos_eq (n : Nat) (f : Int → α) : pos n f = f n := by cases n <;> rfl
theorem neg_eq (n : Nat) (f : Int → α) : neg n f = f (.negSucc n) := by cases n <;> rfl

/-- `a - b`. -/
noncomputable def diff (a b : Nat) (f : Int → α) : α :=
  cond (Nat.ble b a) (pos (Nat.sub a b) f) (neg (Nat.pred (Nat.sub b a)) f)

theorem diff_eq (a b : Nat) (f : Int → α) : diff a b f = f ((a:Int) - b) := by
  unfold diff
  cases h : Nat.ble b a with
  | true =>
    have := Nat.ble_eq.mp h
    rw [Bool.cond_true, pos_eq]; congr 1; simp only [Nat.sub_eq]; omega
  | false =>
    have : ¬ b ≤ a := fun c => by rw [Nat.ble_eq.mpr c] at h; exact Bool.noConfusion h
    rw [Bool.cond_false, neg_eq]; congr 1; simp only [Nat.sub_eq, Nat.pred_eq_sub_one]; omega

/-- `a + s*b`. -/
noncomputable def mulAdd (a s b : Int) (f : Int → α) : α :=
  Int.rec (motive := fun _ => α)
    (fun s => Int.rec (motive := fun _ => α)
      (fun b => Int.rec (motive := fun _ => α) (fun a => pos (Nat.add a (Nat.mul s b)) f)
        (fun a => diff (Nat.mul s b) (Nat.succ a) f) a)
      (fun b => Int.rec (motive := fun _ => α) (fun a => diff a (Nat.mul s (Nat.succ b)) f)
        (fun a => neg (Nat.add a (Nat.mul s (Nat.succ b))) f) a) b)
    (fun s => Int.rec (motive := fun _ => α)
      (fun b => Int.rec (motive := fun _ => α) (fun a => diff a (Nat.mul (Nat.succ s) b) f)
        (fun a => neg (Nat.add a (Nat.mul (Nat.succ s) b)) f) a)
      (fun b => Int.rec (motive := fun _ => α) (fun a => pos (Nat.add a (Nat.mul (Nat.succ s) (Nat.succ b))) f)
        (fun a => diff (Nat.mul (Nat.succ s) (Nat.succ b)) (Nat.succ a) f) a) b) s

theorem mulAdd_eq (a s b : Int) (f : Int → α) : mulAdd a s b f = f (a + s*b) := by
  cases s <;> cases b <;> cases a <;> simp only [mulAdd, pos_eq, neg_eq, diff_eq] <;> congr 1 <;>
    simp only [Int.negSucc_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq] <;>
    push_cast <;> grind

/-- `a/M`, rounded down. -/
noncomputable def divI (M : Nat) (a : Int) (f : Int → α) : α :=
  Int.rec (motive := fun _ => α) (fun a => pos (Nat.div a M) f) (fun a => neg (Nat.div a M) f) a

theorem divI_eq {M : Nat} (hM : 0 < M) (a : Int) (f : Int → α) : divI M a f = f (a/(M:Int)) := by
  cases a with
  | ofNat a => simp only [divI, pos_eq]; congr 1
  | negSucc a =>
    simp only [divI, neg_eq]; congr 1
    rw [Int.negSucc_ediv _ (by omega)]
    rw [Int.negSucc_eq]
    rfl

/-- `(a*2^r - s*c)/M`. -/
noncomputable def step (s : Int) (M R : Nat) (a c : Int) (f : Int → α) : α :=
  mulAdd 0 R a fun a => mulAdd a s c fun a => divI M a f

noncomputable def blendF (s : Int) (x : List Int) : List Int → (List Int → α) → α :=
  List.rec (motive := fun _ => List Int → (List Int → α) → α) (fun _ f => f []) (fun a x ih y f =>
    List.rec (motive := fun _ => α) (f (a::x)) (fun b y _ => mulAdd a s b fun c => ih y fun l => f (c::l)) y) x

theorem blendF_eq (s : Int) (x y : List Int) (f : List Int → α) : blendF s x y f = f (blend s x y) := by
  induction x generalizing y f with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      change mulAdd a s b (fun c => blendF s x y fun l => f (c::l)) = _
      rw [mulAdd_eq, ih]; rfl

/-- The coefficients of `p(x+s)`. -/
noncomputable def moveF (s : Int) (l : List Int) : (List Int → α) → α :=
  List.rec (motive := fun _ => (List Int → α) → α) (fun f => f [])
    (fun a _ ih f => ih fun q => blendF s (a::q) q f) l

theorem moveF_eq (s : Int) (l : List Int) (f : List Int → α) : moveF s l f = f (move s l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change moveF s l (fun q => blendF s (a::q) q f) = _
    rw [ih, blendF_eq]; rfl

/-- `lineFrom`. `M` is `2^(g*n)` and `R` is `2^g`. -/
noncomputable def lineF (R : Nat) (l : List Int) : Nat → (List Int → α) → α :=
  List.rec (motive := fun _ => Nat → (List Int → α) → α) (fun _ f => f []) (fun a _ ih M f =>
    mulAdd 0 M a fun a => forceNat (Nat.div M R) fun M => ih M fun l => f (a::l)) l

theorem lineF_eq (g n : Nat) (l : List Int) (h : l.length ≤ n+1) (f : List Int → α) :
    lineF (2^g) l (2^(g*n)) f = f (lineFrom g n l) := by
  induction l generalizing n f with
  | nil => rfl
  | cons a l ih =>
    change mulAdd 0 ((2^(g*n) : Nat) : Int) a (fun a => forceNat (2^(g*n)/2^g) fun M => lineF (2^g) l M fun l => f (a::l)) = _
    rw [mulAdd_eq, forceNat_eq]
    have e : (0 + ((2^(g*n) : Nat) : Int)*a) = a*2^(g*n) := by push_cast; grind
    cases n with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp (by simpa using h)
      subst this
      rw [e]; rfl
    | succ n =>
      rw [show g*(n+1) = g*n+g by grind, Nat.pow_add, Nat.mul_div_cancel _ (Nat.pow_pos (by decide)),
        ih n (by simpa using h), ← Nat.pow_add, show g*n+g = g*(n+1) by grind, e]
      rfl

noncomputable def floorF (M : Nat) (l : List Int) : (List Int → α) → α :=
  List.rec (motive := fun _ => (List Int → α) → α) (fun f => f [])
    (fun a _ ih f => divI M a fun a => ih fun l => f (a::l)) l

theorem floorF_eq {M : Nat} (hM : 0 < M) (l : List Int) (f : List Int → α) : floorF M l f = f (floorAll M l) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change divI M a (fun a => floorF M l fun l => f (a::l)) = _
    rw [divI_eq hM, ih]; rfl

noncomputable def zoomF (g : Nat) (c : Int) (l : List Int) (f : List Int → α) : α :=
  forceNat (2^(g*(l.length-1))) fun M => forceNat (2^g) fun R =>
  lineF R l M fun l => moveF c l fun l => floorF M l f

theorem zoomF_eq (g : Nat) (c : Int) (l : List Int) (f : List Int → α) : zoomF g c l f = f (zoom g c l) := by
  simp only [zoomF, forceNat_eq]
  rw [lineF_eq _ _ _ (by omega), moveF_eq, floorF_eq (Nat.pow_pos (by decide))]
  rfl

/-- The sum of the absolute coefficients, and `s`. -/
noncomputable def totalF (l : List Int) : Nat → (Nat → α) → α :=
  List.rec (motive := fun _ => Nat → (Nat → α) → α) (fun s f => f s)
    (fun a _ ih s f => forceNat (Nat.add a.natAbs s) fun s => ih s f) l

theorem totalF_eq (l : List Int) (s : Nat) (f : Nat → α) : totalF l s f = f (total l + s) := by
  induction l generalizing s with
  | nil => simp [totalF, total]
  | cons a l ih =>
    change forceNat (a.natAbs + s) (fun s => totalF l s f) = _
    rw [forceNat_eq, ih, total]; congr 1; omega

/-! ### Quotients -/

/-- The coefficients of `2^r*p(w)/(a + s*w)`, for `s = ±1`. `c` is the quotient before the first one. -/
def quot (s : Int) (a r : Nat) : Int → List Int → List Int
  | _, [] => []
  | c, p::l => (2^r*p - s*c)/(a:Int) :: quot s a r ((2^r*p - s*c)/(a:Int)) l

/-- The last quotient. -/
def final (s : Int) (a r : Nat) : Int → List Int → Int
  | c, [] => c
  | c, p::l => final s a r ((2^r*p - s*c)/(a:Int)) l

noncomputable def quotF (s : Int) (a R : Nat) (l : List Int) : Int → (List Int → Int → α) → α :=
  List.rec (motive := fun _ => Int → (List Int → Int → α) → α) (fun c f => f [] c) (fun p _ ih c f =>
    mulAdd 0 R p fun p => mulAdd p (-s) c fun p => divI a p fun q => ih q fun l c => f (q::l) c) l

theorem quotF_eq (s : Int) {a : Nat} (ha : 0 < a) (r : Nat) (c : Int) (l : List Int) (f : List Int → Int → α) :
    quotF s a (2^r) l c f = f (quot s a r c l) (final s a r c l) := by
  induction l generalizing c f with
  | nil => rfl
  | cons p l ih =>
    change mulAdd 0 ((2^r : Nat) : Int) p (fun p => mulAdd p (-s) c fun p => divI a p fun q =>
      quotF s a (2^r) l q fun l c => f (q::l) c) = _
    rw [mulAdd_eq, mulAdd_eq, divI_eq ha, ih]
    have e : 0 + ((2^r : Nat) : Int)*p + -s*c = 2^r*p - s*c := by push_cast; grind
    rw [e]; rfl

/-- The error of `quot`, from the error `e` of the numerator. -/
def quotErr (s : Int) (a r : Nat) (l : List Int) (e : Nat) : Nat :=
  (e*2^r + l.length*a + (final s a r 0 l).natAbs)/(a-1) + 1

noncomputable def divide (s : Int) (a r : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) : α :=
  forceNat (2^r) fun R => quotF s a R l 0 fun q c =>
  forceNat ((e*R + l.length*a + c.natAbs)/(a-1) + 1) fun e => f q e

theorem divide_eq (s : Int) {a : Nat} (ha : 0 < a) (r : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) :
    divide s a r l e f = f (quot s a r 0 l) (quotErr s a r l e) := by
  simp only [divide, quotF_eq s ha, forceNat_eq, quotErr]

/-- The polynomial on the part `(w+c)/2^g` of the interval, cut to `n` coefficients. -/
noncomputable def part (g : Nat) (c : Int) (n : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) : α :=
  zoomF g c l fun z => totalF (z.drop n) (e + l.length) fun e => Cell.forceInts (z.take n) fun z => f z e

theorem part_eq (g : Nat) (c : Int) (n : Nat) (l : List Int) (e : Nat) (f : List Int → Nat → α) :
    part g c n l e f = f ((zoom g c l).take n) (total ((zoom g c l).drop n) + (e + l.length)) := by
  simp only [part, zoomF_eq, totalF_eq, Cell.forceInts_eq]

end AsIf.Tgamma
