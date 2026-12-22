/-!
Integer polynomials as coefficient lists, lowest degree first, with a bound on
a symmetric interval. A Taylor expansion about the center of a block makes the
higher coefficients small, so the crude bound by absolute values suffices.
-/

namespace AsIf.Poly

def eval : List Int → Int → Int
  | [], _ => 0
  | c :: l, x => c + x * eval l x

def add : List Int → List Int → List Int
  | [], l => l
  | l, [] => l
  | a :: l, b :: r => (a+b) :: add l r

def scale (a : Int) : List Int → List Int
  | [] => []
  | c :: l => a*c :: scale a l

def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: l, r => add (scale a r) (0 :: mul l r)

theorem eval_add (l r : List Int) (x : Int) : eval (add l r) x = eval l x + eval r x := by
  induction l generalizing r with
  | nil => simp [add, eval]
  | cons a l ih =>
    cases r with
    | nil => simp [add, eval]
    | cons b r => simp only [add, eval, ih, Int.mul_add]; omega

theorem eval_scale (a : Int) (l : List Int) (x : Int) : eval (scale a l) x = a * eval l x := by
  induction l with
  | nil => simp [eval, scale]
  | cons c l ih => simp only [eval, scale, ih, Int.mul_add, Int.mul_left_comm]

theorem eval_mul (l r : List Int) (x : Int) : eval (mul l r) x = eval l x * eval r x := by
  induction l with
  | nil => simp [eval, mul]
  | cons a l ih =>
    simp only [eval, mul, eval_add, eval_scale, ih, Int.add_mul, Int.mul_assoc, Int.zero_add]

/-- The sum of the absolute terms at `h`. -/
def size : List Int → Nat → Nat
  | [], _ => 0
  | c :: l, h => c.natAbs + h * size l h

theorem size_bound (l : List Int) {x : Int} {h : Nat} (hx : x.natAbs ≤ h) :
    (eval l x).natAbs ≤ size l h := by
  induction l with
  | nil => simp [eval]
  | cons c l ih =>
    have := Nat.mul_le_mul hx ih
    rw [← Int.natAbs_mul] at this
    simp only [eval, size]
    omega

/-- The constant term outweighs the rest for every argument up to `h`. -/
def positive : List Int → Nat → Bool
  | [], _ => true
  | c :: l, h => decide (((h * size l h : Nat) : Int) ≤ c)

theorem positive_sound {l : List Int} {x : Int} {h : Nat} (p : positive l h)
    (hx : x.natAbs ≤ h) : 0 ≤ eval l x := by
  cases l with
  | nil => simp [eval]
  | cons c l =>
    have := Nat.mul_le_mul hx (size_bound l hx)
    rw [← Int.natAbs_mul] at this
    have := of_decide_eq_true p
    simp only [eval]
    omega

end AsIf.Poly
