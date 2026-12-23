import AsIf.MathCore.ExpGrid

/-!
The inputs `m/2^g` of `exp(-x^2)`. The exponent `-m^2/2^(2g)` is exact, in units of `2^-80` it is the integer
`expo (80-2g) m`. A run cuts the inputs into pieces, each inside one cell of `AsIf.MathCore.ExpGrid`. On a piece
the value of that cell is `taylor` of a quadratic in the input, a polynomial of degree 10, which a sweep tests.
-/

namespace AsIf.ExpNegSq
open Packed Poly Sweep Cell
open AsIf.Exp (LN taylor gapOf)

/-- `p(q(x))`. -/
def comp : List Int → List Int → List Int
  | [], _ => []
  | c::l, q => add [c] (mul (comp l q) q)

theorem eval_comp (p q : List Int) (x : Int) : eval (comp p q) x = eval p (eval q x) := by
  induction p with
  | nil => rfl
  | cons c l ih =>
    rw [comp, eval_add, eval_mul, ih]
    simp only [eval, Int.mul_zero, Int.add_zero]
    rw [Int.mul_comm]

/-- `comp`, with every coefficient evaluated once. -/
noncomputable def compI {α : Type} : List Int → List Int → (List Int → α) → α
  | [], _, f => f []
  | c::l, q, f => compI l q fun r => forceInts (add [c] (mul r q)) f

theorem compI_eq {α : Type} (p q : List Int) (f : List Int → α) : compI p q f = f (comp p q) := by
  induction p generalizing f with
  | nil => rfl
  | cons c l ih => simp only [compI, ih, forceInts_eq, comp]

/-- The exponent of the input `m`, in units of `2^-80`, for `E = 80-2g`. -/
def expo (E m : Nat) : Int := -((m^2*2^E : Nat) : Int)

/-- The exponent of the input `a+n`, less the centre of cell `c`, as a polynomial in `n`. -/
def quad (E a : Nat) (c : Int) : List Int :=
  [-((a^2*2^E : Nat) : Int) - (2*c+1)*LN, -((2*a*2^E : Nat) : Int), -((2^E : Nat) : Int)]

theorem eval_quad (E a : Nat) (c : Int) (n : Nat) :
    eval (quad E a c) n = expo E (a+n) - (2*c+1)*LN := by
  simp only [quad, eval, expo]
  push_cast
  generalize (2:Int)^E = P
  grind

theorem expo_anti {E a b : Nat} (h : a ≤ b) : expo E b ≤ expo E a := by
  unfold expo
  have : a^2*2^E ≤ b^2*2^E := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  omega

/-- The pieces of a run: `cells` holds the end and the cell of each piece, the first piece starts at `lo`.
`skip` lists `m - lo` for the skipped inputs, ascending. The separation from the midpoints is that of
`AsIf.Exp.Run` for `|x^2| ≤ 2^e`. Pieces are tested in one step each (`one`), or in blocks of `2^k`. -/
structure Run where
  g : Nat
  lo : Nat
  cells : List (Nat × Int)
  e : Nat
  k : Nat
  t : Nat
  one : Bool
  skip : List Nat

/-- The end of the last piece. -/
def endOf : Nat → List (Nat × Int) → Nat
  | a, [] => a
  | _, (b, _)::l => endOf b l

def Run.hi (r : Run) : Nat := endOf r.lo r.cells

/-- The pieces `[a, b)` of cell `c`, with the polynomial `p` of the distance from `a`. -/
def Run.piece (r : Run) (a b : Nat) (c : Int) (p : List Int) : Cell :=
  { start := a - r.lo, size := b - a, a := (Exp2.entry (2*(c%32).toNat+1) : Int), c := 1, s := 0, p := p,
    v := gapOf (c/32) - r.t, D := Exp2.entry (2*(c%32).toNat+1)*((76 + 21*2^r.e)*2^398) }

/-- Both ends of the piece `[a, b)` lie in cell `c`. -/
def inside (E a b : Nat) (c : Int) : Bool :=
  decide (expo E a < 2*(c+1)*LN) && decide (2*c*LN ≤ expo E (b-1))

/-- The skipped inputs from `b` on. -/
noncomputable def dropBelow {α : Type} (b : Nat) : List Nat → (List Nat → α) → α
  | [], f => f []
  | x::l, f => cond (Nat.blt x b) (dropBelow b l f) (f (x::l))

theorem dropBelow_eq {α : Type} (b : Nat) (l : List Nat) (f : List Nat → α) :
    ∃ s : List Nat, dropBelow b l f = f s ∧ ∀ x ∈ s, x ∈ l := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x l ih =>
    simp only [dropBelow]
    cases Nat.blt x b with
    | true =>
      obtain ⟨s, e, m⟩ := ih
      exact ⟨s, e, fun y hy => List.mem_cons_of_mem _ (m y hy)⟩
    | false => exact ⟨x::l, rfl, fun _ h => h⟩

/-- The pieces from `a` on, with the skipped inputs `sk`. -/
noncomputable def Run.go (r : Run) (test : List Nat → Cell → Bool) : Nat → List (Nat × Int) → List Nat → Bool
  | _, [], _ => true
  | a, (b, c)::l, sk => Nat.ble a b && (Nat.beq a b || (inside (80-2*r.g) a b c &&
      compI taylor (quad (80-2*r.g) a c) fun p => test sk (r.piece a b c p))) &&
      dropBelow (b - r.lo) sk fun sk => r.go test b l sk

/-- **The check of a run.** -/
noncomputable def Run.swept (r : Run) : Bool :=
  Nat.ble (2*r.g) 80 && Nat.ble r.t 524 &&
  cond r.one
    (Cell.powers (wide r.k r.t 11) 11 r.k fun S => r.go (fun sk x => x.clearOnce S r.k r.t 11 sk) r.lo r.cells r.skip)
    (forceMoments (moments (width r.k r.t) r.k) fun m => r.go (fun sk x => x.clear m r.k r.t sk) r.lo r.cells r.skip)

/-- What a test of a piece proves. -/
def Good (t : Nat) (test : List Nat → Cell → Bool) : Prop :=
  ∀ {sk : List Nat} {x : Cell}, test sk x = true → ∀ {n : Nat}, n < x.size → x.start + n ∉ sk → ∀ {z : Int},
    z % 2 = 1 → x.D ≤ (x.a * eval x.p (x.c*n + x.s) - z*2^(x.v+t)).natAbs

/-- The exponent of `m` lies in cell `c`, and the polynomial of the cell is far from the midpoints. -/
def Far (e E m : Nat) : Prop :=
  ∃ c : Int, 2*c*LN ≤ expo E m ∧ expo E m < 2*(c+1)*LN ∧ ∀ z : Int, z % 2 = 1 →
    Exp2.entry (2*(c%32).toNat+1)*((76 + 21*2^e)*2^398) ≤
      ((Exp2.entry (2*(c%32).toNat+1) : Int)*eval taylor (expo E m - (2*c+1)*LN) - z*2^gapOf (c/32)).natAbs

theorem go_sound {r : Run} {test : List Nat → Cell → Bool} (good : Good r.t test) (ht : r.t ≤ 524) :
    ∀ {a : Nat} {l : List (Nat × Int)} {sk : List Nat}, r.go test a l sk = true → r.lo ≤ a →
      ∀ {m : Nat}, a ≤ m → m < endOf a l → m - r.lo ∉ sk → Far r.e (80-2*r.g) m := by
  intro a l
  induction l generalizing a with
  | nil => intro _ _ _ _ _ hi; simp [endOf] at hi; omega
  | cons bc l ih =>
    obtain ⟨b, c⟩ := bc
    intro sk h ra m lo hi hs
    simp only [Run.go, Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨ab, piece⟩, rest⟩ := h
    obtain ⟨s, es, sub⟩ := dropBelow_eq (b - r.lo) sk fun sk => r.go test b l sk
    rw [es] at rest
    by_cases mb : m < b
    · rcases piece with eq | ⟨ins, h⟩
      · omega
      simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at ins
      rw [compI_eq] at h
      refine ⟨c, Int.le_trans ins.2 (expo_anti (by omega)), Int.lt_of_le_of_lt (expo_anti lo) ins.1,
        fun z hz => ?_⟩
      have k := good h (n := m - a) (by simp only [Run.piece]; omega)
        (by simp only [Run.piece]; rwa [show a - r.lo + (m - a) = m - r.lo by omega]) hz
      simp only [Run.piece] at k
      rw [eval_comp, Int.one_mul, Int.add_zero, eval_quad, show a + (m - a) = m by omega,
        show gapOf (c/32) - r.t + r.t = gapOf (c/32) by unfold gapOf; omega] at k
      exact k
    · exact ih rest (by omega) (by omega) (by simpa [endOf] using hi) fun m' => hs (sub _ m')

theorem clear_good {m : Moments} {k t : Nat} (hm : m.Of (width k t) (2^k)) :
    Good t fun sk x => x.clear m k t sk :=
  by intro _ _ h _ hn hs _ hz; exact Cell.clear_sound hm h hn hs hz

theorem once_good {k t : Nat} : Good t fun sk x => x.clearOnce (spec (wide k t 11) (2^k) 0 11) k t 11 sk :=
  by intro _ _ h _ hn hs _ hz; exact Cell.clearOnce_sound h hn hs hz

/-- **What a run proves.** Every input of the run that is not skipped is far from the midpoints. -/
theorem Run.far {r : Run} (h : r.swept = true) {m : Nat} (lo : r.lo ≤ m) (hi : m < r.hi)
    (hs : m - r.lo ∉ r.skip) : Far r.e (80-2*r.g) m := by
  simp only [Run.swept, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨-, ht⟩, h⟩ := h
  cases o : r.one
  · rw [o, Bool.cond_false, forceMoments_eq] at h
    exact go_sound (clear_good (moments_of _ _)) ht h (Nat.le_refl _) lo hi hs
  · rw [o, Bool.cond_true, Cell.powers_eq] at h
    exact go_sound once_good ht h (Nat.le_refl _) lo hi hs

end AsIf.ExpNegSq
