import AsIf.MathCore.SincosRange

/-!
For an input `t = ±m/2^g` of a run, the unrounded sine or cosine of `π*t` is within the margin
of the run of the polynomial that the sweep covers.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model Poly

theorem low_of_normal {h l : W} (fh : finite h) (fl : finite l) (n : fadd h l = h)
    (big : 2^24 ≤ (val h).natAbs) : Low h l := by
  have c := (val_code h).1
  have e : 2 ≤ h.toNat % 2^31 / 2^23 := by
    apply Nat.le_of_not_lt
    intro lt
    rw [value_low (by omega)] at c
    omega
  have p := (parts fh fl n e).1
  have a := p.high
  have b := p.small
  unfold Low
  generalize 2^(h.toNat % 2^31 / 2^23 - 1) = K at *
  rw [a, Nat.add_mul]
  omega

/-! ### Signs -/

/-- `x*l(x^2)` and `l(x^2)` as lists of coefficients. -/
def odds : List Int → List Int
  | [] => []
  | c::l => 0 :: c :: odds l
def evens : List Int → List Int
  | [] => []
  | c::l => c :: 0 :: evens l

theorem horner_odds (l : List Int) (x : Rat) : horner (odds l) x = x*horner l (x*x) := by
  induction l with
  | nil => simp [odds, horner]
  | cons c l ih =>
    simp only [odds, horner, ih]
    rw [show ((0:Int):Rat) = 0 from rfl]; grind

theorem horner_evens (l : List Int) (x : Rat) : horner (evens l) x = horner l (x*x) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [evens, horner, ih]
    rw [show ((0:Int):Rat) = 0 from rfl]; grind

theorem coeffs_shape : sinCoeffs = odds sinHalf ∧ cosCoeffs = evens cosHalf := by decide +kernel

theorem sin_sign {s : Int} (hs : s = 1 ∨ s = -1) (x : Rat) : sinPoly (s*x) = s*sinPoly x := by
  unfold sinPoly
  rw [coeffs_shape.1, horner_odds, horner_odds]
  rcases hs with e | e <;> subst e
  · rw [show ((1:Int):Rat) = 1 from rfl]; grind
  · rw [show ((-1:Int):Rat) = -1 from rfl, show (-1*x)*(-1*x) = x*x by grind]; grind

theorem cos_sign {s : Int} (hs : s = 1 ∨ s = -1) (x : Rat) : cosPoly (s*x) = cosPoly x := by
  unfold cosPoly
  rw [coeffs_shape.2, horner_evens, horner_evens]
  rcases hs with e | e <;> subst e
  · rw [show ((1:Int):Rat) = 1 from rfl]; grind
  · rw [show ((-1:Int):Rat) = -1 from rfl, show (-1*x)*(-1*x) = x*x by grind]

/-! ### The argument -/

/-- The facts that a range check records. -/
structure Ranged (u : Run) : Prop where
  two : ∀ s : Int, s = 1 ∨ s = -1 → u.argCheck2 s = true
  three : ∀ s : Int, s = 1 ∨ s = -1 → u.argCheck3 s = true
  total : u.total = true
  shape : (((((((2^120 + u.piRad ≤ u.piMid.toNat ∧ u.piMid.toNat + u.piRad ≤ 51*2^154) ∧
    u.piRad + u.top/2^21 < u.piMid.toNat) ∧ 2^81 < u.d*2^(160-u.e)) ∧ u.g ≤ 48) ∧ u.e ≤ 160) ∧
    u.m1 ≤ u.m0 + u.blocks*2^u.k) ∧ 71 + u.h ≤ 200) ∧ u.m0 < u.m1

theorem ranged {i : Nat} (h : i < 60) : Ranged (nth i) := by
  have c := range_check i h
  generalize nth i = u at *
  unfold Run.rangeCheck Run.shape at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := c
  refine ⟨fun s hs => ?_, fun s hs => ?_, e, f⟩
  · rcases hs with h | h <;> rw [h]
    · exact a
    · exact b
  · rcases hs with h | h <;> rw [h]
    · exact c
    · exact d

/-- What the core needs to know about `r`. -/
structure Arg (u : Run) (r : DF) (t : Rat) : Prop where
  fh : finite r.hi
  fl : finite r.lo
  normal : fadd r.hi r.lo = r.hi
  low : 2^120 ≤ (val r.hi).natAbs*2^11
  high : (val r.hi).natAbs*2^11 ≤ u.piMid.toNat + u.piRad
  near : In (0, u.argErr) (sum r - piRat*t)

variable {u : Run} {s : Int} {t : W} {m : Nat}

theorem in_box (hg : u.g ≤ 48) (lo : u.first ≤ m) (hi : m < u.m1)
    (e : val t = s*(m*2^(149-u.g) : Nat)) (hs : s = 1 ∨ s = -1) : In (s*u.mid, u.rad) (rv t) := by
  refine in_iff.mpr ?_
  unfold Run.mid Run.rad
  have p : (2:Nat)^(149-u.g)*2^11 = 2*2^(159-u.g) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have v : val t * 2^11 = s*((m*(2*2^(159-u.g)) : Nat) : Int) := by
    rw [e, ← p, ← Nat.mul_assoc, Int.natCast_mul (m*_) (2^11), ← Int.mul_assoc]; rfl
  rw [v]
  generalize 2^(159-u.g) = G
  generalize u.first = f at *
  generalize u.m1 = b at *
  have x1 : ((f+b-1)*G : Nat) + (b-1-f)*G = 2*((b-1)*G) := by
    rw [← Nat.add_mul, ← Nat.mul_assoc]; congr 1; omega
  have x2 : ((f+b-1)*G : Nat) = 2*(f*G) + (b-1-f)*G := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1; omega
  have x3 : m*(2*G) = 2*(m*G) := by grind
  have y1 := Nat.mul_le_mul_right G lo
  have y2 := Nat.mul_le_mul_right G (show m ≤ b-1 by omega)
  rw [x3]
  generalize (f+b-1)*G = A at *
  generalize (b-1-f)*G = B at *
  generalize f*G = C at *
  generalize (b-1)*G = D at *
  generalize m*G = E at *
  rcases hs with e | e <;> subst e <;> omega

theorem arg_of_regs {R : List W} {a b c d x : Nat} (rg : Ranged u) (hs : s = 1 ∨ s = -1)
    (fin : ∀ i, finite (get R i))
    (e1 : get R c = fadd (get R a) (get R b)) (e2 : get R x = fsub (get R c) (get R a))
    (e3 : get R d = fsub (get R b) (get R x)) (h0 : rv (get R 0) = rv t)
    (near : In (0, u.argErr) ((rv (get R c) + rv (get R d)) - (piInt : Rat)/unit*rv (get R 0)))
    (hc : In (s*u.piMid, u.piRad) (rv (get R c))) (ha : In (s*u.piMid, u.piRad) (rv (get R a)))
    (hb : In u.low (rv (get R b))) : Arg u ⟨get R c, get R d⟩ (rv t) := by
  have sh := rg.shape
  have fa := fin a
  have fb := fin b
  have fc := fin c
  have fx := fin x
  have fd := fin d
  have mag : (s*u.piMid).natAbs = u.piMid.toNat := by
    rcases hs with e | e <;> subst e <;> omega
  have o := ordered_of ha hb (by rw [mag]; exact sh.1.1.1.1.1.1.2)
  have c1 := in_iff.mp hc
  rw [h0] at near
  refine ⟨fc, fd, ?_, ?_, ?_, near⟩
  · clear near hc ha hb c1 fin h0
    generalize get R a = A at *
    generalize get R b = B at *
    generalize get R c = C at *
    generalize get R d = D at *
    generalize get R x = X at *
    subst e3 e2 e1
    exact normal_of fa fb o fc fd fx
  · have := sh.1.1.1.1.1.1.1.1
    dsimp only
    generalize u.piRad = r at *
    generalize u.piMid = p at *
    omega
  · dsimp only
    generalize u.piRad = r at *
    generalize u.piMid = p at *
    omega

theorem arg_near (rg : Ranged u) (hs : s = 1 ∨ s = -1) (three : Bool) (ft : finite t)
    (lo : u.first ≤ m) (hi : m < u.m1) (e : val t = s*(m*2^(149-u.g) : Nat)) :
    Arg u (argOf three t) (rv t) := by
  have bx : Box [(s*u.mid, u.rad)] ([t].map rv) := ⟨in_box rg.shape.1.1.1.1.2 lo hi e hs, trivial⟩
  have ff : ∀ i, finite (get [t] i) := finite_get (by simp [ft])
  cases three with
  | false =>
    have a := analyze_sound (rg.two s hs) ff bx
    have r := arg2_run t
    have h0 : get (run argOps2 [t]) 0 = t := get_run argOps2 (l := [t]) (Nat.zero_lt_one)
    simp only [List.forall_mem_cons, Ex.value] at a
    generalize run argOps2 [t] = R at *
    rw [r.1]
    exact arg_of_regs rg hs a.1 r.2.1 r.2.2.1 r.2.2.2 (by rw [h0]) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
  | true =>
    have a := analyze_sound (rg.three s hs) ff bx
    have r := arg3_run t
    have h0 : get (run argOps3 [t]) 0 = t := get_run argOps3 (l := [t]) (Nat.zero_lt_one)
    simp only [List.forall_mem_cons, Ex.value] at a
    generalize run argOps3 [t] = R at *
    rw [r.1]
    exact arg_of_regs rg hs a.1 r.2.1 r.2.2.1 r.2.2.2 (by rw [h0]) a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

end AsIf.Sincos
