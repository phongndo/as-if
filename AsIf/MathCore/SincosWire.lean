import AsIf.MathCore.SincosCells
import AsIf.MathCore.SincosIndex

/-!
What the stage checks say about words.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT.Lane Real32 Model

/-- The exact sum of a pair. -/
def sum (p : DF) : Rat := rv p.hi + rv p.lo

/-- Both parts are finite and lie in given ranges. -/
structure Fits (p : DF) (a b : Range) : Prop where
  fh : finite p.hi
  fl : finite p.lo
  hi : In a (rv p.hi)
  lo : In b (rv p.lo)

theorem finite_zero : finite (0#32 : W) := by unfold finite; decide

theorem finite_get {l : List W} (h : ∀ w ∈ l, finite w) (i : Nat) : finite (get l i) := by
  unfold Program.get
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact finite_zero
  | some w => exact h w (List.mem_of_getElem? e)

theorem old2 (p : List Op) {x0 x1 : W} (i : Nat) (h : i < 2) :
    get (run p [x0, x1]) i = get [x0, x1] i := get_run p (l := [x0, x1]) h

theorem old4 (p : List Op) {x0 x1 x2 x3 : W} (i : Nat) (h : i < 4) :
    get (run p [x0, x1, x2, x3]) i = get [x0, x1, x2, x3] i := get_run p (l := [x0, x1, x2, x3]) h

theorem add_stage {T : Nat} {b0 b1 b2 b3 o0 o1 e : Range} {t : Ex}
    (ok : analyze T addOps [b0, b1, b2, b3]
      [(v 13, o0), (v 15, o1), (.sub (pair 13 15) t, e)] = true)
    {a b : DF} (ha : Fits a b0 b1) (hb : Fits b b2 b3) :
    ∃ g : Nat → Rat, g 0 = rv a.hi ∧ g 1 = rv a.lo ∧
      Fits (asif_df_add a b) o0 o1 ∧ In e (sum (asif_df_add a b) - t.value g) := by
  obtain ⟨x0, x1⟩ := a
  obtain ⟨x2, x3⟩ := b
  have a := analyze_sound ok (ws := [x0, x1, x2, x3])
    (finite_get (by simp [ha.fh, ha.fl, hb.fh, hb.fl])) ⟨ha.hi, ha.lo, hb.hi, hb.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run addOps [x0, x1, x2, x3]) 0 = x0 := old4 _ 0 (by decide)
  have g1 : get (run addOps [x0, x1, x2, x3]) 1 = x1 := old4 _ 1 (by decide)
  have e := add_run x0 x1 x2 x3
  generalize run addOps [x0, x1, x2, x3] = R at *
  rw [e]
  exact ⟨_, congrArg rv g0, congrArg rv g1,
    ⟨a.1 13, a.1 15, a.2.1, a.2.2.1⟩, a.2.2.2.1⟩

theorem square_stage {T : Nat} {b0 b1 o0 o1 e : Range}
    (ok : analyze T squareOps [b0, b1]
      [(v 7, o0), (v 9, o1), (.sub (pair 7 9) (.mul (pair 0 1) (pair 0 1)), e)] = true)
    {d : DF} (hd : Fits d b0 b1) :
    Fits (square d) o0 o1 ∧ In e (sum (square d) - sum d * sum d) := by
  obtain ⟨x0, x1⟩ := d
  have a := analyze_sound ok (ws := [x0, x1])
    (finite_get (by simp [hd.fh, hd.fl])) ⟨hd.hi, hd.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run squareOps [x0, x1]) 0 = x0 := old2 _ 0 (by decide)
  have g1 : get (run squareOps [x0, x1]) 1 = x1 := old2 _ 1 (by decide)
  have e := square_run x0 x1
  generalize run squareOps [x0, x1] = R at *
  rw [g0, g1] at a
  rw [e]
  exact ⟨⟨a.1 7, a.1 9, a.2.1, a.2.2.1⟩, a.2.2.2.1⟩

theorem sin_stage {T : Nat} {b0 b1 b2 b3 o0 o1 e : Range}
    (ok : analyze T sinOps [b0, b1, b2, b3] [(v 61, o0), (v 63, o1),
      (.sub (pair 61 63) (.mul (pair 0 1) (.poly sinHalf (pair 2 3))), e)] = true)
    {d q : DF} (hd : Fits d b0 b1) (hq : Fits q b2 b3) :
    Fits (sinPart d q) o0 o1 ∧ In e (sum (sinPart d q) - sum d * horner sinHalf (sum q)) := by
  obtain ⟨x0, x1⟩ := d
  obtain ⟨x2, x3⟩ := q
  have a := analyze_sound ok (ws := [x0, x1, x2, x3])
    (finite_get (by simp [hd.fh, hd.fl, hq.fh, hq.fl])) ⟨hd.hi, hd.lo, hq.hi, hq.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run sinOps [x0, x1, x2, x3]) 0 = x0 := old4 _ 0 (by decide)
  have g1 : get (run sinOps [x0, x1, x2, x3]) 1 = x1 := old4 _ 1 (by decide)
  have g2 : get (run sinOps [x0, x1, x2, x3]) 2 = x2 := old4 _ 2 (by decide)
  have g3 : get (run sinOps [x0, x1, x2, x3]) 3 = x3 := old4 _ 3 (by decide)
  have e := sin_run x0 x1 x2 x3
  generalize run sinOps [x0, x1, x2, x3] = R at *
  rw [g0, g1, g2, g3] at a
  rw [e]
  exact ⟨⟨a.1 61, a.1 63, a.2.1, a.2.2.1⟩, a.2.2.2.1⟩

theorem cos_stage {T : Nat} {b0 b1 o0 o1 e : Range}
    (ok : analyze T cosOps [b0, b1]
      [(v 52, o0), (v 54, o1), (.sub (pair 52 54) (.poly cosHalf (pair 0 1)), e)] = true)
    {q : DF} (hq : Fits q b0 b1) :
    Fits (cosPart q) o0 o1 ∧ In e (sum (cosPart q) - horner cosHalf (sum q)) := by
  obtain ⟨x0, x1⟩ := q
  have a := analyze_sound ok (ws := [x0, x1])
    (finite_get (by simp [hq.fh, hq.fl])) ⟨hq.hi, hq.lo, trivial⟩
  simp only [List.forall_mem_cons, Ex.value] at a
  have g0 : get (run cosOps [x0, x1]) 0 = x0 := old2 _ 0 (by decide)
  have g1 : get (run cosOps [x0, x1]) 1 = x1 := old2 _ 1 (by decide)
  have e := cos_run x0 x1
  generalize run cosOps [x0, x1] = R at *
  rw [g0, g1] at a
  rw [e]
  exact ⟨⟨a.1 52, a.1 54, a.2.1, a.2.2.1⟩, a.2.2.2.1⟩

/-- The last normalization of `combine`. -/
theorem combine_last (l : List W) (hl : l.length = 8) :
    get (run combineOps l) 33 = fadd (get (run combineOps l) 29) (get (run combineOps l) 32) ∧
    get (run combineOps l) 35 = fsub (get (run combineOps l) 32)
      (fsub (get (run combineOps l) 33) (get (run combineOps l) 29)) ∧
    get (run combineOps l) 34 = fsub (get (run combineOps l) 33) (get (run combineOps l) 29) := by
  have s := steps_run (p := combineOps) (l := l) (by rw [hl]; decide)
  rw [hl] at s
  generalize run combineOps l = R at *
  simp only [combineOps, Steps, Step, width, Nat.reduceAdd, and_true] at s
  refine ⟨?_, ?_, ?_⟩ <;> simp only [s]

theorem ordered_of {a b : W} {c : Int} {r s : Nat} (ha : In (c, r) (rv a)) (hb : In (0, s) (rv b))
    (h : r + s < c.natAbs) : (val b).natAbs < (val a).natAbs := by
  have := in_iff.mp ha
  have := in_iff.mp hb
  omega

/-- The result of a normalization is normalized. -/
theorem normal_of {a b : W} (fa : finite a) (fb : finite b) (h : (val b).natAbs < (val a).natAbs)
    (fs : finite (fadd a b)) (fe : finite (fsub b (fsub (fadd a b) a)))
    (ft : finite (fsub (fadd a b) a)) :
    fadd (fadd a b) (fsub b (fsub (fadd a b) a)) = fadd a b :=
  (fastTwoSum_pair fa fb (by omega) (by omega) fs ft fe).2

theorem old8 (p : List Op) {x0 x1 x2 x3 x4 x5 x6 x7 : W} {R : List W}
    (e : run p [x0, x1, x2, x3, x4, x5, x6, x7] = R) :
    get R 0 = x0 ∧ get R 1 = x1 ∧ get R 2 = x2 ∧ get R 3 = x3 ∧
      get R 4 = x4 ∧ get R 5 = x5 ∧ get R 6 = x6 ∧ get R 7 = x7 := by
  have g (i : Nat) (h : i < 8) : get R i = get [x0, x1, x2, x3, x4, x5, x6, x7] i := by
    rw [← e]; exact get_run p (l := [x0, x1, x2, x3, x4, x5, x6, x7]) h
  exact ⟨g 0 (by decide), g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide),
      g 5 (by decide), g 6 (by decide), g 7 (by decide)⟩

/-- `a*x + b*y`: what a check says about all registers. -/
theorem combine_stage {T : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : Range} {l : List Claim}
    (ok : analyze T combineOps [b0, b1, b2, b3, b4, b5, b6, b7] l = true)
    {a b y x : DF} (ha : Fits a b0 b1) (hb : Fits b b2 b3) (hy : Fits y b4 b5) (hx : Fits x b6 b7) :
    ∃ R : List W, combine a b y x = ⟨get R 33, get R 35⟩ ∧ (∀ i, finite (get R i)) ∧
      (get R 33 = fadd (get R 29) (get R 32) ∧
        get R 35 = fsub (get R 32) (fsub (get R 33) (get R 29))) ∧
      get R 34 = fsub (get R 33) (get R 29) ∧
      (get R 0 = a.hi ∧ get R 1 = a.lo ∧ get R 2 = b.hi ∧ get R 3 = b.lo ∧
        get R 4 = y.hi ∧ get R 5 = y.lo ∧ get R 6 = x.hi ∧ get R 7 = x.lo) ∧
      ∀ q ∈ l, In q.2 (q.1.value fun i => rv (get R i)) := by
  obtain ⟨x0, x1⟩ := a
  obtain ⟨x2, x3⟩ := b
  obtain ⟨x4, x5⟩ := y
  obtain ⟨x6, x7⟩ := x
  have a := analyze_sound ok (ws := [x0, x1, x2, x3, x4, x5, x6, x7])
    (finite_get (by simp [ha.fh, ha.fl, hb.fh, hb.fl, hy.fh, hy.fl, hx.fh, hx.fl]))
    ⟨ha.hi, ha.lo, hb.hi, hb.lo, hy.hi, hy.lo, hx.hi, hx.lo, trivial⟩
  have e := combine_run x0 x1 x2 x3 x4 x5 x6 x7
  have z := combine_last [x0, x1, x2, x3, x4, x5, x6, x7] rfl
  generalize hR : run combineOps [x0, x1, x2, x3, x4, x5, x6, x7] = R at a e z
  have g := old8 _ hR
  clear hR ok
  exact ⟨R, e, a.1, ⟨z.1, z.2.1⟩, z.2.2, g, a.2⟩

/-- Finite, normalized, and within `e` of `t`. -/
structure Near (p : DF) (t e : Rat) : Prop where
  fh : finite p.hi
  fl : finite p.lo
  normal : fadd p.hi p.lo = p.hi
  near : Within (sum p - t) e

theorem normal_regs {R : List W} {c : Int} {r s : Nat} (fin : ∀ i, finite (get R i))
    (e33 : get R 33 = fadd (get R 29) (get R 32))
    (e35 : get R 35 = fsub (get R 32) (fsub (get R 33) (get R 29)))
    (e34 : get R 34 = fsub (get R 33) (get R 29)) (h29 : In (c, r) (rv (get R 29)))
    (h32 : In (0, s) (rv (get R 32))) (dom : r + s < c.natAbs) :
    fadd (get R 33) (get R 35) = get R 33 := by
  have o := ordered_of h29 h32 dom
  have f29 := fin 29
  have f32 := fin 32
  have f33 := fin 33
  have f34 := fin 34
  have f35 := fin 35
  clear fin
  generalize get R 29 = a at *
  generalize get R 32 = b at *
  generalize get R 33 = p at *
  generalize get R 34 = q at *
  generalize get R 35 = t at *
  subst e34 e35 e33
  exact normal_of f29 f32 o f33 f35 f34

/-- A combination whose last addends are in order. -/
theorem combine_normal {T : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : Range} {c : Int} {r s : Nat}
    {l : List Claim} (ok : analyze T combineOps [b0, b1, b2, b3, b4, b5, b6, b7] l = true)
    (h29 : (v 29, ((c, r) : Range)) ∈ l) (h32 : (v 32, (((0:Int), s) : Range)) ∈ l)
    (dom : r + s < c.natAbs)
    {a b y x : DF} (ha : Fits a b0 b1) (hb : Fits b b2 b3) (hy : Fits y b4 b5) (hx : Fits x b6 b7) :
    finite (combine a b y x).hi ∧ finite (combine a b y x).lo ∧
      fadd (combine a b y x).hi (combine a b y x).lo = (combine a b y x).hi := by
  obtain ⟨R, eq, fin, e, e34, -, cl⟩ := combine_stage ok ha hb hy hx
  have c29 := cl _ h29
  have c32 := cl _ h32
  rw [eq]
  exact ⟨fin 33, fin 35, normal_regs fin e.1 e.2 e34 c29 c32 dom⟩

end AsIf.Sincos
