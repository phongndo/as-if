import AsIf.MathCore.TrigRot

/-!
The test of the lanes of one piece. Each lane gets a test from its value in row 0: by comparisons
with thresholds, its class, and the modulus, shift and width of the class. A lane passes if its value
plus the shift is far from the multiples of the modulus; then it is far from the midpoints of the
results. The lanes that fail must be listed.
-/

namespace AsIf.Trig
open AsIf.Packed

/-- A lane `x` passes if `2t ≤ (x + a) mod 2^q`. -/
structure Param where
  q : Nat
  a : Nat
  t : Nat

def Param.pass (p : Param) (x : Nat) : Prop := 2 * p.t ≤ (x + p.a) % 2^p.q

/-- The test that every lane passes. -/
def off : Param := ⟨0, 0, 0⟩

/-- The class of `a`: the parameters after the last threshold at most `a`. Thresholds ascend. -/
def classOf (prev : Param) : List (Nat × Param) → Nat → Param
  | [], _ => prev
  | (t, p) :: rest, a => if t ≤ a then classOf p rest a else prev

def ascending : List (Nat × Param) → Bool
  | (t, _) :: (u, p) :: rest => Nat.blt t u && ascending ((u, p) :: rest)
  | _ => true

/-- Lane `i` is 1 if `t ≤ |v i|`, where `ax` holds `|v i| + 2^81`. -/
def above (one ax t : Nat) : Nat := atLeast 162 82 (2^81 + t) one ax

/-- One parameter of the class of each lane, as a sum over the thresholds. -/
def sumSel (sel : Param → Int) (one ax : Nat) : Param → List (Nat × Param) → Int
  | _, [] => 0
  | prev, (t, p) :: rest => (sel p - sel prev) * (above one ax t : Int) + sumSel sel one ax p rest

def selVec (sel : Param → Int) (one ax : Nat) (cls : List (Nat × Param)) : Int :=
  sel off * (one : Int) + sumSel sel one ax off cls

def selM (p : Param) : Int := ((2^p.q - 1 : Nat) : Int)
def selA (p : Param) : Int := (p.a : Int)
def selT (p : Param) : Int := ((2^81 - 2 * p.t : Nat) : Int)

/-- `|v| + 2^81` in each lane, from `v + 2^81`. -/
def absV (one x : Nat) : Nat :=
  let neg := one - atLeast 162 82 (2^81) one x
  ((x : Int) - 2 * ((x &&& (2^162 - 1) * neg : Nat) : Int) + 2^82 * (neg : Int)).toNat

/-- 1 in the lanes that fail; they must be among the lanes of `exc`. -/
def testV (one x a m th exc : Nat) : Bool :=
  let f := one - (((((x + a) &&& m) + th) >>> 81) &&& (2^81 - 1) * one)
  Nat.beq (f &&& exc) f

/-! Lane by lane. -/

variable {n : Nat}

theorem fits_one' : Fits 162 n (fun _ => 1) (pack 162 (fun _ => 1) n) := fits_one (by decide)

theorem test_sound {xs as qs ts : Nat → Nat} {x a m th : Nat} {l : List Nat}
    (hx : Fits 162 n xs x) (ha : Fits 162 n as a) (hm : Fits 162 n (fun i => 2^(qs i) - 1) m)
    (ht : Fits 162 n (fun i => 2^81 - 2 * ts i) th) (hl : ∀ e ∈ l, e < n) (short : l.length < 2^162)
    (sum : ∀ i < n, xs i + as i < 2^162) (hq : ∀ i < n, qs i ≤ 80) (htt : ∀ i < n, 2 * ts i ≤ 2^81)
    (ok : testV (pack 162 (fun _ => 1) n) x a m th (marks 162 1 l) = true) :
    ∀ i < n, i ∉ l → 2 * ts i ≤ (xs i + as i) % 2^(qs i) := by
  have s1 := hx.add ha sum
  have s2 := s1.and hm (by decide)
  have s3 := s2.add ht (fun i hi => by
    show ((xs i + as i) &&& (2^(qs i) - 1)) + (2^81 - 2 * ts i) < 2^162
    have := hq i hi
    have : (xs i + as i) &&& (2^(qs i) - 1) < 2^80 := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        (Nat.pow_le_pow_right (by decide) this)
    have := htt i hi
    omega)
  have s4 := s3.shift (P := 81) (by decide)
  have mask : (2^81 - 1) * pack 162 (fun _ => 1) n = pack 162 (fun _ => 2^(162-81) - 1) n :=
    (pack_const _).symm
  rw [← mask] at s4
  have bit (i : Nat) (hi : i < n) :
      (((xs i + as i) &&& (2^(qs i) - 1)) + (2^81 - 2 * ts i)) >>> 81 =
      if 2 * ts i ≤ (xs i + as i) % 2^(qs i) then 1 else 0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have h1 := hq i hi
    have h2 := htt i hi
    have r := Nat.lt_of_lt_of_le (Nat.mod_lt (xs i + as i) (Nat.pow_pos (n := qs i) (by decide)))
      (Nat.pow_le_pow_right (show 0 < 2 by decide) h1)
    split
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  have s5 := fits_one'.sub s4 (fun i hi => by
    rw [bit i hi]; split <;> omega)
  have ex : Fits 162 n (fun i => 1 * l.count i) (marks 162 1 l) := by
    refine ⟨marks_eq 1 hl, fun i _ => ?_⟩
    show 1 * l.count i < 2^162
    have := List.count_le_length (a := i) (l := l)
    omega
  have s6 := s5.and ex (by decide)
  unfold testV at ok
  have eq := Nat.eq_of_beq_eq_true ok
  rw [s6.1, s5.1] at eq
  intro i hi nl
  have e := pack_inj s6.2 s5.2 eq hi
  simp only [List.count_eq_zero.mpr nl, Nat.mul_zero, Nat.and_zero, bit i hi] at e
  split at e
  · assumption
  · omega

theorem Fits.congr {y z : Nat → Nat} {p : Nat} (h : Fits 162 n y p) (e : ∀ i < n, y i = z i) :
    Fits 162 n z p :=
  ⟨h.1.trans (pack_congr e), fun i hi => (e i hi) ▸ h.2 i hi⟩

/-- Lanes of 0 and 1: the lanes with 1 are listed. -/
theorem listed_sound {f : Nat → Nat} {x : Nat} {l : List Nat} (h : Fits 162 n f x)
    (hl : ∀ e ∈ l, e < n) (short : l.length < 2^162)
    (ok : Nat.beq (x &&& marks 162 1 l) x = true) : ∀ i < n, i ∉ l → f i = 0 := by
  have ex : Fits 162 n (fun i => 1 * l.count i) (marks 162 1 l) := by
    refine ⟨marks_eq 1 hl, fun i _ => ?_⟩
    show 1 * l.count i < 2^162
    have := List.count_le_length (a := i) (l := l)
    omega
  have s := h.and ex (by decide)
  have eq := Nat.eq_of_beq_eq_true ok
  rw [s.1, h.1] at eq
  intro i hi nl
  have e := pack_inj s.2 h.2 eq hi
  simp only [List.count_eq_zero.mpr nl, Nat.mul_zero, Nat.and_zero] at e
  omega

theorem natAbs_lt {v : Int} (h1 : 0 < v + O) (h2 : v + O < 2^82) : v.natAbs < 2^81 := by
  unfold O at h1 h2
  by_cases s : 0 ≤ v
  · have := Int.natAbs_of_nonneg s; omega
  · have := Int.ofNat_natAbs_of_nonpos (show v ≤ 0 by omega); omega

theorem abs_fits {v : Nat → Int} {x : Nat} (hx : Fits 162 n (fun i => (v i + O).toNat) x)
    (r : ∀ i < n, 0 < v i + O ∧ v i + O < 2^82) :
    Fits 162 n (fun i => (v i).natAbs + 2^81) (absV (pack 162 (fun _ => 1) n) x) := by
  have g := hx.atLeast (t := 82) (a := 2^81)
    (fun i hi => by have := r i hi; unfold O at this ⊢; omega) (by decide) (by decide)
  have ng := fits_one'.sub g (fun i _ => by (try dsimp only); split <;> omega)
  have nm := ng.smul (2^162 - 1) (fun i _ => by (try dsimp only); split <;> omega)
  have xm := hx.and nm (by decide)
  have A := ((hx.ifits.sub (xm.ifits.smul 2)).add (ng.ifits.smul (2^82))).congr
    (g := fun i => (((v i).natAbs + 2^81 : Nat) : Int)) fun i hi => by
      have ri := r i hi
      unfold O at ri ⊢
      try dsimp only
      by_cases s : 0 ≤ v i
      · have c : 2^81 ≤ (v i + 2^81).toNat := by omega
        simp only [c, ↓reduceIte, Nat.sub_self, Nat.mul_zero, Nat.and_zero]
        have := Int.natAbs_of_nonneg s
        omega
      · have c : ¬ 2^81 ≤ (v i + 2^81).toNat := by omega
        simp only [c, ↓reduceIte, Nat.sub_zero, Nat.mul_one]
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
        have := Int.ofNat_natAbs_of_nonpos (show v i ≤ 0 by omega)
        omega
  have f := A.fits (fun i _ => by omega) (fun i hi => by
    have := natAbs_lt (r i hi).1 (r i hi).2
    omega)
  unfold absV
  exact f.congr fun i _ => by omega

/-! The classes. -/

theorem above_fits {a : Nat → Nat} {ax t : Nat} (h : Fits 162 n (fun i => a i + 2^81) ax)
    (ha : ∀ i < n, a i < 2^81) (ht : t ≤ 2^81) :
    Fits 162 n (fun i => if t ≤ a i then 1 else 0) (above (pack 162 (fun _ => 1) n) ax t) := by
  have := h.atLeast (t := 82) (a := 2^81 + t) (fun i hi => by have := ha i hi; omega)
    (by omega) (by decide)
  exact this.congr fun i _ => by
    show (if 2^81 + t ≤ a i + 2^81 then 1 else 0) = if t ≤ a i then 1 else 0
    split <;> split <;> omega

/-- `sumSel` in one lane. -/
def sumLane (sel : Param → Int) : Param → List (Nat × Param) → Nat → Int
  | _, [], _ => 0
  | prev, (t, p) :: rest, a => (sel p - sel prev) * (if t ≤ a then 1 else 0) + sumLane sel p rest a

theorem sumSel_fits (sel : Param → Int) {a : Nat → Nat} {ax : Nat}
    (h : Fits 162 n (fun i => a i + 2^81) ax) (ha : ∀ i < n, a i < 2^81) :
    ∀ (prev : Param) (cls : List (Nat × Param)), (∀ e ∈ cls, e.1 ≤ 2^81) →
    IFits 162 n (fun i => sumLane sel prev cls (a i)) (sumSel sel (pack 162 (fun _ => 1) n) ax prev cls)
  | _, [], _ => by
    show (0 : Int) = ipack 162 (fun _ => 0) n
    have := ipack_mul (w := 162) (n := n) (f := fun _ => 0) 0
    simp only [Int.zero_mul] at this
    exact this.symm
  | prev, (t, p) :: rest, hl => by
    have g := (above_fits h ha (hl (t, p) (by simp))).ifits.smul (sel p - sel prev)
    have r := sumSel_fits sel h ha p rest fun e he => hl e (by simp [he])
    exact (g.add r).congr fun i _ => by simp only [sumLane]; split <;> simp

theorem sumLane_zero (sel : Param → Int) {a : Nat} :
    ∀ (prev : Param) (cls : List (Nat × Param)), (∀ e ∈ cls, a < e.1) → sumLane sel prev cls a = 0
  | _, [], _ => rfl
  | _, (t, p) :: rest, h => by
    have c : ¬ t ≤ a := Nat.not_le.mpr (h (t, p) (by simp))
    rw [sumLane, sumLane_zero sel p rest fun e he => h e (by simp [he])]
    simp [c]

theorem ascending_tail {t : Nat} {p : Param} {rest : List (Nat × Param)}
    (h : ascending ((t, p) :: rest) = true) : ascending rest = true ∧ ∀ e ∈ rest, t < e.1 := by
  induction rest generalizing t p with
  | nil => exact ⟨rfl, by simp⟩
  | cons e rest ih =>
    obtain ⟨u, q⟩ := e
    simp only [ascending, Bool.and_eq_true, Nat.blt_eq] at h
    have := ih h.2
    refine ⟨h.2, fun e he => ?_⟩
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact Nat.lt_trans h.1 (this.2 e he)

theorem sum_class (sel : Param → Int) {a : Nat} :
    ∀ (prev : Param) (cls : List (Nat × Param)), ascending cls = true →
    sel prev + sumLane sel prev cls a = sel (classOf prev cls a)
  | _, [], _ => by simp [sumLane, classOf]
  | prev, (t, p) :: rest, h => by
    have tl := ascending_tail h
    simp only [sumLane, classOf]
    by_cases c : t ≤ a
    · simp only [c, ↓reduceIte]
      rw [← sum_class sel p rest tl.1]
      omega
    · simp only [c, ↓reduceIte]
      rw [sumLane_zero sel p rest fun e he => by have := tl.2 e he; omega]
      omega

theorem selVec_fits (sel : Param → Int) {a : Nat → Nat} {ax : Nat}
    (h : Fits 162 n (fun i => a i + 2^81) ax) (ha : ∀ i < n, a i < 2^81)
    {cls : List (Nat × Param)} (hl : ∀ e ∈ cls, e.1 ≤ 2^81) (asc : ascending cls = true) :
    IFits 162 n (fun i => sel (classOf off cls (a i))) (selVec sel (pack 162 (fun _ => 1) n) ax cls) :=
  ((fits_one'.ifits.smul (sel off)).add (sumSel_fits sel h ha off cls hl)).congr fun i _ => by
    rw [← sum_class sel off cls asc]
    simp

/-- Every class is good for the values between its threshold and the next one. -/
def goodList (good : Nat → Nat → Param → Bool) : List (Nat × Param) → Bool
  | [] => true
  | [(t, p)] => good t (2^82) p
  | (t, p) :: (u, q) :: rest => good t u p && goodList good ((u, q) :: rest)

theorem class_good {good : Nat → Nat → Param → Bool} {a : Nat} (ha : a < 2^82) :
    ∀ (t : Nat) (p : Param) (rest : List (Nat × Param)), ascending ((t, p) :: rest) = true →
    goodList good ((t, p) :: rest) = true → t ≤ a →
    ∃ lo hi, lo ≤ a ∧ a < hi ∧ good lo hi (classOf p rest a) = true
  | t, p, [], _, g, le => ⟨t, 2^82, le, ha, by simpa [goodList, classOf] using g⟩
  | t, p, (u, q) :: rest, asc, g, le => by
    simp only [goodList, Bool.and_eq_true] at g
    have tl := ascending_tail asc
    by_cases c : u ≤ a
    · simp only [classOf, c, ↓reduceIte]
      exact class_good ha u q rest tl.1 g.2 c
    · simp only [classOf, c, ↓reduceIte]
      exact ⟨t, u, le, by omega, g.1⟩

/-! A piece. -/

/-- The cosine or the sine of a piece: the classes, the lanes checked one by one, and the lanes
that fail in each row. -/
structure Side where
  cls : List (Nat × Param)
  unstable : List Nat
  exc : List (Nat × List Nat)

def Side.excAt (sd : Side) (j : Nat) : List Nat := (sd.exc.lookup j).getD []

/-- `n` rows of `2^ws.length` lanes. -/
structure Piece where
  z : Int × Int
  ws : List (Int × Int)
  w : Int × Int
  n : Nat
  cos : Side
  sin : Side

def Side.wellFormed (L : Nat) (good : Nat → Nat → Param → Bool) (sd : Side) : Bool :=
  ascending sd.cls && goodList good sd.cls &&
  sd.cls.all (fun e => Nat.ble e.1 (2^81) && Nat.ble e.2.q 80 && Nat.blt e.2.a (2^81) &&
    Nat.ble (2 * e.2.t) (2^81)) &&
  sd.unstable.all (Nat.blt · L) && Nat.blt sd.unstable.length (2^162) &&
  sd.exc.all (fun e => e.2.all (Nat.blt · L) && Nat.blt e.2.length (2^162))

/-- The lanes below the first threshold are listed. -/
def unstOk (one ax : Nat) (sd : Side) : Bool :=
  match sd.cls with
  | [] => Nat.beq (one &&& marks 162 1 sd.unstable) one
  | (t, _) :: _ => Nat.beq ((one - above one ax t) &&& marks 162 1 sd.unstable) (one - above one ax t)

/-- The test of one row. -/
def rowOk (one ca cm ct sa sm st : Nat) (cos sin : Side) (j c s : Nat) : Bool :=
  testV one c ca cm ct (marks 162 1 (cos.excAt j)) && testV one s sa sm st (marks 162 1 (sin.excAt j))

def pieceOk (good : Nat → Nat → Param → Bool) (p : Piece) : Bool :=
  let b := build p.z p.ws
  let L := 2^p.ws.length
  let axc := absV b.1 b.2.1
  let axs := absV b.1 b.2.2
  p.cos.wellFormed L good && p.sin.wellFormed L good &&
  unstOk b.1 axc p.cos && unstOk b.1 axs p.sin &&
  rowsCheck b.1 p.w (rowOk b.1
      (selVec selA b.1 axc p.cos.cls).toNat (selVec selM b.1 axc p.cos.cls).toNat
      (selVec selT b.1 axc p.cos.cls).toNat
      (selVec selA b.1 axs p.sin.cls).toNat (selVec selM b.1 axs p.sin.cls).toNat
      (selVec selT b.1 axs p.sin.cls).toNat p.cos p.sin)
    p.n 0 b.2.1 b.2.2

theorem classOf_cases (prev : Param) :
    ∀ (cls : List (Nat × Param)) (a : Nat), classOf prev cls a = prev ∨ ∃ e ∈ cls, classOf prev cls a = e.2
  | [], _ => Or.inl rfl
  | (t, p) :: rest, a => by
    simp only [classOf]
    split
    · rcases classOf_cases p rest a with h | ⟨e, he, h⟩
      · exact Or.inr ⟨(t, p), by simp, h⟩
      · exact Or.inr ⟨e, by simp [he], h⟩
    · exact Or.inl rfl

theorem lookup_mem {r : List Nat} {j : Nat} :
    ∀ {l : List (Nat × List Nat)}, l.lookup j = some r → (j, r) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, b) :: es, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      have : j = k := by simpa using e
      subst this
      cases h
      simp
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem excAt_ok {sd : Side} {L : Nat}
    (exs : ∀ e ∈ sd.exc, (∀ x ∈ e.2, x < L) ∧ e.2.length < 2^162) (j : Nat) :
    (∀ x ∈ sd.excAt j, x < L) ∧ (sd.excAt j).length < 2^162 := by
  unfold Side.excAt
  cases h : sd.exc.lookup j with
  | none => simp
  | some r => simpa using exs _ (lookup_mem h)

/-- What the check proves for one lane of one row, from its value `v0` in row 0 and `v` in row `j`. -/
def SideOk (good : Nat → Nat → Param → Bool) (sd : Side) (v0 v : Int) (i j : Nat) : Prop :=
  i ∈ sd.unstable ∨ ∃ lo hi, lo ≤ v0.natAbs ∧ v0.natAbs < hi ∧
    good lo hi (classOf off sd.cls v0.natAbs) = true ∧
    (i ∈ sd.excAt j ∨ (classOf off sd.cls v0.natAbs).pass (v + O).toNat)

theorem side_sound {good : Nat → Nat → Param → Bool} {sd : Side} {L : Nat} {v0 v : Nat → Int}
    {x ax : Nat} (wf : sd.wellFormed L good = true)
    (hx : Fits 162 L (fun i => (v0 i + O).toNat) x) (r0 : ∀ i < L, 0 < v0 i + O ∧ v0 i + O < 2^82)
    (hax : ax = absV (pack 162 (fun _ => 1) L) x)
    (unst : unstOk (pack 162 (fun _ => 1) L) ax sd = true) {i : Nat} (hi : i < L)
    {j : Nat} {c : Nat} (hc : Fits 162 L (fun i => (v i + O).toNat) c) (r : ∀ i < L, 0 < v i + O ∧ v i + O < 2^82)
    (test : testV (pack 162 (fun _ => 1) L) c
      (selVec selA (pack 162 (fun _ => 1) L) ax sd.cls).toNat
      (selVec selM (pack 162 (fun _ => 1) L) ax sd.cls).toNat
      (selVec selT (pack 162 (fun _ => 1) L) ax sd.cls).toNat (marks 162 1 (sd.excAt j)) = true) :
    SideOk good sd (v0 i) (v i) i j := by
  simp only [Side.wellFormed, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.blt_eq] at wf
  obtain ⟨⟨⟨⟨⟨asc, gl⟩, bounds⟩, unl⟩, uns⟩, exs⟩ := wf
  have habs := abs_fits hx r0
  rw [← hax] at habs
  have small : ∀ i < L, (v0 i).natAbs < 2^81 := fun i hi => natAbs_lt (r0 i hi).1 (r0 i hi).2
  have thr : ∀ e ∈ sd.cls, e.1 ≤ 2^81 := fun e he => (bounds e he).1.1.1
  have pb : ∀ k < L, (classOf off sd.cls (v0 k).natAbs).q ≤ 80 ∧
      (classOf off sd.cls (v0 k).natAbs).a < 2^81 ∧ 2 * (classOf off sd.cls (v0 k).natAbs).t ≤ 2^81 :=
    fun k _ => by
      rcases classOf_cases off sd.cls (v0 k).natAbs with h | ⟨e, he, h⟩
      · rw [h]; exact ⟨by decide, by decide, by decide⟩
      · rw [h]; have := bounds e he; exact ⟨this.1.1.2, this.1.2, this.2⟩
  have lane_lt {k : Nat} (h : k ≤ 2^81) : ((k : Nat) : Int) < 2^162 := by omega
  have va := ((selVec_fits selA habs small thr asc).fits (fun _ _ => Int.natCast_nonneg _)
    (fun k hk => lane_lt (Nat.le_of_lt (pb k hk).2.1))).congr
    (z := fun k => (classOf off sd.cls (v0 k).natAbs).a) fun k _ => by simp [selA]
  have vm := ((selVec_fits selM habs small thr asc).fits (fun _ _ => Int.natCast_nonneg _)
    (fun k hk => lane_lt (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (pb k hk).1
      have := Nat.one_le_two_pow (n := (classOf off sd.cls (v0 k).natAbs).q)
      show 2^_ - 1 ≤ 2^81
      omega))).congr
    (z := fun k => 2^(classOf off sd.cls (v0 k).natAbs).q - 1) fun k _ => by simp [selM]
  have vt := ((selVec_fits selT habs small thr asc).fits (fun _ _ => Int.natCast_nonneg _)
    (fun k hk => lane_lt (by show 2^81 - _ ≤ 2^81; omega))).congr
    (z := fun k => 2^81 - 2 * (classOf off sd.cls (v0 k).natAbs).t) fun k _ => by simp [selT]
  have ex := excAt_ok exs j
  have pass := test_sound hc va vm vt ex.1 ex.2
    (fun k hk => by
      have := (r k hk).2
      have := (pb k hk).2.1
      unfold O at *
      omega) (fun k hk => (pb k hk).1) (fun k hk => (pb k hk).2.2) test
  have cases : sd.cls = [] ∨ ∃ t p rest, sd.cls = (t, p) :: rest := by
    cases sd.cls with
    | nil => exact Or.inl rfl
    | cons e rest => exact Or.inr ⟨e.1, e.2, rest, rfl⟩
  rcases cases with hcls | ⟨t, p, rest, hcls⟩
  · simp only [unstOk, hcls] at unst
    have := listed_sound fits_one' unl uns unst
    by_cases nl : i ∈ sd.unstable
    · exact Or.inl nl
    · exact absurd (this i hi nl) (by simp)
  · simp only [unstOk, hcls] at unst
    have ab := above_fits habs small (thr (t, p) (by rw [hcls]; simp))
    have u := fits_one'.sub ab (fun _ _ => by (try dsimp only); split <;> omega)
    have lst := listed_sound u unl uns unst
    have asc' : ascending ((t, p) :: rest) = true := by rw [← hcls]; exact asc
    have gl' : goodList good ((t, p) :: rest) = true := by rw [← hcls]; exact gl
    by_cases iu : i ∈ sd.unstable
    · exact Or.inl iu
    · right
      have le : t ≤ (v0 i).natAbs := by
        have := lst i hi iu
        try dsimp only at this
        split at this <;> omega
      obtain ⟨lo, up, h1, h2, h3⟩ := class_good (good := good) (a := (v0 i).natAbs)
        (by have := small i hi; omega) t p rest asc' gl' le
      have e : classOf off sd.cls (v0 i).natAbs = classOf p rest (v0 i).natAbs := by
        rw [hcls]; simp [classOf, le]
      refine ⟨lo, up, h1, h2, by rw [e]; exact h3, ?_⟩
      by_cases ie : i ∈ sd.excAt j
      · exact Or.inl ie
      · exact Or.inr (pass i hi ie)

/-- The classes of the sweeps. `|2^80 y|` lies within `Δ` of `|v0|`, a lane within `e` of `2^80 y`,
and `D k` bounds the error of the C code when `|y| ≤ 2^-k`, all in units of `2^-80`.
Odd class at level `k = 56 - q`: values in `[2^(79-k), 2^(80-k)]`, tested against the odd multiples
of `2^(55-k)`. Boundary class at `2^(80-k)`, `k = 55 - q`: values in `[2^(79-k), 2^(81-k)]`, tested
against all multiples of `2^(55-k)`. Levels stop at 36, so that a classed value is at least `2^-37`. -/
def goodClass (Δ e : Nat) (D : Nat → Nat) (lo hi : Nat) (p : Param) : Bool :=
  (Nat.ble 20 p.q && Nat.ble p.q 56 && Nat.beq p.a (2^(p.q-1) + p.t) &&
    Nat.blt (D (56 - p.q) + e) p.t && Nat.blt (D (56 - p.q)) (2^(p.q - 2)) &&
    Nat.ble (2^(p.q + 23) + Δ) lo && (Nat.beq p.q 56 || Nat.ble (hi + Δ) (2^(p.q + 24)))) ||
  (Nat.ble 20 p.q && Nat.ble p.q 54 && Nat.beq p.a p.t &&
    Nat.blt (D (54 - p.q) + e) p.t && Nat.blt (D (54 - p.q)) (2^(p.q - 1)) &&
    Nat.ble (2^(p.q + 24) + Δ) lo && Nat.ble (hi + Δ) (2^(p.q + 26)))

/-- A piece that passes: every lane of every row passes its test, is unstable or is listed. -/
theorem piece_sound {good : Nat → Nat → Param → Bool} {p : Piece} (ok : pieceOk good p = true)
    (bs : BuildSafe p.z p.ws)
    (safe : ∀ k < p.n, ∀ i < 2^p.ws.length, Safe (turns p.w k (lane p.z p.ws i)) p.w) :
    ∀ k < p.n, ∀ i < 2^p.ws.length,
      SideOk good p.cos (lane p.z p.ws i).1 (turns p.w k (lane p.z p.ws i)).1 i k ∧
      SideOk good p.sin (lane p.z p.ws i).2 (turns p.w k (lane p.z p.ws i)).2 i k := by
  intro k hk i hi
  have hb := build_holds p.z p.ws bs
  unfold pieceOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨wc, ws⟩, uc⟩, us⟩, rows⟩ := ok
  rw [hb.1] at uc us rows
  have r0 : ∀ i < 2^p.ws.length, InRange (lane p.z p.ws i) := fun i hi => (safe 0 (by omega) i hi).1
  have rk : ∀ i < 2^p.ws.length, InRange (turns p.w k (lane p.z p.ws i)) :=
    fun i hi => (safe k hk i hi).1
  obtain ⟨c', s', hh, chk⟩ := rows_sound p.n 0 (lane p.z p.ws) _ _ hb.2
    (fun k hk i hi => safe k (by omega) i hi) rows k hk
  simp only [rowOk, Bool.and_eq_true, Nat.zero_add] at chk
  exact ⟨side_sound (v0 := fun i => (lane p.z p.ws i).1) (v := fun i => (turns p.w k (lane p.z p.ws i)).1)
      wc hb.2.1 (fun i hi => ⟨(r0 i hi).1, (r0 i hi).2.1⟩) rfl uc hi hh.1
      (fun i hi => ⟨(rk i hi).1, (rk i hi).2.1⟩) chk.1,
    side_sound (v0 := fun i => (lane p.z p.ws i).2) (v := fun i => (turns p.w k (lane p.z p.ws i)).2)
      ws hb.2.2 (fun i hi => ⟨(r0 i hi).2.2.1, (r0 i hi).2.2.2⟩) rfl us hi hh.2
      (fun i hi => ⟨(rk i hi).2.2.1, (rk i hi).2.2.2⟩) chk.2⟩

end AsIf.Trig
