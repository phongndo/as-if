import AsIf.Float.Sweep
import AsIf.MathCore.Eval
import AsIf.MathCore.Compare
import AsIf.MathCore.Source

/-!
Tools for the algebraic functions of the math core. The first part is a sweep that computes a
new cubic for every block of inputs, instead of moving one long polynomial.
-/

namespace AsIf.Alg
open Packed Sweep

/-! A sweep over blocks of consecutive integers. -/

/-- `coef X g f` passes the residues of a cubic for the block that starts at `X` to `f`, and a
number that helps with the next block. `l` lists the inputs about which nothing is claimed. -/
noncomputable def blocks (s0 s1 s2 s3 lo hi top w B H P : Nat)
    (coef : Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool) (n : Nat) :
    Nat → Nat → List Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → Bool) (fun _ _ _ => true) (fun _ ih X g l =>
    forceNat (Nat.add X B) fun Y => coef X g fun a b c d g =>
    match l with
    | [] => cond (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add
        (Nat.mul (Nat.add a P) s0) (Nat.mul b s1)) (Nat.mul c s2)) (Nat.mul d s3)) lo) hi) top) top)
        (ih Y g []) false
    | e::r => cond (Nat.blt e Y)
      (lanes ⟨s0, s1, s2, s3, lo, hi, top⟩ w B 1 H P [a, b, c, d]
          (((e::r).takeWhile (Nat.blt · Y)).map (· - X)) &&
        ((e::r).takeWhile (Nat.blt · Y)).all (Nat.ble X) &&
        forceHead ((e::r).dropWhile (Nat.blt · Y)) (ih Y g))
      (cond (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add
        (Nat.mul (Nat.add a P) s0) (Nat.mul b s1)) (Nat.mul c s2)) (Nat.mul d s3)) lo) hi) top) top)
        (ih Y g (e::r)) false)) n

/-- The value of a cubic. -/
def cubicAt (c0 c1 c2 c3 : Int) (i : Nat) : Int := c0 + c1*i + c2*(i*i) + c3*(i*i*i)

theorem lanes_nil (s0 s1 s2 s3 lo hi top w B H P a b c d : Nat) :
    lanes ⟨s0, s1, s2, s3, lo, hi, top⟩ w B 1 H P [a, b, c, d] [] =
      Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add
        (Nat.mul (Nat.add a P) s0) (Nat.mul b s1)) (Nat.mul c s2)) (Nat.mul d s3)) lo) hi) top) top := by
  have one (n : Nat) : Nat.div n 1 = n := Nat.div_one n
  have zero (n : Nat) : Nat.add n 0 = n := rfl
  simp only [lanes, marks, one, zero, List.all_nil, List.length_nil, Nat.ble, Bool.true_and]

theorem takeWhile_none {e Y : Nat} {r : List Nat} (h : Nat.blt e Y = false) :
    (e::r).takeWhile (Nat.blt · Y) = [] ∧ (e::r).dropWhile (Nat.blt · Y) = e::r := by
  simp [h]

private theorem blocks_step (s0 s1 s2 s3 lo hi top w B H P : Nat)
    (coef : Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool) (n X g : Nat) (l : List Nat) :
    blocks s0 s1 s2 s3 lo hi top w B H P coef (n+1) X g l =
    forceNat (X+B) fun Y => coef X g fun a b c d g =>
    match l with
    | [] => cond (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add
        (Nat.mul (Nat.add a P) s0) (Nat.mul b s1)) (Nat.mul c s2)) (Nat.mul d s3)) lo) hi) top) top)
        (blocks s0 s1 s2 s3 lo hi top w B H P coef n Y g []) false
    | e::r => cond (Nat.blt e Y)
      (lanes ⟨s0, s1, s2, s3, lo, hi, top⟩ w B 1 H P [a, b, c, d]
          (((e::r).takeWhile (Nat.blt · Y)).map (· - X)) &&
        ((e::r).takeWhile (Nat.blt · Y)).all (Nat.ble X) &&
        forceHead ((e::r).dropWhile (Nat.blt · Y)) (blocks s0 s1 s2 s3 lo hi top w B H P coef n Y g))
      (cond (Nat.beq (Nat.land (Nat.add (Nat.land (Nat.add (Nat.add (Nat.add
        (Nat.mul (Nat.add a P) s0) (Nat.mul b s1)) (Nat.mul c s2)) (Nat.mul d s3)) lo) hi) top) top)
        (blocks s0 s1 s2 s3 lo hi top w B H P coef n Y g (e::r)) false) := rfl

/-- The two short cuts for a block without a listed input change nothing. -/
theorem blocks_succ (s0 s1 s2 s3 lo hi top w B H P : Nat)
    (coef : Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool) (n X g : Nat) (l : List Nat) :
    blocks s0 s1 s2 s3 lo hi top w B H P coef (n+1) X g l = coef X g fun a b c d g =>
      lanes ⟨s0, s1, s2, s3, lo, hi, top⟩ w B 1 H P [a, b, c, d]
          ((l.takeWhile (Nat.blt · (X+B))).map (· - X)) &&
        (l.takeWhile (Nat.blt · (X+B))).all (Nat.ble X) &&
        blocks s0 s1 s2 s3 lo hi top w B H P coef n (X+B) g (l.dropWhile (Nat.blt · (X+B))) := by
  rw [blocks_step, forceNat_eq]
  congr 1
  funext a b c d g
  cases l with
  | nil =>
    simp only [List.takeWhile_nil, List.map_nil, List.all_nil, List.dropWhile_nil, Bool.and_true,
      lanes_nil]
    exact Bool.cond_false_right _ _
  | cons e r =>
    cases h : Nat.blt e (X+B) with
    | true => simp only [h, Bool.cond_true, forceHead_eq]
    | false =>
      obtain ⟨t, u⟩ := takeWhile_none (r := r) h
      simp only [h, Bool.cond_false, t, u, List.map_nil, List.all_nil, Bool.and_true, lanes_nil]
      exact Bool.cond_false_right _ _

variable {s : Table} {w B t G D : Nat} {l : List Nat}
  {coef : Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool}
  {Good : Nat → Int → Int → Int → Int → Prop}

theorem blocks_sound (hs : s.Of w B t G) (ok : fits w B t G = true) (room : D + 1 + powers B ≤ G)
    (spec : ∀ X g f, coef X g f = true → ∃ c0 c1 c2 c3 g', Good X c0 c1 c2 c3 ∧
      f (residue (2^(t+1)) c0) (residue (2^(t+1)) c1) (residue (2^(t+1)) c2) (residue (2^(t+1)) c3)
        g' = true) {n X g : Nat}
    (h : blocks s.s0 s.s1 s.s2 s.s3 s.lo s.hi s.top w B (2^t) (2^t+G) coef n X g l = true)
    {m : Nat} (lo : X ≤ m) (hi : m < X + n*B) (hl : m ∉ l) :
    ∃ Z c0 c1 c2 c3, X ≤ Z ∧ Z ≤ m ∧ m < Z+B ∧ Good Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^t).natAbs := by
  induction n generalizing X g l with
  | zero => omega
  | succ n ih =>
    rw [blocks_succ] at h
    obtain ⟨c0, c1, c2, c3, g', good, h⟩ := spec _ _ _ h
    simp only [Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨h, above⟩, more⟩ := h
    by_cases here : m < X + B
    · refine ⟨X, c0, c1, c2, c3, Nat.le_refl _, lo, here, good, fun z hz => ?_⟩
      have pos : 0 < 2^(t+1) := Nat.pow_pos (by decide)
      have small (c : Int) : residue (2^(t+1)) c/1 < 2^(t+1) := by
        rw [Nat.div_one]
        have := residue_cast pos c
        have := Int.emod_lt_of_pos c (show (0:Int) < (2^(t+1) : Nat) by exact_mod_cast pos)
        omega
      have g := lanes_sound hs ok (small c0) (small c1) (small c2) (small c3) h
        (i := m - X) (by omega) (by
          intro mem
          obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
          have := above y hy
          exact hl (by rw [show m = y by omega]; exact (List.takeWhile_sublist _).subset hy))
      simp only [fits, Bool.and_eq_true, Nat.ble_eq] at ok
      have := apart (v := 0) (R := 0) (D := D) (y := cubicAt c0 c1 c2 c3 (m-X)) (i := m-X)
        (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) (B := B) (t := t) (G := G) (by omega)
        (by rw [Nat.pow_zero, Nat.div_one]; exact room) ok.2
        (by unfold cubicAt; omega) (by rw [Nat.zero_add]) (by rw [Nat.zero_add])
        (by rw [Nat.zero_add]) (by rw [Nat.zero_add]) (by rw [Nat.pow_zero]; exact g) hz
      rwa [Nat.zero_add] at this
    · rw [Nat.succ_mul] at hi
      obtain ⟨Z, c0, c1, c2, c3, a, b, c, d⟩ := ih (l := l.dropWhile (Nat.blt · (X+B))) more
        (by omega) (by omega) fun mem => hl ((List.dropWhile_sublist _).subset mem)
      exact ⟨Z, c0, c1, c2, c3, by omega, b, c, d⟩

/-- Sweep `n` blocks of `2^k` integers from `X`. Distances from odd multiples of `2^t` must be at
least `D`. The powers of the lane number are supplied, because they serve many sweeps. -/
noncomputable def sweep (s : Moments) (w k t D : Nat)
    (coef : Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool)
    (n X g : Nat) (l : List Nat) : Bool :=
  forceNat (2^k) fun B => forceNat (2^t) fun H => forceNat (2^(t+1)) fun N =>
  forceNat (D + 1 + powers B) fun G =>
  forceNat ((N-1)*s.s0) fun lo => forceNat ((N-2*G)*s.s0) fun hi => forceNat (N*s.s0) fun top =>
  forceNat (H+G) fun P =>
  forceNat s.s0 fun s0 => forceNat s.s1 fun s1 => forceNat s.s2 fun s2 => forceNat s.s3 fun s3 =>
  fits w B t G && blocks s0 s1 s2 s3 lo hi top w B H P (coef N) n X g l

theorem sweep_sound {s : Moments} {k : Nat} (hs : s.Of w (2^k))
    {coef : Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Bool) → Bool}
    (spec : ∀ X g f, coef (2^(t+1)) X g f = true → ∃ c0 c1 c2 c3 g', Good X c0 c1 c2 c3 ∧
      f (residue (2^(t+1)) c0) (residue (2^(t+1)) c1) (residue (2^(t+1)) c2) (residue (2^(t+1)) c3)
        g' = true) {n X g : Nat} (h : sweep s w k t D coef n X g l = true)
    {m : Nat} (lo : X ≤ m) (hi : m < X + n*2^k) (hl : m ∉ l) :
    ∃ Z c0 c1 c2 c3, X ≤ Z ∧ Z ≤ m ∧ m < Z+2^k ∧ Good Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^t).natAbs := by
  simp only [sweep, forceNat_eq, Bool.and_eq_true] at h
  exact blocks_sound (s := ⟨s.s0, s.s1, s.s2, s.s3, _, _, _⟩) ⟨hs, rfl, rfl, rfl⟩ h.1
    (Nat.le_refl _) spec h.2 lo hi hl

/-! Quotients and square roots in the kernel. A candidate is found quickly and then checked against
its two midpoints. Nothing has to be proved about how it was found. -/

open Grid Fused EFT EFT.Lane MathCore

/-- `z` is above the midpoint of the codes `i` and `i+1`, in units of `1/d`, or at it for odd `i`. -/
def above (d i z : Nat) : Bool :=
  let s := d*(value F.n i + value F.n (i+1))
  Nat.blt s (2*z) || (Nat.beq s (2*z) && Nat.beq (i%2) 1)

theorem above_iff (d i z : Nat) :
    above d i z = true ↔ Above (d*value F.n i) (d*value F.n (i+1)) i z := by
  simp only [above, Above, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.mul_add]

/-- `round F d z`, from a candidate. `I` is the code of infinity. A large literal next to an open
term makes the kernel count, so the lemmas leave it a variable. -/
noncomputable def roundBy (I d z k : Nat) : Nat :=
  cond (Nat.blt k I && (Nat.beq k 0 || above d (k-1) z) && !above d k z) k (round F d z)

theorem roundBy_eq {I d : Nat} (hI : I = F.inf) (hd : 0 < d) (z k : Nat) :
    roundBy I d z k = round F d z := by
  unfold roundBy
  by_cases h : (Nat.blt k I && (Nat.beq k 0 || above d (k-1) z) && !above d k z) = true
  · rw [h, Bool.cond_true]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, hI,
      Bool.not_eq_true', above_iff] at h
    obtain ⟨⟨fin, lo⟩, hi⟩ := h
    refine (round_eq_of_bracket F hd fin ?_ ?_).symm
    · rcases lo with z | lo
      · exact .inl z
      · by_cases z : k = 0
        · exact .inl z
        · rw [show k-1+1 = k by omega] at lo; exact .inr lo
    · rw [← above_iff, hi]; exact Bool.false_ne_true
  · rw [Bool.eq_false_iff.mpr h, Bool.cond_false]

/-- The code nearest to `z/d`. -/
noncomputable def quotientCode (d z : Nat) : Nat :=
  forceNat (Nat.sub (length (Nat.div z d)) 23) fun t =>
  forceNat (Nat.mul d (Nat.pow 2 t)) fun e => forceNat (Nat.div z e) fun m =>
  forceNat (Nat.mul 2 (Nat.mod z e)) fun r =>
  Nat.add (cond (Nat.blt e r || (Nat.beq r e && Nat.beq (Nat.mod m 2) 1)) (Nat.succ m) m)
    (Nat.mul t 8388608)

/-- The words for which `divFast` uses the definition: not finite, or a zero divisor. -/
def odd (I m n : Nat) : Bool := Nat.ble I m || Nat.ble I n || Nat.beq n 0

noncomputable def divBy (I : Nat) (a b : W) : W :=
  forceNat (a.toNat % F.sign) fun m => forceNat (b.toNat % F.sign) fun n =>
  forceNat (value F.n n) fun d => forceNat (value F.n m * 2^F.q) fun z =>
  forceNat (quotientCode d z) fun k =>
  cond (odd I m n) (fdiv a b)
    (BitVec.ofNat 32 (F.pack (decide (F.sign ≤ a.toNat) ^^ decide (F.sign ≤ b.toNat)) (roundBy I d z k)))

theorem divBy_eq {I : Nat} (hI : I = F.inf) (a b : W) : divBy I a b = fdiv a b := by
  simp only [divBy, forceNat_eq]
  by_cases h : odd I (a.toNat % F.sign) (b.toNat % F.sign) = true
  · rw [h, Bool.cond_true]
  · rw [Bool.eq_false_iff.mpr h, Bool.cond_false]
    unfold odd at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq, hI] at h
    have pos : 0 < value F.n (b.toNat % F.sign) := by
      simpa [value] using increasing (n := F.n) (by decide) (show 0 < b.toNat % F.sign by omega)
    rw [roundBy_eq hI pos]
    unfold fdiv Real32.div Division.divide
    dsimp only
    generalize F.inf = I at *
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

noncomputable def divFast (a b : W) : W := divBy 2139095040 a b
theorem divFast_eq (a b : W) : divFast a b = fdiv a b := divBy_eq F_inf.symm a b

/-- The integer square root of a number below `2^48`, for numbers of 47 or 48 bits. -/
noncomputable def newton (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => forceNat (Nat.div (Nat.add x (Nat.div n x)) 2) fun x => newton n k x

/-- The code nearest to `sqrt rad`, or one below it. -/
noncomputable def rootCode (rad : Nat) : Nat :=
  forceNat (Nat.sub (Nat.div (length rad) 2) 23) fun s =>
  forceNat (newton (Nat.div rad (Nat.pow 2 (Nat.mul 2 s))) 6 12582912) fun m =>
  Nat.add m (Nat.mul s 8388608)

/-- Is `i` below the root? -/
noncomputable def under (rad i : Nat) : Bool := Nat.blt (value F.n i * value F.n (i+1)) rad

noncomputable def rootBy (L m : Nat) : Nat :=
  forceNat (radicand F.n F.q m) fun rad => forceNat (rootCode rad) fun k =>
  forceNat (cond (under rad k) (Nat.succ k) (cond (under rad (Nat.pred k)) k (Nat.pred k))) fun k =>
  cond (Nat.blt 0 k && Nat.blt k L && !under rad k && under rad (k-1)) k (root F.n F.q m F.last)

theorem rootBy_eq {L m : Nat} (hm : m ≤ F.last) :
    rootBy L m = root F.n F.q m F.last := by
  simp only [rootBy, forceNat_eq]
  generalize (cond (under _ _) _ _ : Nat) = k
  by_cases h : (Nat.blt 0 k && Nat.blt k L && !under (radicand F.n F.q m) k &&
      under (radicand F.n F.q m) (k-1)) = true
  · rw [h, Bool.cond_true]
    unfold under at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, Nat.blt_eq,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨k0, kl⟩, hi⟩, lo⟩ := h
    have two : 2 ≤ F.n := by decide
    have r := (root_correct (n := F.n) (q := F.q) (x := m) (last := F.last) two hm F.one).2
    have cut := (root_iff two).mp r
    generalize root F.n F.q m F.last = j at *
    have a := (cut (k-1)).mpr lo
    have b := mt (cut k).mp hi
    omega
  · rw [Bool.eq_false_iff.mpr h, Bool.cond_false]

noncomputable def sqrtBy (I L : Nat) (a : W) : W :=
  cond (Nat.blt 0 a.toNat && Nat.blt a.toNat I) (BitVec.ofNat 32 (rootBy L a.toNat)) (sqrtf a)

/-- The square root of a positive finite word. -/
theorem sqrtf_pos {a : W} (pos : 0 < a.toNat) (fin : a.toNat < F.inf) :
    sqrtf a = BitVec.ofNat 32 (root F.n F.q a.toNat F.last) := by
  have : a.toNat < F.sign := Nat.lt_trans fin F.room
  unfold sqrtf IEEE754.fsqrt
  dsimp only
  rw [Nat.mod_eq_of_lt this]
  generalize F.inf = I at *
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by rw [decide_eq_true_eq]; omega), ite_eq_right (by omega)]

theorem sqrtBy_eq {I L : Nat} (hI : I = F.inf) (a : W) :
    sqrtBy I L a = sqrtf a := by
  unfold sqrtBy
  by_cases h : (Nat.blt 0 a.toNat && Nat.blt a.toNat I) = true
  · rw [h, Bool.cond_true]
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, hI] at h
    rw [rootBy_eq (by have := F.endpoint; omega), sqrtf_pos h.1 h.2]
  · rw [Bool.eq_false_iff.mpr h, Bool.cond_false]

noncomputable def sqrtFast (a : W) : W := sqrtBy 2139095040 2139095039 a
theorem sqrtFast_eq (a : W) : sqrtFast a = sqrtf a := sqrtBy_eq F_inf.symm a

/-! The operations on pairs, each word evaluated once. -/

variable {α : Type}

noncomputable def addF (a b : W) (k : W → α) : α := forceWord (addFast a b) k
noncomputable def subF (a b : W) (k : W → α) : α := forceWord (addFast a (EFT.Lane.neg b)) k
noncomputable def mulF (a b : W) (k : W → α) : α := forceWord (mulFast a b) k
noncomputable def fmaF (a b c : W) (k : W → α) : α := forceWord (fusedFast a b c) k
noncomputable def negF (a : W) (k : W → α) : α := forceWord (fneg a) k
noncomputable def divF (a b : W) (k : W → α) : α := forceWord (divFast a b) k
noncomputable def sqrtF (a : W) (k : W → α) : α := forceWord (sqrtFast a) k

theorem addF_eq (a b : W) (k : W → α) : addF a b k = k (fadd a b) := by
  unfold addF; rw [forceWord_eq, addFast_eq]; rfl
theorem subF_eq (a b : W) (k : W → α) : subF a b k = k (fsub a b) := by
  unfold subF; rw [forceWord_eq, addFast_eq]; rfl
theorem mulF_eq (a b : W) (k : W → α) : mulF a b k = k (fmul a b) := by
  unfold mulF; rw [forceWord_eq, mulFast_eq]; rfl
theorem fmaF_eq (a b c : W) (k : W → α) : fmaF a b c k = k (fmaf a b c) := by
  unfold fmaF; rw [forceWord_eq, fusedFast_eq]; rfl
theorem negF_eq (a : W) (k : W → α) : negF a k = k (fneg a) := by
  unfold negF; rw [forceWord_eq]
theorem divF_eq (a b : W) (k : W → α) : divF a b k = k (fdiv a b) := by
  unfold divF; rw [forceWord_eq, divFast_eq]
theorem sqrtF_eq (a : W) (k : W → α) : sqrtF a k = k (sqrtf a) := by
  unfold sqrtF; rw [forceWord_eq, sqrtFast_eq]

noncomputable def fastSumF (a b : W) (k : DF → α) : α :=
  addF a b fun s => subF s a fun z => subF b z fun e => k ⟨s, e⟩
noncomputable def twoSumF (a b : W) (k : DF → α) : α :=
  addF a b fun s => subF s a fun v => subF s v fun p => subF a p fun x => subF b v fun y =>
  addF x y fun e => k ⟨s, e⟩
noncomputable def twoProdF (a b : W) (k : DF → α) : α :=
  mulF a b fun p => negF p fun q => fmaF a b q fun e => k ⟨p, e⟩
noncomputable def dfAddF (a b : DF) (k : DF → α) : α :=
  twoSumF a.hi b.hi fun s => twoSumF a.lo b.lo fun t => addF s.lo t.hi fun l =>
  fastSumF s.hi l fun s => addF s.lo t.lo fun l => fastSumF s.hi l k
noncomputable def dfAddWordF (a : DF) (b : W) (k : DF → α) : α :=
  twoSumF a.hi b fun s => addF s.lo a.lo fun l => fastSumF s.hi l k
noncomputable def dfMulF (a b : DF) (k : DF → α) : α :=
  twoProdF a.hi b.hi fun p => fmaF a.lo b.hi p.lo fun l => fmaF a.hi b.lo l fun l => fastSumF p.hi l k
noncomputable def dfMulWordF (a : DF) (b : W) (k : DF → α) : α :=
  twoProdF a.hi b fun p => fmaF a.lo b p.lo fun l => fastSumF p.hi l k
noncomputable def dfNegF (a : DF) (k : DF → α) : α := negF a.hi fun h => negF a.lo fun l => k ⟨h, l⟩
noncomputable def dfDivF (a b : DF) (k : DF → α) : α :=
  divF a.hi b.hi fun q1 => dfMulWordF b q1 fun p1 => dfNegF p1 fun p1 => dfAddF a p1 fun r1 =>
  divF r1.hi b.hi fun q2 => dfMulWordF b q2 fun p2 => dfNegF p2 fun p2 => dfAddF r1 p2 fun r2 =>
  divF r2.hi b.hi fun q3 => fastSumF q1 q2 fun s => dfAddWordF s q3 k
noncomputable def dfSqrtF (z : DF) (k : DF → α) : α :=
  sqrtF z.hi fun h => negF h fun m => fmaF m h z.hi fun r => addF r z.lo fun r =>
  mulF 0x40000000#32 h fun d => divF r d fun l => twoSumF h l k

theorem fastSumF_eq (a b : W) (k : DF → α) : fastSumF a b k = k (asif_df_fast2sum a b) := by
  simp only [fastSumF, addF_eq, subF_eq]; rfl
theorem twoSumF_eq (a b : W) (k : DF → α) : twoSumF a b k = k (asif_df_2sum a b) := by
  simp only [twoSumF, addF_eq, subF_eq]; rfl
theorem twoProdF_eq (a b : W) (k : DF → α) : twoProdF a b k = k (asif_df_2prod a b) := by
  simp only [twoProdF, mulF_eq, negF_eq, fmaF_eq]; rfl
theorem dfAddF_eq (a b : DF) (k : DF → α) : dfAddF a b k = k (asif_df_add a b) := by
  simp only [dfAddF, twoSumF_eq, addF_eq, fastSumF_eq]; rfl
theorem dfAddWordF_eq (a : DF) (b : W) (k : DF → α) : dfAddWordF a b k = k (asif_df_add_f a b) := by
  simp only [dfAddWordF, twoSumF_eq, addF_eq, fastSumF_eq]; rfl
theorem dfMulF_eq (a b : DF) (k : DF → α) : dfMulF a b k = k (asif_df_mul a b) := by
  simp only [dfMulF, twoProdF_eq, fmaF_eq, fastSumF_eq]; rfl
theorem dfMulWordF_eq (a : DF) (b : W) (k : DF → α) : dfMulWordF a b k = k (asif_df_mul_f a b) := by
  simp only [dfMulWordF, twoProdF_eq, fmaF_eq, fastSumF_eq]; rfl
theorem dfNegF_eq (a : DF) (k : DF → α) : dfNegF a k = k ⟨fneg a.hi, fneg a.lo⟩ := by
  simp only [dfNegF, negF_eq]
theorem dfDivF_eq (a b : DF) (k : DF → α) : dfDivF a b k = k (asif_df_div a b) := by
  simp only [dfDivF, divF_eq, dfMulWordF_eq, dfNegF_eq, dfAddF_eq, fastSumF_eq, dfAddWordF_eq]; rfl
theorem dfSqrtF_eq (z : DF) (k : DF → α) : dfSqrtF z k = k (asif_sqrt_df2 z) := by
  simp only [dfSqrtF, sqrtF_eq, negF_eq, fmaF_eq, addF_eq, mulF_eq, divF_eq, twoSumF_eq]; rfl

/-! What the operations on pairs return, as integers in units of `2^-149`. -/

/-- `r.hi + r.lo` is exactly `x`, and `r.hi` is `x` rounded. -/
structure Pair (x : Int) (r : DF) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  sum : val r.hi + val r.lo = x
  near : RN F x (val r.hi)

variable {a b c x h l : W} {r : DF}

/-- The rounding error is at most `2^-24` of the result, also below the normal range. -/
theorem rn_error {x s : Int} (h : RN F x s) : 2^24 * (x-s).natAbs ≤ s.natAbs := by
  have e := h.error
  have m := h.mag
  generalize round F 1 x.natAbs = i at *
  rcases Real32.spacing_le i with one | le
  · rw [one] at e; omega
  · omega

theorem Pair.small {x : Int} (p : Pair x r) : 2^24 * (val r.lo).natAbs ≤ (val r.hi).natAbs := by
  have := rn_error p.near
  have := p.sum
  omega

theorem fadd_rn (ha : finite a) (hb : finite b) (hs : finite (fadd a b)) :
    RN F (val a + val b) (val (fadd a b)) := (add_result ha hb).spec hs

theorem fsub_rn (ha : finite a) (hb : finite b) (hs : finite (fsub a b)) :
    RN F (val a - val b) (val (fsub a b)) := (sub_result ha hb).spec hs

theorem fadd_exact (ha : finite a) (hb : finite b) (fit : Fits F (val a + val b)) :
    finite (fadd a b) ∧ val (fadd a b) = val a + val b := (add_result ha hb).exact fit

theorem fsub_exact (ha : finite a) (hb : finite b) (fit : Fits F (val a - val b)) :
    finite (fsub a b) ∧ val (fsub a b) = val a - val b := (sub_result ha hb).exact fit

set_option exponentiation.threshold 600 in
/-- Numbers up to `2^127` do not overflow. -/
theorem no_overflow_small {x : Int} (h : x.natAbs ≤ 2^276) : ¬Overflow F x := by
  have top : value F.n (254*2^23) = 2^276 := by decide +kernel
  have := round_mono F (d := 1) (e := 1) (a := x.natAbs) (b := value F.n (254*2^23)) (by decide)
    (by decide) (by rw [top]; omega)
  have e := round_exact F (d := 1) (by decide) (show 254*2^23 ≤ F.inf by decide)
  rw [Nat.one_mul] at e
  rw [e] at this
  unfold Overflow
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt this (by decide))

theorem fadd_finite (ha : finite a) (hb : finite b) (h : (val a + val b).natAbs ≤ 2^276) :
    finite (fadd a b) := (add_result ha hb).iff.mpr (no_overflow_small h)

set_option exponentiation.threshold 600 in
theorem fused_close (ha : finite a) (hb : finite b) (hc : finite c)
    (h : (val a * val b + val c * (Product.scale F : Int)).natAbs ≤ 2^425) : finite (fmaf a b c) ∧
      Product.Rounded F (val a * val b + val c * (Product.scale F : Int)) (val (fmaf a b c)) := by
  have r := fused_result ha hb hc
  have top : value F.n (254*2^23) = 2^276 := by decide +kernel
  have m := round_mono F (b := Product.scale F * value F.n (254*2^23)) (Product.positive F) (Product.positive F)
    (Nat.mul_le_mul_left (Product.scale F) (by rw [top]; exact h))
  rw [round_exact F (Product.positive F) (by decide)] at m
  have fin := r.iff.mpr (Nat.lt_of_le_of_lt m (by decide))
  exact ⟨fin, r.spec fin⟩

/-- `TwoSum` without overflow. -/
theorem pair_2sum (ha : finite a) (hb : finite b) (hs : finite (fadd a b))
    (hv : finite (fsub (fadd a b) a)) : Pair (val a + val b) (asif_df_2sum a b) := by
  have safe : ¬excepted a b := fun bad => ((exceptional_iff ha hb).mpr bad).2 hv
  have c := (sum_error ha hb hs safe).2.2.2.2
  exact ⟨c.sum, c.error, c.exact, c.rounded⟩

/-- `FastTwoSum` for ordered operands, or after a complete cancellation. -/
theorem pair_fast (ha : finite a) (hb : finite b) (hs : finite (fadd a b))
    (order : (val b).natAbs ≤ (val a).natAbs ∨ val a = 0) :
    Pair (val a + val b) (asif_df_fast2sum a b) := by
  rcases order with order | zero
  · have c := (ordered ha hb hs order).2
    exact ⟨c.sum, c.error, c.exact, c.rounded⟩
  · have e1 := fadd_exact ha hb (by rw [zero, Int.zero_add]; exact fits hb)
    have e2 := fsub_exact e1.1 ha (by rw [e1.2, zero]; simpa using fits hb)
    have e3 := fsub_exact hb e2.1 (by rw [e2.2, e1.2, zero]; simpa using Fits.zero F)
    refine ⟨e1.1, e3.1, ?_, fadd_rn ha hb hs⟩
    change val (fadd a b) + val (fsub b (fsub (fadd a b) a)) = _
    omega

/-- Subtracting nearby numbers is exact. The difference is 0 or at least as large as the low
part that belongs to `h`, because both numbers are multiples of half the spacing at `h`. -/
theorem cancel (hx : finite x) (p : Pair (val h + val l) ⟨h, l⟩)
    (sign : (0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0))
    (r1 : (val h).natAbs ≤ 2*(val x).natAbs) (r2 : (val x).natAbs ≤ 2*(val h).natAbs) :
    finite (fsub x h) ∧ val (fsub x h) = val x - val h ∧
      ((val l).natAbs ≤ (val x - val h).natAbs ∨ val x - val h = 0) := by
  have hh : finite h := p.hi
  have fx := fits hx
  have fh := fits hh
  have fit : Fits F (val x - val h) := by
    obtain ⟨i, hi, ei⟩ := fx
    obtain ⟨j, hj, ej⟩ := fh
    obtain ⟨k, hk, ek⟩ := sterbenz F hi hj (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    rw [ek]; unfold distance; omega
  have e := fsub_exact hx hh fit
  refine ⟨e.1, e.2, ?_⟩
  have near : RN F (val h + val l) (val h) := p.near
  have err := near.error
  have mag := near.mag
  generalize round F 1 (val h + val l).natAbs = i at *
  by_cases low : i/2^23 ≤ 1
  · have one : spacing F.n i = 1 := by
      unfold spacing; rw [F_n, show i/2^23 - 1 = 0 by omega]
    rw [one] at err
    left; omega
  · -- The code one binade below `h`.
    have half : 2*value F.n (i-2^23) = value F.n i ∧ 2*spacing F.n (i-2^23) = spacing F.n i := by
      have s : 2*spacing F.n (i-2^23) = spacing F.n i := by
        unfold spacing
        rw [F_n, ← Nat.pow_succ']
        exact congrArg (2^·) (by omega)
      refine ⟨?_, s⟩
      rw [value_fields (by omega), value_fields (by omega),
        show (i-2^23) % 2^23 = i % 2^23 by omega, Nat.mul_left_comm]
      rw [← Nat.pow_succ']
      exact congrArg (fun e => (2^23 + i % 2^23) * 2^e)
        (show ((i-2^23)/2^23 - 1).succ = i/2^23 - 1 by omega)
    have dvd := Int.dvd_sub (fx.multiple (i := i-2^23) (by omega))
      (fh.multiple (i := i-2^23) (by omega))
    by_cases z : val x - val h = 0
    · exact .inr z
    · have := Int.natAbs_dvd_natAbs.mpr dvd
      rw [Int.natAbs_natCast] at this
      have := Nat.le_of_dvd (by omega) this
      left; omega

/-- The sum of a word and the negative of a nearby pair is exact. -/
theorem add_cancel {z : W} (hx : finite x) (big : (val x).natAbs ≤ 2^246)
    (hz : finite z) (z0 : val z = 0)
    (p : Pair (val h + val l) ⟨h, l⟩)
    (sign : (0 ≤ val x ∧ 0 ≤ val h) ∨ (val x ≤ 0 ∧ val h ≤ 0))
    (r1 : (val h).natAbs ≤ 2*(val x).natAbs) (r2 : (val x).natAbs ≤ 2*(val h).natAbs) :
    Pair (val x - val h - val l) (asif_df_add ⟨x, z⟩ ⟨fneg h, fneg l⟩) := by
  have hh : finite h := p.hi
  have hl : finite l := p.lo
  obtain ⟨fd, ed, gap⟩ := cancel hx p sign r1 r2
  have nh : finite (fneg h) := finite_neg hh
  have nl : finite (fneg l) := finite_neg hl
  have vh : val (fneg h) = -val h := neg_val h
  have vl : val (fneg l) = -val l := neg_val l
  -- The high parts cancel without an error.
  have sum : finite (fadd x (fneg h)) ∧ val (fadd x (fneg h)) = val x - val h := ⟨fd, ed⟩
  have back : finite (fsub (fadd x (fneg h)) x) := (fsub_exact sum.1 hx (by
    rw [sum.2, show val x - val h - val x = val (fneg h) by omega]; exact fits nh)).1
  have s := pair_2sum hx nh sum.1 back
  have s0 : val (asif_df_2sum x (fneg h)).lo = 0 := by
    have := s.sum
    change val (fadd x (fneg h)) + _ = _ at this
    omega
  have sh : val (asif_df_2sum x (fneg h)).hi = val x - val h := sum.2
  have sum2 := fadd_exact hz nl (by rw [z0, Int.zero_add]; exact fits nl)
  have t := pair_2sum hz nl sum2.1 (fsub_exact sum2.1 hz (by
    rw [sum2.2, z0, show 0 + val (fneg l) - 0 = val (fneg l) by omega]; exact fits nl)).1
  have th : val (asif_df_2sum z (fneg l)).hi = -val l := by
    change val (fadd z (fneg l)) = _; omega
  have t0 : val (asif_df_2sum z (fneg l)).lo = 0 := by have := t.sum; omega
  unfold asif_df_add
  dsimp only
  generalize asif_df_2sum x (fneg h) = S at *
  generalize asif_df_2sum z (fneg l) = T at *
  have u := fadd_exact s.lo t.hi (by rw [s0, Int.zero_add]; exact fits t.hi)
  generalize fadd S.lo T.hi = L at *
  have order : (val L).natAbs ≤ (val S.hi).natAbs ∨ val S.hi = 0 := by omega
  have fin : finite (fadd S.hi L) := by
    refine fadd_finite s.hi u.1 ?_
    have small := p.small
    dsimp only at small
    omega
  have v := pair_fast s.hi u.1 fin order
  generalize asif_df_fast2sum S.hi L = Q at *
  have w := fadd_exact v.lo t.lo (by rw [t0, Int.add_zero]; exact fits v.lo)
  generalize fadd Q.lo T.lo = N at *
  have e : val Q.hi + val N = val x - val h - val l := by have := v.sum; omega
  have near : RN F (val Q.hi + val N) (val Q.hi) := by
    have := v.near
    rwa [show val Q.hi + val N = val S.hi + val L by omega]
  have small := v.small
  have := pair_fast v.hi w.1 ((add_result v.hi w.1).iff.mpr (Nat.ne_of_lt near.fin)) (.inl (by omega))
  rwa [e] at this

/-- The signs of the two products of a quotient agree. -/
theorem sign_distance (d n q G : Nat) (s t : Bool) :
    ((if t = true then -(d : Int) else d) * (if (s ^^ t) = true then -(q : Int) else q) -
      (if s = true then -(n : Int) else n) * (G : Int)).natAbs = distance (d*q) (n*G) := by
  have c1 : ((d*q : Nat) : Int) = (d:Int)*q := Int.natCast_mul d q
  have c2 : ((n*G : Nat) : Int) = (n:Int)*G := Int.natCast_mul n G
  unfold distance
  cases s <;> cases t <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;>
    rw [← c1, ← c2] <;> generalize d*q = e <;> generalize n*G = f <;> omega

/-- The word that division returns for finite operands. -/
theorem fdiv_form (ha : a.toNat % F.sign < F.inf) (hb : b.toNat % F.sign < F.inf)
    (zb : b.toNat % F.sign ≠ 0) :
    fdiv a b = BitVec.ofNat 32 (F.pack (decide (F.sign ≤ a.toNat) ^^
      decide (F.sign ≤ b.toNat)) (round F (value F.n (b.toNat % F.sign))
        (value F.n (a.toNat % F.sign) * 2^F.q))) := by
  unfold fdiv Real32.div Division.divide
  dsimp only
  generalize F.inf = I at *
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem quotient_fin {n d : Nat} (hd : 0 < d) (small : n ≤ d*2^100) :
    round F d (n*2^F.q) < F.inf := by
  have top : value F.n (227*2^23) = 2^249 := by decide +kernel
  have := round_mono F (a := n*2^F.q) (b := d*value F.n (227*2^23)) hd hd
    (Nat.mul_le_mul_left _ (by rw [top]; change n*2^149 ≤ _; omega))
  rw [round_exact F hd (by decide)] at this
  exact Nat.lt_of_le_of_lt this (by decide)

theorem quotient_error {n d : Nat} (hd : 0 < d) (fin : round F d (n*2^F.q) < F.inf) :
    2^24 * distance (d*value F.n (round F d (n*2^F.q))) (n*2^149) ≤
      d*(value F.n (round F d (n*2^F.q)) + 2^23) := by
  have err := round_error F hd _ fin
  have gap := Real32.spacing_le (round F d (n*2^F.q))
  generalize value F.n (round F d (n*2^F.q)) = k at *
  generalize spacing F.n (round F d (n*2^F.q)) = s at *
  change 2 * distance (d*k) (n*2^149) ≤ d*s at err
  have : d*s*2^23 ≤ d*(k + 2^23) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    omega
  omega

/-- A packed quotient as a signed integer. -/
theorem pack_val {w : W} {s : Bool} {i : Nat} (e : w = BitVec.ofNat 32 (F.pack s i))
    (fin : i < F.inf) : finite w ∧ val w = if s = true then -(value F.n i : Int) else value F.n i := by
  have room : i < F.sign := Nat.lt_trans fin F.room
  have enc : w.toNat = F.pack s i := by
    rw [e, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have : F.sign = 2147483648 := by decide
    unfold Format.pack
    generalize F.sign = S at *
    split <;> omega
  constructor
  · unfold finite
    rw [enc, (Format.packed _ room).1]
    exact fin
  · unfold val
    rw [enc, signedVal_pack F _ room]

theorem val_if (w : W) : val w = if decide (F.sign ≤ w.toNat) = true then
    -(value F.n (w.toNat % F.sign) : Int) else value F.n (w.toNat % F.sign) := by
  simp only [decide_eq_true_eq]; rfl

private theorem natAbs_if (c : Bool) (n : Nat) : (if c = true then -(n : Int) else n).natAbs = n := by
  split <;> simp

theorem val_mag (w : W) : (val w).natAbs = value F.n (w.toNat % F.sign) := by
  rw [val_if]; exact natAbs_if _ _

theorem word_ne (nb : val b ≠ 0) :
    0 < value F.n (b.toNat % F.sign) ∧ b.toNat % F.sign ≠ 0 := by
  have xb : 0 < value F.n (b.toNat % F.sign) :=
    Nat.pos_of_ne_zero fun h => nb (Int.natAbs_eq_zero.mp ((val_mag b).trans h))
  exact ⟨xb, fun h => by rw [h] at xb; simp [value] at xb⟩

/-- Division with operands of any sign. The error is at most `2^-24` of the quotient plus half a
subnormal unit. -/
theorem fdiv_near (ha : finite a) (hb : finite b) (nb : val b ≠ 0)
    (small : (val a).natAbs ≤ (val b).natAbs * 2^100) : finite (fdiv a b) ∧
      2^24 * (val b * val (fdiv a b) - val a * ((2^149 : Nat) : Int)).natAbs ≤
        (val b).natAbs * ((val (fdiv a b)).natAbs + 2^23) := by
  have ⟨xb, zb⟩ := word_ne nb
  rw [val_mag a, val_mag b] at small
  have fin := quotient_fin xb small
  have near := quotient_error xb fin
  have r := pack_val (fdiv_form ha hb zb) fin
  refine ⟨r.1, ?_⟩
  rw [val_mag b, r.2, natAbs_if, val_if a, val_if b, sign_distance]
  exact near

/-! Square roots of quadratics. The kernel computes the cubic of each block by a Newton step and a
power series, and checks its square. Nothing has to be proved about how it was found. -/

/-- The function `y` of the significand `m` with `(y+shift)^2*C = S m`, or `(shift-y)^2*C = S m` when
`neg`, or `y^2*S m = C` when `inv`, where `S m = c0 + c1*m + c2*m^2`. -/
structure Curve where
  inv : Bool
  neg : Bool
  shift : Nat
  c0 : Int
  c1 : Int
  c2 : Int
  C : Nat

def Curve.S (q : Curve) (m : Int) : Int := q.c0 + m*(q.c1 + m*q.c2)

/-- A boundAt for a polynomial with these coefficients on `[0, B]`. -/
def boundAt (B : Nat) : List Int → Nat
  | [] => 0
  | e::l => e.natAbs + B*boundAt B l

def evalAt : List Int → Int → Int
  | [], _ => 0
  | e::l, i => e + i*evalAt l i

theorem value_bound (l : List Int) {i B : Nat} (h : i ≤ B) : (evalAt l i).natAbs ≤ boundAt B l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    have : ((i:Int)*evalAt l i).natAbs ≤ B*boundAt B l := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul h ih
    unfold evalAt boundAt
    omega

/-- The coefficients of `P^2 - s` for a cubic `P` and a quadratic `s`. -/
def rootErrors (r a b c s0 s1 s2 : Int) : List Int :=
  [r*r - s0, 2*r*a - s1, a*a + 2*r*b - s2, 2*(r*c + a*b), b*b + 2*a*c, 2*b*c, c*c]

theorem rootErrors_eq (r a b c s0 s1 s2 i : Int) : evalAt (rootErrors r a b c s0 s1 s2) i =
    (r + a*i + b*(i*i) + c*(i*i*i))*(r + a*i + b*(i*i) + c*(i*i*i)) - (s0 + s1*i + s2*(i*i)) := by
  simp only [rootErrors, evalAt]; grind

/-- The coefficients of `P^2*s - G`. -/
def invErrors (r a b c s0 s1 s2 G : Int) : List Int :=
  let p0 := r*r
  let p1 := 2*r*a
  let p2 := a*a + 2*r*b
  let p3 := 2*(r*c + a*b)
  let p4 := b*b + 2*a*c
  let p5 := 2*b*c
  let p6 := c*c
  [p0*s0 - G, p1*s0 + p0*s1, p2*s0 + p1*s1 + p0*s2, p3*s0 + p2*s1 + p1*s2, p4*s0 + p3*s1 + p2*s2,
    p5*s0 + p4*s1 + p3*s2, p6*s0 + p5*s1 + p4*s2, p6*s1 + p5*s2, p6*s2]

theorem invErrors_eq (r a b c s0 s1 s2 G i : Int) : evalAt (invErrors r a b c s0 s1 s2 G) i =
    (r + a*i + b*(i*i) + c*(i*i*i))*(r + a*i + b*(i*i) + c*(i*i*i))*(s0 + s1*i + s2*(i*i)) - G := by
  simp only [invErrors, evalAt]; grind

/-- The check of one cubic, and its residues for the lanes. `r` is the root with the shift. -/
noncomputable def emit (B M lim : Nat) (up : Int) (errors : List Int) (r a b c : Int)
    (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  cond (Nat.ble (boundAt B errors) lim && Nat.beq (Int.natAbs r) (Int.toNat r) &&
      Nat.ble (B*boundAt B [a, b, c]) (Int.toNat r))
    (forceNat (residue M (r - up)) fun r0 => forceNat (residue M a) fun r1 => forceNat (residue M b) fun r2 =>
      forceNat (residue M c) fun r3 => forceNat (Int.natAbs (evalAt [r, a, b, c] (B+1))) fun g =>
      f r0 r1 r2 r3 g)
    false

/-- Newton steps for `sqrt s` and for `sqrt (G/s)`. -/
noncomputable def rootNewton (s : Nat) : Nat → Nat → (Nat → Bool) → Bool := fun n =>
  Nat.rec (fun g f => f g)
    (fun _ ih g f => forceNat (Nat.div (Nat.add g (Nat.div s g)) 2) fun g => ih g f) n
noncomputable def invNewton (G : Nat) (s : Int) : Nat → Int → (Int → Bool) → Bool := fun n =>
  Nat.rec (fun g f => f g)
    (fun _ ih g f => forceInt (Int.ediv (g*(3*G - g*g*s)) (2*G)) fun g => ih g f) n

theorem rootNewton_eq (s n g : Nat) : ∃ r, ∀ f, rootNewton s n g f = f r := by
  induction n generalizing g with
  | zero => exact ⟨g, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, h⟩ := ih (Nat.div (Nat.add g (Nat.div s g)) 2)
    refine ⟨r, fun f => ?_⟩
    rw [← h f]
    change forceNat _ (fun g => rootNewton s n g f) = _
    rw [forceNat_eq]

theorem invNewton_eq (G : Nat) (s : Int) (n : Nat) (g : Int) :
    ∃ r, ∀ f, invNewton G s n g f = f r := by
  induction n generalizing g with
  | zero => exact ⟨g, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, h⟩ := ih (Int.ediv (g*(3*G - g*g*s)) (2*G))
    refine ⟨r, fun f => ?_⟩
    rw [← h f]
    change forceInt _ (fun g => invNewton G s n g f) = _
    rw [forceInt_eq]

/-- `W = one^2/C` and `up = shift*one`. The number `g` is close to the root at `X`, and `n` Newton
steps improve it. The block has the significands `X+i` with `i ≤ B`. -/
noncomputable def rootCoef (q : Curve) (n W B lim : Nat) (up : Int) (M X g : Nat)
    (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceInt (W*(q.S X)) fun s0 => forceInt (W*(q.c1 + 2*X*q.c2)) fun s1 => forceInt (W*q.c2) fun s2 =>
  rootNewton (Int.toNat s0) n g fun r =>
  forceInt (Int.ediv s1 (2*r)) fun a => forceInt (Int.ediv (s2 - a*a) (2*r)) fun b =>
  forceInt (Int.ediv (-(a*b)) r) fun c => emit B M lim up (rootErrors r a b c s0 s1 s2) r a b c f

/-- `G = one^2*C`. -/
noncomputable def invCoef (q : Curve) (n G B lim : Nat) (up : Int) (M X g : Nat)
    (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceInt (q.S X) fun s0 => forceInt (q.c1 + 2*X*q.c2) fun s1 => forceInt q.c2 fun s2 =>
  invNewton G s0 n g fun r =>
  forceInt (Int.ediv (-(r*s1)) (2*s0)) fun a =>
  forceInt (Int.ediv (-(3*a*s1 + 2*r*s2)) (4*s0)) fun b =>
  forceInt (Int.ediv (-(5*b*s1 + 4*a*s2)) (6*s0)) fun c =>
  emit B M lim up (invErrors r a b c s0 s1 s2 G) r a b c f

/-- `P` is the cubic with its shift. It is not negative, and `P^2` is as close as the check says. -/
def RootGood (q : Curve) (W B lim : Nat) (up : Int) (X : Nat) (c0 c1 c2 c3 : Int) : Prop :=
  ∀ i : Nat, i ≤ B → 0 ≤ cubicAt c0 c1 c2 c3 i + up ∧
    ((cubicAt c0 c1 c2 c3 i + up)*(cubicAt c0 c1 c2 c3 i + up) - W*q.S (X+i)).natAbs ≤ lim

def InvGood (q : Curve) (G B lim : Nat) (up : Int) (X : Nat) (c0 c1 c2 c3 : Int) : Prop :=
  ∀ i : Nat, i ≤ B → 0 ≤ cubicAt c0 c1 c2 c3 i + up ∧
    ((cubicAt c0 c1 c2 c3 i + up)*(cubicAt c0 c1 c2 c3 i + up)*q.S (X+i) - G).natAbs ≤ lim

theorem emit_spec {B M lim : Nat} {up : Int} {errors : List Int} {r a b c : Int}
    {f : Nat → Nat → Nat → Nat → Nat → Bool} (h : emit B M lim up errors r a b c f = true) :
    boundAt B errors ≤ lim ∧ (∀ i : Nat, i ≤ B → 0 ≤ cubicAt (r-up) a b c i + up) ∧
      ∃ g', f (residue M (r-up)) (residue M a) (residue M b) (residue M c) g' = true := by
  unfold emit at h
  simp only [forceNat_eq] at h
  cases e : (Nat.ble (boundAt B errors) lim && Nat.beq (Int.natAbs r) (Int.toNat r) &&
      Nat.ble (B*boundAt B [a, b, c]) (Int.toNat r)) with
  | false => rw [e, Bool.cond_false] at h; cases h
  | true =>
    rw [e, Bool.cond_true] at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq] at e
    refine ⟨e.1.1, fun i hi => ?_, _, h⟩
    have v := value_bound [a, b, c] hi
    have m : ((i:Int)*evalAt [a, b, c] i).natAbs ≤ B*boundAt B [a, b, c] := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul hi v
    have p : cubicAt (r-up) a b c i + up = r + i*evalAt [a, b, c] i := by
      simp only [cubicAt, evalAt]; grind
    rw [p]
    omega

theorem rootCoef_spec {q : Curve} {n W B lim M X g : Nat} {up : Int}
    {f : Nat → Nat → Nat → Nat → Nat → Bool} (h : rootCoef q n W B lim up M X g f = true) :
    ∃ c0 c1 c2 c3 g', RootGood q W B lim up X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  obtain ⟨r, hr⟩ := rootNewton_eq (Int.toNat (W*(q.S X))) n g
  simp only [rootCoef, hr, forceInt_eq] at h
  obtain ⟨le, pos, g', hf⟩ := emit_spec h
  refine ⟨_, _, _, _, g', fun i hi => ⟨pos i hi, ?_⟩, hf⟩
  refine Nat.le_trans (Nat.le_of_eq (congrArg Int.natAbs ?_)) (Nat.le_trans (value_bound _ hi) le)
  rw [rootErrors_eq]
  simp only [cubicAt, Curve.S]
  grind

theorem invCoef_spec {q : Curve} {n G B lim M X g : Nat} {up : Int}
    {f : Nat → Nat → Nat → Nat → Nat → Bool} (h : invCoef q n G B lim up M X g f = true) :
    ∃ c0 c1 c2 c3 g', InvGood q G B lim up X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  obtain ⟨r, hr⟩ := invNewton_eq G (q.S X) n g
  simp only [invCoef, hr, forceInt_eq] at h
  obtain ⟨le, pos, g', hf⟩ := emit_spec h
  refine ⟨_, _, _, _, g', fun i hi => ⟨pos i hi, ?_⟩, hf⟩
  refine Nat.le_trans (Nat.le_of_eq (congrArg Int.natAbs ?_)) (Nat.le_trans (value_bound _ hi) le)
  rw [invErrors_eq]
  simp only [cubicAt, Curve.S]
  grind

/-- A run of the sweep of a curve: `n` blocks of `2^k` significands from `2^23 + j*2^k` on. It
answers for the significands `a ≤ m < z` whose exponent field is `b`. Midpoints are the odd
multiples of `2^(40-h)`; the offset allows results above `2^25`. `D` is the distance and `R` the
error of the cubics, both in units of `2^(14-3*k-h)`. `g` is a guess for the first root, `steps` the number of Newton steps in each
block, and `low` a lower bound for the roots. -/
structure CurveRun where
  b : Nat
  h : Nat
  k : Nat
  j : Nat
  n : Nat
  D : Nat
  R : Nat
  low : Nat
  steps : Nat
  g : Nat
  a : Nat
  z : Nat
  skip : List Nat

namespace CurveRun
variable (u : CurveRun)

def start : Nat := 2^23 + u.j*2^u.k
def one : Nat := 2^(26+3*u.k+u.h-40)

/-- The factor that makes the quadratic the square of the root, or of `one^2*C` over the root. -/
def scale (q : Curve) : Nat := if q.inv = true then u.one*u.one*q.C else u.one*u.one/q.C

noncomputable def clear (q : Curve) (s : Moments) : Bool :=
  forceNat u.one fun one => forceNat (u.R*u.low) fun lim =>
  cond q.inv
    (forceNat (one*one*q.C) fun G => sweep s (33+6*u.k) u.k (26+3*u.k) u.D
      (invCoef q u.steps G (2^u.k-1) lim 0) u.n u.start u.g u.skip)
    (forceNat (one*one/q.C) fun W => sweep s (33+6*u.k) u.k (26+3*u.k) u.D
      (rootCoef q u.steps W (2^u.k-1) lim ((q.shift*one : Nat) : Int)) u.n u.start u.g u.skip)

/-- `2^64 ≤ y*2^h ≤ 2^65` in terms of the quadratic, and the lower bound of the root. -/
def inside (q : Curve) (s : Int) : Bool :=
  decide ((u.low*u.low : Nat) ≤ u.scale q*s) &&
  if q.inv = true then
    decide (0 < s) && decide (2^128*s ≤ q.C*2^(2*u.h)) && decide (q.C*2^(2*u.h) ≤ 2^130*s)
  else if q.neg = true then
    decide ((q.C*(q.shift*2^u.h - 2^65)^2 : Int) ≤ s*2^(2*u.h)) &&
    decide (s*2^(2*u.h) ≤ (q.C*(q.shift*2^u.h - 2^64)^2 : Int))
  else decide ((q.C*(2^64+q.shift*2^u.h)^2 : Int) ≤ s*2^(2*u.h)) &&
    decide (s*2^(2*u.h) ≤ (q.C*(2^65+q.shift*2^u.h)^2 : Int))

/-- The facts about a run that need no sweep. The margin is `e/10` units of `2^-48`. -/
def ok (q : Curve) (e : Nat) : Bool :=
  decide (u.start ≤ u.a) && decide (u.z ≤ u.start + u.n*2^u.k) && decide (40 ≤ 26+3*u.k+u.h ∧ u.h ≤ 190) &&
  (decide (0 ≤ q.c1 ∧ 0 ≤ q.c2) || decide (q.c1 ≤ 0 ∧ q.c2 ≤ 0)) &&
  u.inside q (q.S u.a) && u.inside q (q.S (u.z-1 : Nat)) &&
  decide (10*u.R + e*2^(3*u.k+3) ≤ 10*u.D) && decide (0 < q.C) &&
  (q.inv || Nat.beq (u.one*u.one/q.C*q.C) (u.one*u.one)) && decide (0 < u.low) &&
  (!q.neg || (!q.inv && Nat.ble (2^65) (q.shift*2^u.h)))

end CurveRun

/-- Runs that cover the significands from `x` on. -/
def chain : Nat → List CurveRun → Bool
  | x, [] => Nat.ble (2^24) x
  | x, u::l => Nat.ble u.a x && chain u.z l

theorem chain_spec {l : List CurveRun} {x m : Nat} (h : chain x l = true) (lo : x ≤ m)
    (hi : m < 2^24) : ∃ u ∈ l, u.a ≤ m ∧ m < u.z := by
  induction l generalizing x with
  | nil => unfold chain at h; rw [Nat.ble_eq] at h; omega
  | cons u l ih =>
    unfold chain at h
    rw [Bool.and_eq_true, Nat.ble_eq] at h
    by_cases c : m < u.z
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- All runs of the binades from `lo` on are there. -/
def allCovered (l : List CurveRun) (lo n : Nat) : Bool :=
  (List.range n).all fun i => chain (2^23) (l.filter fun u => Nat.beq u.b (i+lo))

theorem covered_run {l : List CurveRun} {lo n : Nat} (h : allCovered l lo n = true) {b m : Nat}
    (b0 : lo ≤ b) (b1 : b < lo+n) (m0 : 2^23 ≤ m) (m1 : m < 2^24) :
    ∃ u ∈ l, u.b = b ∧ u.a ≤ m ∧ m < u.z := by
  have c := List.all_eq_true.mp h (b-lo) (List.mem_range.mpr (by omega))
  rw [show b-lo+lo = b by omega] at c
  obtain ⟨u, mem, r⟩ := chain_spec c m0 m1
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

/-- All runs of one binade with blocks of `2^k`. The kernel keeps every packed number until a theorem
is checked, so each of these gets its own theorem. -/
noncomputable def curveClear (q : Nat → Curve) (b k : Nat) (l : List CurveRun) : Bool :=
  forceMoments (moments (33+6*k) k) fun s =>
  l.all fun u => !(Nat.beq u.b b && Nat.beq u.k k) || u.clear (q b) s

theorem curveClear_run {q : Nat → Curve} {l : List CurveRun} {pairs : List (Nat × Nat)}
    (h : ∀ p ∈ pairs, curveClear q p.1 p.2 l = true)
    (hp : l.all (fun u => pairs.any fun p => Nat.beq u.b p.1 && Nat.beq u.k p.2) = true)
    {u : CurveRun} (hu : u ∈ l) : u.clear (q u.b) (moments (33+6*u.k) u.k) = true := by
  obtain ⟨p, mem, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp u hu)
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at e
  have c := h p mem
  rw [← e.1, ← e.2, curveClear, forceMoments_eq] at c
  have := List.all_eq_true.mp c u hu
  rwa [show Nat.beq u.b u.b = true from Nat.beq_refl _, show Nat.beq u.k u.k = true from Nat.beq_refl _]
    at this

/-- What the sweep of a curve says about one significand. -/
theorem curve_run {q : Curve} {e : Nat} {u : CurveRun} (ok : u.ok q e = true)
    (clear : u.clear q (moments (33+6*u.k) u.k) = true) {m : Nat} (lo : u.a ≤ m) (hi : m < u.z)
    (hl : m ∉ u.skip) :
    ∃ c0 c1 c2 c3 : Int, ∃ i X : Nat, X + i = m ∧ i ≤ 2^u.k-1 ∧
      (∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 i - z*2^(26+3*u.k)).natAbs) ∧
      (if q.inv = true then
        InvGood q (u.one*u.one*q.C) (2^u.k-1) (u.R*u.low) 0 X c0 c1 c2 c3
      else RootGood q (u.one*u.one/q.C) (2^u.k-1) (u.R*u.low)
        ((q.shift*u.one : Nat) : Int) X c0 c1 c2 c3)
      := by
  unfold CurveRun.ok at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have s0 := ok.1.1.1.1.1.1.1.1.1.1
  have s1 := ok.1.1.1.1.1.1.1.1.1.2
  simp only [CurveRun.clear, forceNat_eq] at clear
  cases inv : q.inv with
  | true =>
    rw [inv, Bool.cond_true] at clear
    obtain ⟨X, c0, c1, c2, c3, _, Xm, mX, good, far⟩ := sweep_sound (moments_of _ _)
      (fun X g f h => invCoef_spec (X := X) (g := g) (f := f) h) clear (Nat.le_trans s0 lo)
      (Nat.lt_of_lt_of_le hi s1) hl
    exact ⟨c0, c1, c2, c3, m-X, X, by omega, by omega, far, good⟩
  | false =>
    rw [inv, Bool.cond_false] at clear
    obtain ⟨X, c0, c1, c2, c3, _, Xm, mX, good, far⟩ := sweep_sound (moments_of _ _)
      (fun X g f h => rootCoef_spec (X := X) (g := g) (f := f) h) clear (Nat.le_trans s0 lo)
      (Nat.lt_of_lt_of_le hi s1) hl
    exact ⟨c0, c1, c2, c3, m-X, X, by omega, by omega, far, good⟩

/-- A quadratic with coefficients of one sign lies between its values at both ends. -/
theorem S_between {q : Curve} {a m z : Nat} (lo : a ≤ m) (hi : m < z)
    (sign : (0 ≤ q.c1 ∧ 0 ≤ q.c2) ∨ (q.c1 ≤ 0 ∧ q.c2 ≤ 0)) :
    (q.S a ≤ q.S m ∧ q.S m ≤ q.S (z-1 : Nat)) ∨ (q.S (z-1 : Nat) ≤ q.S m ∧ q.S m ≤ q.S a) := by
  have mono {x y : Nat} (h : x ≤ y) (s : 0 ≤ q.c1 ∧ 0 ≤ q.c2) : q.S x ≤ q.S y := by
    unfold Curve.S
    have h : (x : Int) ≤ y := by omega
    have a1 := Int.mul_le_mul_of_nonneg_right h s.2
    have a2 := Int.mul_le_mul h (Int.add_le_add_left a1 q.c1)
      (Int.add_nonneg s.1 (Int.mul_nonneg (by omega) s.2)) (by omega)
    omega
  have anti {x y : Nat} (h : x ≤ y) (s : q.c1 ≤ 0 ∧ q.c2 ≤ 0) : q.S y ≤ q.S x := by
    unfold Curve.S
    have h : (x : Int) ≤ y := by omega
    have a1 := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ -q.c2 by omega)
    have a2 := Int.mul_le_mul h (Int.add_le_add_left a1 (-q.c1))
      (Int.add_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))) (by omega)
    have e (t : Int) : t*(-q.c1 + t * -q.c2) = -(t*(q.c1 + t*q.c2)) := by grind
    rw [e, e] at a2
    omega
  rcases sign with s | s
  · exact .inl ⟨mono lo s, mono (by omega) s⟩
  · exact .inr ⟨anti (by omega) s, anti lo s⟩

/-- A linear condition that holds at both ends holds between them. -/
theorem linear_between {A Z T H L : Int} (P : 0 ≤ H) (b : (A ≤ T ∧ T ≤ Z) ∨ (Z ≤ T ∧ T ≤ A)) :
    (L ≤ A*H → L ≤ Z*H → L ≤ T*H) ∧ (A*H ≤ L → Z*H ≤ L → T*H ≤ L) := by
  have up {x y : Int} (h : x ≤ y) : x*H ≤ y*H := Int.mul_le_mul_of_nonneg_right h P
  rcases b with b | b
  · have := up b.1; have := up b.2; omega
  · have := up b.1; have := up b.2; omega

theorem inside_all {q : Curve} {e : Nat} {u : CurveRun} (ok : u.ok q e = true) {m : Nat}
    (lo : u.a ≤ m) (hi : m < u.z) : u.inside q (q.S m) = true := by
  unfold CurveRun.ok at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  have i0 := ok.1.1.1.1.1.1.2
  have i1 := ok.1.1.1.1.1.2
  have b := S_between lo hi ok.1.1.1.1.1.1.1.2
  generalize q.S u.a = A at *
  generalize q.S (u.z-1 : Nat) = Z at *
  generalize q.S m = T at *
  unfold CurveRun.inside at *
  have P : (0:Int) ≤ 2^(2*u.h) := Int.le_of_lt (Int.pow_pos (by decide))
  generalize (2:Int)^(2*u.h) = H at *
  rw [Bool.and_eq_true, decide_eq_true_eq] at i0 i1 ⊢
  refine ⟨?_, ?_⟩
  · have l0 := i0.1
    have l1 := i1.1
    rw [Int.mul_comm] at l0 l1 ⊢
    exact (linear_between (Int.natCast_nonneg _) b).1 l0 l1
  have i0 := i0.2
  have i1 := i1.2
  split at i0
  · rename_i inv
    rw [ite_eq_left inv] at i1 ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    generalize (q.C : Int)*H = Y at *
    omega
  · rename_i inv
    rw [ite_eq_right inv] at i1 ⊢
    split at i0
    · rename_i neg
      rw [ite_eq_left neg] at i1 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at i0 i1 ⊢
      exact ⟨(linear_between P b).1 i0.1 i1.1, (linear_between P b).2 i0.2 i1.2⟩
    · rename_i neg
      rw [ite_eq_right neg] at i1 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at i0 i1 ⊢
      exact ⟨(linear_between P b).1 i0.1 i1.1, (linear_between P b).2 i0.2 i1.2⟩

theorem ok_facts {q : Curve} {e : Nat} {u : CurveRun} (ok : u.ok q e = true) :
    (40 ≤ 26+3*u.k+u.h ∧ u.h ≤ 190) ∧ 10*u.R + e*2^(3*u.k+3) ≤ 10*u.D ∧ 0 < q.C ∧ 0 < u.low ∧
      (q.inv = false → u.one*u.one/q.C*q.C = u.one*u.one) ∧
      (q.neg = true → q.inv = false ∧ 2^65 ≤ q.shift*2^u.h) := by
  unfold CurveRun.ok at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1.1.1.1.1.1.2, ok.1.1.1.1.2, ok.1.1.1.2, ok.1.2, fun f => ?_, fun n => ?_⟩
  · rcases ok.1.1.2 with t | t
    · rw [t] at f; cases f
    · exact Nat.beq_eq.mp t
  · rcases ok.2 with t | t
    · rw [n] at t; cases t
    · exact ⟨by simpa using t.1, Nat.ble_eq.mp t.2⟩

/-! The tests of the branches. -/

theorem ult_mag_t {x n : W} (h : n.toNat < x.toNat % 2^31) :
    BitVec.ult n (x &&& 0x7fffffff#32) = true := by rw [BitVec.ult, mag_eq]; exact decide_eq_true h
theorem ult_mag_f {x n : W} (h : x.toNat % 2^31 ≤ n.toNat) :
    BitVec.ult n (x &&& 0x7fffffff#32) = false := by
  rw [BitVec.ult, mag_eq]; exact decide_eq_false (by omega)
theorem mag_ult_t {x n : W} (h : x.toNat % 2^31 < n.toNat) :
    BitVec.ult (x &&& 0x7fffffff#32) n = true := by rw [BitVec.ult, mag_eq]; exact decide_eq_true h
theorem mag_ult_f {x n : W} (h : n.toNat ≤ x.toNat % 2^31) :
    BitVec.ult (x &&& 0x7fffffff#32) n = false := by
  rw [BitVec.ult, mag_eq]; exact decide_eq_false (by omega)
theorem ule_mag_t {x n : W} (h : n.toNat ≤ x.toNat % 2^31) :
    BitVec.ule n (x &&& 0x7fffffff#32) = true := by rw [BitVec.ule, mag_eq]; exact decide_eq_true h
theorem ule_mag_f {x n : W} (h : x.toNat % 2^31 < n.toNat) :
    BitVec.ule n (x &&& 0x7fffffff#32) = false := by
  rw [BitVec.ule, mag_eq]; exact decide_eq_false (by omega)
theorem mag_beq_f {x n : W} (h : x.toNat % 2^31 ≠ n.toNat) : (x &&& 0x7fffffff#32 == n) = false := by
  rw [beq_eq_false_iff_ne]; intro e; rw [← e, mag_eq] at h; exact h rfl
theorem mag_beq_t {x n : W} (h : x.toNat % 2^31 = n.toNat) : (x &&& 0x7fffffff#32 == n) = true := by
  rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [mag_eq, h]
theorem word_beq_f {x n : W} (h : x.toNat ≠ n.toNat) : (x == n) = false := by
  rw [beq_eq_false_iff_ne]; intro e; rw [e] at h; exact h rfl

/-- The sign bit is set. -/
theorem sign_test (x : W) : (x &&& 0x80000000#32 != 0) = decide (2^31 ≤ x.toNat) := by
  have e := sign_eq x
  have := x.isLt
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, bne_iff_ne]
    intro z
    rw [z, show (0 : W).toNat = 0 from rfl] at e; omega
  · rw [decide_eq_false h, bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [e, show (0 : W).toNat = 0 from rfl]; omega

/-- No entry of a table of `n` words is `x`. -/
theorem table_none {t : List (List W)} {x : W} (n : Nat) (h : x ∉ t.map fun l => at1 l 0#32)
    (all : ((List.range n).all fun i => (t.map fun l => at1 l 0#32).contains
      (at1 (at2 t (BitVec.ofNat 32 i)) 0#32)) = true) :
    search (fun k => cond (x == at1 (at2 t (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 t (BitVec.ofNat 32 k)) 1#32)) none) n = none := by
  apply search_none
  intro i hi
  have ne : x ≠ at1 (at2 t (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-! Points that are checked directly. -/

/-- The word with exponent field `b`, significand `X` and a sign. -/
def wordOf (neg : Bool) (b X : Nat) : W :=
  BitVec.ofNat 32 ((if neg then 2^31 else 0) + ((b-1)*2^23 + X))

/-- Every nonzero normal word has a sign, an exponent field and a significand. -/
theorem word_split (x : W) (h : 2^23 ≤ x.toNat % 2^31) :
    x = wordOf (decide (2^31 ≤ x.toNat)) (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  unfold wordOf
  rw [BitVec.toNat_ofNat]
  by_cases s : 2^31 ≤ x.toNat
  · rw [ite_eq_left (decide_eq_true s)]; omega
  · rw [ite_eq_right (by rw [decide_eq_true_eq]; exact s)]; omega

/-- A comparison that allows a tie when the word `c` is even. -/
def below (c : Nat) (a b : Int) : Bool := decide (a < b) || (Nat.beq (c%2) 0 && decide (a = b))

/-- `y` lies between the two midpoints next to the word with magnitude `c`. -/
def pointBetween (q : Curve) (m c : Nat) : Bool :=
  let L := mid (c-1)
  let H := mid c
  let T := 2^150
  Nat.blt 0 c && Nat.blt c 0x7f800000 &&
  if q.inv = true then below c ((L*L : Nat)*q.S m) (q.C*(T*T) : Nat) &&
    below c (q.C*(T*T) : Nat) ((H*H : Nat)*q.S m)
  else if q.neg = true then Nat.ble H (q.shift*T) &&
    below c (q.C*((q.shift*T-H)*(q.shift*T-H)) : Nat) (q.S m*(T*T : Nat)) &&
    below c (q.S m*(T*T : Nat)) (q.C*((q.shift*T-L)*(q.shift*T-L)) : Nat)
  else below c (q.C*((L+q.shift*T)*(L+q.shift*T)) : Nat) (q.S m*(T*T : Nat)) &&
    below c (q.S m*(T*T : Nat)) (q.C*((H+q.shift*T)*(H+q.shift*T)) : Nat)

/-- `f` gives the nearest word, with sign `s`, at the input with sign `t`. -/
noncomputable def pointOk (q : Nat → Curve) (f : W → W) (t s : Bool) (b m : Nat) : Bool :=
  forceWord (wordOf t b m) fun x => forceWord (f x) fun y =>
  Nat.beq (y.toNat / 2^31) (if s then 1 else 0) && pointBetween (q b) m (y.toNat % 2^31)

noncomputable def pointsOk (q : Nat → Curve) (f : W → W) (t s : Bool) (l : List CurveRun) : Bool :=
  l.all fun u => u.skip.all fun m => pointOk q f t s u.b m

theorem pointsOk_split {q : Nat → Curve} {f : W → W} {t s : Bool} {l : List CurveRun} (n : Nat)
    (h : pointsOk q f t s (l.take n) = true) (g : pointsOk q f t s (l.drop n) = true) :
    pointsOk q f t s l = true := by
  unfold pointsOk at *
  rw [← List.take_append_drop n l, List.all_append, h, g]; rfl

/-- Points in groups of `k` runs. -/
theorem pointsOk_chunks {q : Nat → Curve} {f : W → W} {t s : Bool} (k n : Nat) {l : List CurveRun}
    (hl : l.length ≤ n*k) (h : ∀ i < n, pointsOk q f t s ((l.drop (i*k)).take k) = true) :
    pointsOk q f t s l = true := by
  induction n generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_trans hl (by omega)))]; rfl
  | succ n ih =>
    refine pointsOk_split k (by simpa using h 0 (by omega)) (ih ?_ fun i hi => ?_)
    · rw [List.length_drop]; rw [Nat.succ_mul] at hl; omega
    · rw [List.drop_drop, show k + i*k = (i+1)*k by rw [Nat.succ_mul, Nat.add_comm]]
      exact h (i+1) (by omega)

/-- A point that is checked, for the input `x` itself. -/
theorem point_word {q : Nat → Curve} {f : W → W} {s : Bool} {x : W} (n : 2^23 ≤ x.toNat % 2^31)
    (h : pointOk q f (decide (2^31 ≤ x.toNat)) s (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23) =
      true) : (f x).toNat / 2^31 = (if s then 1 else 0) ∧
      pointBetween (q (x.toNat % 2^31 / 2^23)) (2^23 + x.toNat % 2^23) ((f x).toNat % 2^31) = true := by
  simp only [pointOk, forceWord_eq, ← word_split x n, Bool.and_eq_true, Nat.beq_eq] at h
  exact h

/-- A square root between two midpoint products. -/
theorem root_unit {v t A : Nat} (big : 2^149 ≤ A) (hi : ¬ v*(v+t) < A)
    (gap : t = 1 ∨ t*2^23 ≤ v) : t*2^23 ≤ v := by
  rcases gap with one | le
  · subst one
    by_cases c : 2^23 ≤ v
    · omega
    · exfalso
      have h1 : v*(v+1) ≤ 2^23*2^23 := Nat.mul_le_mul (by omega) (by omega)
      have : (2:Nat)^23*2^23 < 2^149 := by decide
      omega
  · exact le

theorem root_square {v w t t' A : Nat} (s1 : v = w + t') (sm : t' ≤ t) (lo : w*v < A)
    (hi : ¬ v*(v+t) < A) (unit : t*2^23 ≤ v) :
    2^23 * ((A : Int) - ((v*v : Nat) : Int)).natAbs ≤ v*v := by
  have step1 : v*v ≤ w*v + t*v := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add] at hi
  have scale : t*v*2^23 ≤ v*v := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ unit
  rw [Nat.mul_comm v t] at hi
  generalize t*v = p at *
  generalize v*v = r at *
  generalize w*v = z at *
  omega

/-- The square root of a positive finite word. The square of the result is within `2^-23` of its
argument, on the scale of the square. -/
theorem sqrtf_near {a : W} (pos : 0 < a.toNat) (fin : a.toNat < F.inf) :
    finite (sqrtf a) ∧ 0 < val (sqrtf a) ∧
      2^23 * (val a * ((2^149 : Nat) : Int) - val (sqrtf a) * val (sqrtf a)).natAbs ≤
        (val (sqrtf a) * val (sqrtf a)).natAbs := by
  have two : 2 ≤ F.n := by decide
  have r := root_correct (n := F.n) (q := F.q) (x := a.toNat) (last := F.last) two
    (by have := F.endpoint; omega) F.one
  have form := sqrtf_pos pos fin
  have cut := (root_iff two).mp r.2
  have va : val a = value F.n a.toNat := by
    have sign : a.toNat < 2^31 := Nat.lt_trans fin (by decide)
    rw [val_signed, ite_eq_right (by omega), Nat.mod_eq_of_lt sign]
  have a1 : 1 ≤ value F.n a.toNat := by
    have := value_le.mpr (show 1 ≤ a.toNat from pos)
    rwa [show value F.n 1 = 1 by decide +kernel] at this
  have kf := r.1
  generalize root F.n F.q a.toNat F.last = k at *
  have end' := F.endpoint
  have room := F.room
  have enc : (sqrtf a).toNat = k := by
    rw [form, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    rw [F_inf] at end'; omega
  have small : k < 2^31 := by rw [F_inf] at end'; omega
  have vs : val (sqrtf a) = value F.n k := by
    rw [val_signed, enc, ite_eq_right (by omega), Nat.mod_eq_of_lt small]
  have k0 : 0 < k := by
    refine (cut 0).mpr ?_
    unfold product radicand
    rw [show value F.n 0 = 0 by decide +kernel, Nat.zero_mul]
    exact Nat.mul_pos a1 (Nat.two_pow_pos _)
  have lo := (cut (k-1)).mp (by omega)
  have hi := mt (cut k).mpr (Nat.lt_irrefl k)
  unfold product radicand at lo hi
  have s1 := step (n := F.n) (by decide) (k-1)
  rw [show k-1+1 = k by omega] at s1 lo
  have s2 := step (n := F.n) (by decide) k
  have sm := spacing_mono (n := F.n) (Nat.sub_le k 1)
  have gap := Real32.spacing_le k
  have big : 2^F.q ≤ value F.n a.toNat * 2^F.q := Nat.le_mul_of_pos_left _ a1
  rw [vs, va]
  refine ⟨by unfold finite; rw [enc, F_sign, Nat.mod_eq_of_lt small]; omega, ?_, ?_⟩
  · have := value_strict k0
    omega
  rw [s2] at hi
  have r := root_square s1 sm lo hi (root_unit big hi gap)
  rw [← Int.natCast_mul (value F.n k), Int.natAbs_natCast]
  rwa [Int.natCast_mul] at r

end AsIf.Alg
