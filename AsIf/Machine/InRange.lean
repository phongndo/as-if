import AsIf.Machine.RangeOps
import AsIf.Machine.Sem

/-!
Ranges of the expressions in `AsIf.Math64.Source`. The class `In w A` says that the word `w` is in
the range `A`. It has one instance for each operation, so that Lean finds the range of a
straight-line expression from the ranges of its variables, and the kernel then computes it. Shared
parts of an expression are looked at once.

`num64_range` proves `isNaN64 e = false`, `isNaN32 e = false`, `Float64.finite e`, `Cuts w e` (the
conversion of `e` to an integer is defined) and `In e A` in this way. An operation without an
instance has the range `any`, and then the kernel says that the range is not good enough.
-/

namespace AsIf.Machine

open AsIf.Math64 Range

set_option exponentiation.threshold 4000

/-- The word `w` is in the range `A`. -/
class In (w : W64) (A : outParam Abs) : Prop where
  has : A.Has w

namespace Range

/-! ### Checks on a range -/

/-- Every word of the range `A` is in the range `B`. -/
def Abs.le (A : Abs) : Abs → Bool
  | .any => true
  | .single => match A with
    | .single => true
    | _ => Nat.ble (A.ints.nats 32).2 0x7f800000
  | .num c d => match A.nums with
    | some (a, b) => leb c a && leb b d
    | none => false
  | .word c d => match A.ints with
    | ⟨f, a, b⟩ => f && leb c a && leb b d
  | .half c d => match A.ints with
    | ⟨_, a, b⟩ => leb c a && leb b d
  | .step n c d => match A with
    | .step m a b => Nat.beq m n && leb c a && leb b d
    | _ => false

/-- The truncated value fits a signed integer of `n` bits. -/
def Abs.cuts (n : Nat) (A : Abs) : Bool :=
  match A.inner with
  | some (a, b) => leb (-2^(n-1)) ((Range.num a).tdiv (2^1074)) &&
      leb ((Range.num b).tdiv (2^1074) + 1) (2^(n-1))
  | none => false

variable {w a b c : W64} {A B C : Abs}

theorem nan32 (h : (lo w).toNat ≤ 0x7f800000) : isNaN32 (lo w) = false :=
  decide_eq_false (by omega)

theorem Abs.Has.le (h : A.Has w) (e : A.le B = true) : B.Has w := by
  cases B with
  | any => trivial
  | single =>
    have n := h.ints.nats (k := 32) (by decide)
    rw [← BitVec.toNat_setWidth] at n
    change _ ≤ (lo w).toNat ∧ (lo w).toNat ≤ _ at n
    cases A <;> first | exact h | exact nan32 (Nat.le_trans n.2 (Nat.ble_eq.mp e))
  | num c d =>
    unfold Abs.le at e
    dsimp only at e
    split at e
    · rename_i x y g
      rw [Bool.and_eq_true, leb_iff, leb_iff] at e
      obtain ⟨n, h0, h1⟩ := h.nums g
      exact ⟨n, by omega, by omega⟩
    · cases e
  | word c d =>
    obtain ⟨z, h0, h1, f, _⟩ := h.ints
    unfold Abs.le at e
    simp only [Bool.and_eq_true, leb_iff] at e
    exact ⟨z, by omega, by omega, f e.1.1⟩
  | half c d =>
    obtain ⟨z, h0, h1, _, l⟩ := h.ints
    unfold Abs.le at e
    simp only [Bool.and_eq_true, leb_iff] at e
    exact ⟨z, by omega, by omega, l⟩
  | step n c d =>
    unfold Abs.le at e
    dsimp only at e
    split at e
    · simp only [Bool.and_eq_true, leb_iff, Nat.beq_eq] at e
      obtain ⟨z, h0, h1, h⟩ := h
      rw [e.1.1] at h
      exact ⟨z, by omega, by omega, h⟩
    · cases e

theorem Abs.Has.cuts {n : Nat} (h : A.Has w) (e : A.cuts n = true) : Cuts n w := by
  unfold Abs.cuts at e
  split at e
  · rename_i x y g
    rw [Bool.and_eq_true, leb_iff, leb_iff] at e
    obtain ⟨f, h0, h1⟩ := h.inner g
    have t0 := dtrunc_mono _ _ h0
    have t1 := dtrunc_mono _ _ h1
    change _ ≤ truncD w at t0
    change truncD w ≤ _ at t1
    exact ⟨f, Int.le_trans e.1 t0, by omega⟩
  · cases e

end Range

variable {w a b c : W64} {A B C : Abs}

theorem In.le (B : Abs) [h : In w A] (e : A.le B = true) : In w B := ⟨h.has.le e⟩

theorem In.num64 [h : In w A] (e : A.nums.isSome = true) : isNaN64 w = false := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp e
  exact (h.has.nums (a := x.1) (b := x.2) e).1

theorem In.finite [h : In w A] (e : A.inner.isSome = true) : Float64.finite w := by
  obtain ⟨x, e⟩ := Option.isSome_iff_exists.mp e
  exact (h.has.inner (a := x.1) (b := x.2) e).1

theorem In.cuts {n : Nat} [h : In w A] (e : A.cuts n = true) : Cuts n w := h.has.cuts e

theorem lo_up' (x : W) : lo (up x) = x := by
  unfold lo up
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem In.num32 {x : W} [h : In (up x) A] (e : A.le .single = true) : isNaN32 x = false := by
  have := h.has.le e
  rwa [← lo_up' x]

/-! ### Ranges from hypotheses -/

theorem In.of_nat {x y : Nat} (h0 : x ≤ w.toNat) (h1 : w.toNat ≤ y) : In w (.word x y) :=
  ⟨of_nats h0 h1⟩

theorem In.of_nat32 {v : W} {x y : Nat} (h0 : x ≤ v.toNat) (h1 : v.toNat ≤ y) :
    In (up v) (.word x y) := by
  have e : (up v).toNat = v.toNat := by
    unfold up; rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := v.isLt; omega)
  exact .of_nat (by omega) (by omega)

theorem In.of_key {x y : Int} (n : isNaN64 w = false) (h0 : x ≤ key w) (h1 : key w ≤ y) :
    In w (.num x y) := ⟨n, h0, h1⟩

theorem In.of_num (h : isNaN64 w = false) : In w (.num (-top) top) :=
  .of_key h (nan_iff.mp h).1 (nan_iff.mp h).2

theorem In.of_finite (h : Float64.finite w) : In w (.num (1-top) (top-1)) := by
  have h := finite_iff.mp h
  exact .of_key (nan_iff.mpr (by omega)) (by omega) (by omega)

/-! ### One instance for each operation -/

instance (priority := low) : In w .any := ⟨trivial⟩

theorem ofNat_has (n : Nat) : (Abs.word n n).Has (BitVec.ofNat 64 n) :=
  ⟨n, Int.le_refl _, Int.le_refl _, (BitVec.ofInt_natCast _ _).symm⟩

instance {n : Nat} : In (BitVec.ofNat 64 n) (.word n n) := ⟨ofNat_has n⟩

section
variable [h : In a A] [g : In b B] [k : In c C]
instance : In (dadd a b) (Bi.range .dadd A B) := ⟨Bi.range_has .dadd h.has g.has⟩
instance : In (dsub a b) (Bi.range .dsub A B) := ⟨Bi.range_has .dsub h.has g.has⟩
instance : In (dmul a b) (Bi.range .dmul A B) := ⟨Bi.range_has .dmul h.has g.has⟩
instance : In (ddiv a b) (Bi.range .ddiv A B) := ⟨Bi.range_has .ddiv h.has g.has⟩
instance : In (dfma a b c) (Tr.range .dfma A B C) := ⟨Tr.range_has .dfma h.has g.has k.has⟩
instance : In (a + b) (Bi.range .add A B) := ⟨Bi.range_has .add h.has g.has⟩
instance : In (a - b) (Bi.range .sub A B) := ⟨Bi.range_has .sub h.has g.has⟩
instance : In (a * b) (Bi.range .mul A B) := ⟨Bi.range_has .mul h.has g.has⟩
instance : In (a &&& b) (Bi.range .and A B) := ⟨Bi.range_has .and h.has g.has⟩
instance : In (a ||| b) (Bi.range .or A B) := ⟨Bi.range_has .or h.has g.has⟩
instance : In (a ^^^ b) (Bi.range .xor A B) := ⟨Bi.range_has .xor h.has g.has⟩
instance {p : Bool} : In (cond p a b) (A.hull B) :=
  ⟨hull_has (by cases p; exact .inr g.has; exact .inl h.has)⟩
end

section
variable [h : In a A]
instance : In (dneg a) (Un.range .dneg A) := ⟨Un.range_has .dneg h.has⟩
instance : In (dabs a) (Un.range .dabs A) := ⟨Un.range_has .dabs h.has⟩
instance : In (dsqrt a) (Un.range .dsqrt A) := ⟨Un.range_has .dsqrt h.has⟩
instance : In (drint a) (Un.range .drint A) := ⟨Un.range_has .drint h.has⟩
instance : In (dfloor a) (Un.range .dfloor A) := ⟨Un.range_has .dfloor h.has⟩
instance : In (dceil a) (Un.range .dceil A) := ⟨Un.range_has .dceil h.has⟩
instance : In (dtrunc a) (Un.range .dtrunc A) := ⟨Un.range_has .dtrunc h.has⟩
instance : In (up (d2f a)) (Un.range .d2s A) := ⟨Un.range_has .d2s h.has⟩
instance (n : Nat) : In ((Un.d2iX n).eval a) (cutRange n A) := ⟨Un.range_has (.d2iX n) h.has⟩
instance (n : Nat) : In ((Un.d2iA n).eval a) (cutRange n A) := ⟨Un.range_has (.d2iA n) h.has⟩

instance : In (i64d a) (Un.range (.i2d 64) A) := ⟨by
  have := Un.range_has (.i2d 64) h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [BitVec.setWidth_eq] at this⟩
instance : In (u64d a) (Un.range (.u2d 64) A) := ⟨by
  have := Un.range_has (.u2d 64) h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [BitVec.setWidth_eq] at this⟩
instance : In (d2i64 a) (cutRange 64 A) := ⟨cutRange_has h.has fun _ => by
  rw [BitVec.setWidth_eq]; rfl⟩
instance : In (up (d2i32 a)) (cutRange 32 A) := ⟨cutRange_has h.has fun _ => rfl⟩

/-- Shifts by a number that is known to be below 64. -/
def Abs.short (N R : Abs) : Abs := cond (Nat.blt (N.ints.nats 64).2 64) R .any

omit h in
theorem short_has {n r : W64} {N R : Abs} (hn : N.Has n) (h : n.toNat < 64 → R.Has r) :
    (Abs.short N R).Has r := by
  unfold Abs.short
  cases e : Nat.blt (N.ints.nats 64).2 64 with
  | false => trivial
  | true => exact h (Nat.lt_of_le_of_lt hn.nats.2 (Nat.blt_eq.mp e))

instance {n : W64} {N : Abs} [g : In n N] : In (a <<< n.toNat) (Abs.short N (Bi.range .shl A N)) :=
  ⟨short_has g.has fun l => by
    have := Bi.range_has .shl h.has g.has
    unfold Bi.eval at this
    dsimp only at this
    rwa [Nat.mod_eq_of_lt l] at this⟩
instance {n : W64} {N : Abs} [g : In n N] : In (a >>> n.toNat) (Abs.short N (Bi.range .shr A N)) :=
  ⟨short_has g.has fun l => by
    have := Bi.range_has .shr h.has g.has
    unfold Bi.eval at this
    dsimp only at this
    rwa [Nat.mod_eq_of_lt l] at this⟩

/-- Shifts by a constant. -/
def Abs.fixed (n : Nat) (R : Abs) : Abs := cond (Nat.blt n 64) R .any

omit h in
theorem fixed_has {n : Nat} {r : W64} {R : Abs}
    (h : n = (BitVec.ofNat 64 n).toNat % 64 → R.Has r) : (Abs.fixed n R).Has r := by
  unfold Abs.fixed
  cases e : Nat.blt n 64 with
  | false => trivial
  | true => exact h (by have := Nat.blt_eq.mp e; rw [BitVec.toNat_ofNat]; omega)

instance {n : Nat} : In (a <<< n) (Abs.fixed n (Bi.range .shl A (.word n n))) :=
  ⟨fixed_has fun e => by
    have := Bi.range_has .shl h.has (ofNat_has n)
    unfold Bi.eval at this
    dsimp only at this
    rwa [← e] at this⟩
instance {n : Nat} : In (a >>> n) (Abs.fixed n (Bi.range .shr A (.word n n))) :=
  ⟨fixed_has fun e => by
    have := Bi.range_has .shr h.has (ofNat_has n)
    unfold Bi.eval at this
    dsimp only at this
    rwa [← e] at this⟩

end

/-! ### Words of 32 bits, as `up x` -/

section
variable {x y : W} [h : In (up x) A] [g : In (up y) B]

theorem zext_up (a : W64) : (Un.zext 32).eval a = up (lo a) := rfl

omit h g in
theorem up_of {r : W64} {z : W} (h : A.Has r) (e : lo r = z) :
    (Un.range (.zext 32) A).Has (up z) := by
  have := Un.range_has (.zext 32) h
  rwa [zext_up, e] at this

omit h g in
theorem lo_op {f : W64 → W64 → W64} {k : W → W → W} (e : ∀ a b, lo (f a b) = k (lo a) (lo b)) :
    lo (f (up x) (up y)) = k x y := by rw [e, lo_up', lo_up']

instance {n : Nat} : In (up (BitVec.ofNat 32 n)) (Un.range (.zext 32) (.word n n)) :=
  ⟨up_of (ofNat_has n) (by
    unfold lo
    exact BitVec.setWidth_ofNat_of_le (by decide) n)⟩
instance : In (up (x + y)) (Un.range (.zext 32) (Bi.range .add A B)) :=
  ⟨up_of (Bi.range_has .add h.has g.has) (lo_op (f := (· + ·)) (k := (· + ·)) fun a b =>
    BitVec.setWidth_add a b (by decide))⟩
instance : In (up (x - y)) (Un.range (.zext 32) (Bi.range .sub A B)) :=
  ⟨up_of (Bi.range_has .sub h.has g.has) (lo_op (f := (· - ·)) (k := (· - ·)) fun a b => by
    apply BitVec.eq_of_toNat_eq
    unfold lo
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
    omega)⟩
instance : In (up (x * y)) (Un.range (.zext 32) (Bi.range .mul A B)) :=
  ⟨up_of (Bi.range_has .mul h.has g.has) (lo_op (f := (· * ·)) (k := (· * ·)) fun a b =>
    BitVec.setWidth_mul a b (by decide))⟩
instance : In (up (x &&& y)) (Un.range (.zext 32) (Bi.range .and A B)) :=
  ⟨up_of (Bi.range_has .and h.has g.has) (lo_op (f := (· &&& ·)) (k := (· &&& ·)) fun _ _ =>
    BitVec.setWidth_and)⟩
instance : In (up (x ||| y)) (Un.range (.zext 32) (Bi.range .or A B)) :=
  ⟨up_of (Bi.range_has .or h.has g.has) (lo_op (f := (· ||| ·)) (k := (· ||| ·)) fun _ _ =>
    BitVec.setWidth_or)⟩
instance {n : Nat} : In (up (x.sshiftRight n)) (Abs.fixed n (Un.range (.zext 32)
    (Bi.range .sar (Un.range (.sext 32) A) (.word n n)))) :=
  ⟨fixed_has fun e => up_of (Bi.range_has .sar (Un.range_has (.sext 32) h.has) (ofNat_has n)) (by
    unfold Un.eval Bi.eval
    dsimp only
    rw [← e, show (up x).setWidth 32 = x from lo_up' x]
    unfold lo
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi,
      decide_true, Bool.true_and, BitVec.msb_signExtend]
    by_cases g : n + i < 32
    · simp [g, show n + i < 64 by omega, show ¬ 64 ≤ i by omega,
        show ¬ 32 ≤ i by omega]
    · by_cases l : n + i < 64 <;>
        simp [g, l, show ¬ 64 ≤ i by omega, show ¬ 32 ≤ i by omega])⟩
instance {p : Bool} : In (up (cond p x y)) (A.hull B) :=
  ⟨hull_has (by cases p; exact .inr g.has; exact .inl h.has)⟩

instance : In (x.setWidth 64) A := h
instance : In (x.signExtend 64) (Un.range (.sext 32) A) := ⟨by
  have := Un.range_has (.sext 32) h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [show (up x).setWidth 32 = x from lo_up' x] at this⟩
instance {a : W64} [h : In a A] : In (up (a.setWidth 32)) (Un.range (.zext 32) A) :=
  ⟨Un.range_has (.zext 32) h.has⟩
instance : In (i32d x) (Un.range (.i2d 32) A) := ⟨by
  have := Un.range_has (.i2d 32) h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [show (up x).setWidth 32 = x from lo_up' x] at this⟩
instance : In (u32d x) (Un.range (.u2d 32) A) := ⟨by
  have := Un.range_has (.u2d 32) h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [show (up x).setWidth 32 = x from lo_up' x] at this⟩
instance : In (f2d x) (Un.range .s2d A) := ⟨by
  have := Un.range_has .s2d h.has
  unfold Un.eval at this
  dsimp only at this
  rwa [lo_up'] at this⟩
end

/-! ### Tables -/

/-- The largest code of a positive entry and the largest one of a negative entry without its sign,
for the sign bit `s`. -/
def spans (s : Nat) (f : α → W64) : List α → Nat → Nat → Nat × Nat
  | [], p, n => (p, n)
  | x::l, p, n => force (f x).toNat fun k => cond (Nat.ble k (s))
      (cond (Nat.ble k p) (spans s f l p n) (spans s f l k n))
      (force (k - s) fun k => cond (Nat.ble k n) (spans s f l p n) (spans s f l p k))

/-- The range of the entries of a table, and of the word 0 that stands for an entry outside. -/
def column (f : α → W64) (t : List α) : Abs :=
  match spans 0x8000000000000000 f t 0 0 with
  | (p, n) => cond (Nat.ble p 0x7ff0000000000000 && Nat.ble n 0x7ff0000000000000)
      (.num (-(n : Int)) p) .any

theorem spans_spec (s : Nat) (f : α → W64) : ∀ (t : List α) (p n : Nat),
    p ≤ (spans s f t p n).1 ∧ n ≤ (spans s f t p n).2 ∧ ∀ x ∈ t,
      if (f x).toNat ≤ s then (f x).toNat ≤ (spans s f t p n).1
      else (f x).toNat - s ≤ (spans s f t p n).2 := by
  intro t
  induction t with
  | nil => exact fun p n => ⟨Nat.le_refl _, Nat.le_refl _, nofun⟩
  | cons y l ih =>
    intro p n
    have step : ∃ p' n', spans s f (y::l) p n = spans s f l p' n' ∧ p ≤ p' ∧ n ≤ n' ∧
        if (f y).toNat ≤ s then (f y).toNat ≤ p' else (f y).toNat - s ≤ n' := by
      rw [spans, force_eq, force_eq]
      cases e : Nat.ble (f y).toNat (s) with
      | true =>
        simp only [Nat.ble_eq.mp e, ↓reduceIte, Bool.cond_true]
        cases g : Nat.ble (f y).toNat p with
        | true => exact ⟨p, n, Bool.cond_true .., Nat.le_refl _, Nat.le_refl _, Nat.ble_eq.mp g⟩
        | false => exact ⟨_, n, Bool.cond_false .., Nat.le_of_lt (ble_not.mp g), Nat.le_refl _,
            Nat.le_refl _⟩
      | false =>
        simp only [Nat.not_le.mpr (ble_not.mp e), ↓reduceIte, Bool.cond_false]
        cases g : Nat.ble ((f y).toNat - s) n with
        | true => exact ⟨p, n, Bool.cond_true .., Nat.le_refl _, Nat.le_refl _, Nat.ble_eq.mp g⟩
        | false => exact ⟨p, _, Bool.cond_false .., Nat.le_refl _, Nat.le_of_lt (ble_not.mp g),
            Nat.le_refl _⟩
    obtain ⟨p', n', e, hp, hn, hy⟩ := step
    rw [e]
    obtain ⟨h0, h1, h⟩ := ih p' n'
    refine ⟨Nat.le_trans hp h0, Nat.le_trans hn h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · split at hy <;> rename_i c
      · rw [ite_eq_left c]; exact Nat.le_trans hy h0
      · rw [ite_eq_right c]; exact Nat.le_trans hy h1
    · exact h x hx

theorem column_has (f : α → W64) {t : List α} {x : α} (h : x ∈ t ∨ f x = 0#64) :
    (column f t).Has (f x) := by
  obtain ⟨_, _, s⟩ := spans_spec 0x8000000000000000 f t 0 0
  unfold column
  generalize spans 0x8000000000000000 f t 0 0 = q at s
  dsimp only
  cases e : (Nat.ble q.1 0x7ff0000000000000 && Nat.ble q.2 0x7ff0000000000000) with
  | false => trivial
  | true =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at e
    have k := key_eq (f x)
    have lt := (f x).isLt
    have b : -(q.2 : Int) ≤ key (f x) ∧ key (f x) ≤ q.1 := by
      rcases h with h | h
      · have := s x h
        split at this <;> split at k <;> omega
      · rw [h] at k ⊢
        change key 0#64 = 0 at k
        rw [k]; omega
    refine ⟨nan_iff.mpr ?_, b.1, b.2⟩
    change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int)
    omega

theorem getD_mem {t : List α} {d : α} : ∀ i : Nat, t.getD i d ∈ t ∨ t.getD i d = d := by
  induction t with
  | nil => exact fun _ => .inr rfl
  | cons x l ih =>
    intro i
    cases i with
    | zero => exact .inl (List.mem_cons_self ..)
    | succ i => exact (ih i).imp (List.mem_cons_of_mem _) id

instance {m : Nat} {t : List W64} {i : BitVec m} : In (get t i) (column id t) :=
  ⟨column_has id (getD_mem i.toNat)⟩
instance {m n : Nat} {t : List (List W64)} {i : BitVec m} {j : BitVec n} :
    In (get (get t i) j) (column (get · j) t) :=
  ⟨column_has (get · j) ((getD_mem i.toNat).imp id fun e => by
    change get (get t i) j = _
    rw [show get t i = [] from e]; rfl)⟩

/-! ### Constants of the program -/

/-- The key of the word with the code `c`, moved up by `2^63`. -/
def lift (c : Nat) : Nat := cond (Nat.ble 0x8000000000000000 c) (0x10000000000000000 - c)
  (0x8000000000000000 + c)

/-- The least and the largest value of `f` from `i` on, `n` times. -/
def ends (f : Nat → Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, l, h => (l, h)
  | n+1, i, l, h => force i fun i => force (f i) fun k =>
      ends f n (i+1) (cond (Nat.ble l k) l k) (cond (Nat.ble k h) h k)

theorem ends_spec (f : Nat → Nat) : ∀ n i l h : Nat,
    (ends f n i l h).1 ≤ l ∧ h ≤ (ends f n i l h).2 ∧
      ∀ j, i ≤ j → j < i + n → (ends f n i l h).1 ≤ f j ∧ f j ≤ (ends f n i l h).2 := by
  intro n
  induction n with
  | zero => exact fun i l h => ⟨Nat.le_refl _, Nat.le_refl _, fun j a b => by omega⟩
  | succ n ih =>
    intro i l h
    rw [ends, force_eq, force_eq]
    have hl : cond (Nat.ble l (f i)) l (f i) ≤ l ∧ cond (Nat.ble l (f i)) l (f i) ≤ f i := by
      cases e : Nat.ble l (f i) with
      | true => exact ⟨Nat.le_refl _, Nat.ble_eq.mp e⟩
      | false => exact ⟨Nat.le_of_lt (ble_not.mp e), Nat.le_refl _⟩
    have hh : h ≤ cond (Nat.ble (f i) h) h (f i) ∧ f i ≤ cond (Nat.ble (f i) h) h (f i) := by
      cases e : Nat.ble (f i) h with
      | true => exact ⟨Nat.le_refl _, Nat.ble_eq.mp e⟩
      | false => exact ⟨Nat.le_of_lt (ble_not.mp e), Nat.le_refl _⟩
    obtain ⟨a, b, c⟩ := ih (i+1) (cond (Nat.ble l (f i)) l (f i)) (cond (Nat.ble (f i) h) h (f i))
    refine ⟨Nat.le_trans a hl.1, Nat.le_trans hh.1 b, fun j h0 h1 => ?_⟩
    rcases Nat.eq_or_lt_of_le h0 with rfl | h0
    · exact ⟨Nat.le_trans a hl.2, Nat.le_trans hh.2 b⟩
    · exact c j h0 (by omega)

/-- The range of the binary64 numbers with the codes `f i`, for `i` from `i` on, `n` times. -/
def codes (f : Nat → Nat) (n i : Nat) : Abs :=
  match ends (fun i => lift (f i)) n i 0xffffffffffffffff 0 with
  | (l, h) => cond (Nat.ble 0x0010000000000000 l && Nat.ble h 0xfff0000000000000)
      (.num (l - 0x8000000000000000) (h - 0x8000000000000000)) .any

theorem codes_has {f : Nat → Nat} {n i j : Nat} (h0 : i ≤ j) (h1 : j < i + n)
    (e : w = BitVec.ofNat 64 (f j)) (lt : f j < 2^64) : (codes f n i).Has w := by
  have s := (ends_spec (fun i => lift (f i)) n i 0xffffffffffffffff 0).2.2 j h0 h1
  unfold codes
  generalize ends _ _ _ _ _ = q at s
  dsimp only at s ⊢
  cases c : (Nat.ble 0x0010000000000000 q.1 && Nat.ble q.2 0xfff0000000000000) with
  | false => trivial
  | true =>
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at c
    have t : w.toNat = f j := by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
    have k := key_eq w
    rw [t] at k
    have l : (lift (f j) : Int) = 0x8000000000000000 + key w := by
      unfold lift
      cases g : Nat.ble 0x8000000000000000 (f j) with
      | true =>
        have g := Nat.ble_eq.mp g
        rw [ite_eq_left g] at k
        rw [Bool.cond_true]; omega
      | false =>
        have g := ble_not.mp g
        rw [ite_eq_right (by omega)] at k
        rw [Bool.cond_false]; omega
    refine ⟨nan_iff.mpr ?_, ?_, ?_⟩
    · change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int); omega
    · omega
    · omega

/-- The range of `n` constant bytes from the offset `off + x` on, for `x` in the range `A`. Only a
multiple of a power of 2 or a constant `x` gives anything. -/
def romRange (c : Sym.Chunk) (n off : Nat) (A : Abs) : Abs :=
  let at' (k : Nat) (a b : Int) : Abs := forceInt a fun a => forceInt b fun b =>
    cond (leb 0 a && leb (b - a) 4096 && leb (off + b * 2^k) (2^64-1) && Nat.ble n 8)
      (codes (fun i => c.piece (off + i * 2^k) n) ((b - a).toNat + 1) a.toNat) .any
  match A with
  | .step k a b => at' k a b
  | .word a b => cond (leb b a) (at' 0 a b) .any
  | _ => .any

theorem piece_eq (c : Sym.Chunk) (off n : Nat) :
    c.piece off n = c.data / 256^(off - c.off) % 256^n := by
  unfold Sym.Chunk.piece
  rw [show Nat.shiftRight c.data (8 * (off - c.off)) = c.data >>> (8 * (off - c.off)) from rfl,
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem romRange_has {c : Sym.Chunk} {n off : Nat} (h : A.Has a) :
    (romRange c n off A).Has (c.get n (BitVec.ofNat 64 off + a)) := by
  have main (k : Nat) (x y z : Int) (h0 : x ≤ z) (h1 : z ≤ y) (e : a = BitVec.ofInt 64 (z * 2^k)) :
      (cond (leb 0 x && leb (y - x) 4096 && leb (off + y * 2^k) (2^64-1) && Nat.ble n 8)
        (codes (fun i => c.piece (off + i * 2^k) n) ((y - x).toNat + 1) x.toNat) .any).Has
        (c.get n (BitVec.ofNat 64 off + a)) := by
    cases g : (leb 0 x && leb (y - x) 4096 && leb (off + y * 2^k) (2^64-1) && Nat.ble n 8) with
    | false => trivial
    | true =>
      simp only [Bool.and_eq_true, leb_iff, Nat.ble_eq] at g
      obtain ⟨⟨⟨x0, -⟩, top⟩, n8⟩ := g
      obtain ⟨m, rfl⟩ : ∃ m : Nat, z = m := ⟨z.toNat, by omega⟩
      have p : ((2^k : Nat) : Int) = 2^k := by rw [Int.natCast_pow]; rfl
      have mono := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg (2^k))
      rw [← p] at top
      rw [← p, ← Int.natCast_mul, BitVec.ofInt_natCast] at e
      rw [← Int.natCast_mul] at mono
      have ad : (BitVec.ofNat 64 off + a).toNat = off + m * 2^k := by
        rw [e, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        omega
      rw [Bool.cond_true]
      refine codes_has (j := m) ?_ ?_ ?_ ?_
      · omega
      · omega
      · unfold Sym.Chunk.get
        rw [ad, piece_eq]
      · rw [piece_eq]
        refine Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) ?_
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) n8) (by decide)
  unfold romRange
  simp only [forceInt_eq]
  split
  · obtain ⟨z, h0, h1, e⟩ := h
    exact main _ _ _ z h0 h1 e
  · rename_i x y
    cases leb y x with
    | false => trivial
    | true =>
      obtain ⟨z, h0, h1, e⟩ := h
      exact main 0 x y z h0 h1 (by rw [e, Int.pow_zero, Int.mul_one])
  · trivial

instance {c : Sym.Chunk} {n off : Nat} [h : In a A] :
    In (c.get n (BitVec.ofNat 64 off + a)) (romRange c n off A) := ⟨romRange_has h.has⟩

/-- An offset from `off` on that has `n` bytes below `off + size`. -/
def Range.Abs.inside (off size n : Nat) (A : Abs) : Bool :=
  match A.ints.nats 64 with
  | (a, b) => Nat.ble off a && Nat.ble (b + n) (off + size)

theorem In.inside {off size n : Nat} [h : In w A] (e : A.inside off size n = true) :
    off ≤ w.toNat ∧ w.toNat + n ≤ off + size := by
  have := h.has.nats
  unfold Abs.inside at e
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at e
  omega

/-! ### The tactic -/

/-- Close a goal about the range of an expression without `let`. -/
macro "in_range" : tactic => `(tactic| (
  set_option synthInstance.maxSize 100000 in
  set_option synthInstance.maxHeartbeats 200000 in
  first
    | with_reducible refine In.num64 ?_
    | with_reducible refine In.finite ?_
    | with_reducible refine In.cuts ?_
    | with_reducible refine In.num32 ?_
    | with_reducible refine In.le _ ?_
  decide +kernel))

/-- Close a goal about the range of an expression. The definitions in brackets are unfolded. -/
syntax "num64_range" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| num64_range) => `(tactic| ((try dsimp only); in_range))
  | `(tactic| num64_range [$ds:ident,*]) => `(tactic| ((try dsimp only [$[$ds:ident],*]); in_range))

end AsIf.Machine
