import AsIf.Machine.InRange
import AsIf.Machine.Convert
import AsIf.Machine.Memory
import AsIf.Machine.Sound.Base

/-!
A pass over a program of the symbolic executor that removes the conditions which follow from ranges:
"this is no NaN", "this is not 0" and "this offset is inside of the constants". It follows the
ranges of `Range.lean` through the definitions, and it learns from each test on the way. `strip_wp`
says that what is left suffices.

The pass is a function that the kernel evaluates. A range that it does not know is `any`, so it may
leave a condition that holds, and never drops one that does not follow.
-/

namespace AsIf.Machine.Sym

open AsIf.Math64 Range

/-- What does not change on the way: the constants, and a range for result `k` of the function `g`
from the ranges of its arguments. -/
structure Known where
  rom : Chunk
  res : Nat → Nat → List Abs → Abs := fun _ _ _ => .any

/-- What is known at a point: ranges and definitions by their number. All numbers in `defs` and in
its nodes are below `next`. -/
structure Facts where
  ranges : Map Abs
  defs : Map Node
  next : Nat

namespace Facts

def range (F : Facts) (i : Nat) : Abs :=
  match F.ranges.get i with
  | some A => A
  | none => .any

def val (F : Facts) : Val → Abs
  | .const n => .word n n
  | .image _ | .mix _ _ => .any
  | .node i => F.range i
  | .plus i o => Bi.range .add (F.range i) (.word o o)

end Facts

/-- The number of bytes that `load` reads bounds the word. -/
def loaded (n : Nat) : Abs := cond (Nat.ble n 8) (.word 0 (256^n - 1)) .any

def Node.range (K : Known) (F : Facts) : Node → Abs
  | .un o a => o.range (F.val a)
  | .bi o a b => o.range (F.val a) (F.val b)
  | .tr o a b c => o.range (F.val a) (F.val b) (F.val c)
  | .load n _ => loaded n
  | .rom n off i => romRange K.rom n off (F.range i)
  | .app g k l => K.res g k (l.map F.val)

/-- The condition follows from the ranges. -/
def Need.known (K : Known) (F : Facts) : Need → Bool
  | .num64 a => (F.val a).nums.isSome
  | .num32 a => (F.val a).le .single
  | .nonzero a => Nat.blt 0 ((F.val a).ints.nats 64).1
  | .table n off i => (Bi.range .add (.word off off) (F.range i)).inside K.rom.off K.rom.size n
  | _ => false

/-! ### Tests -/

/-- Both ranges hold. -/
def meet : Abs → Abs → Abs
  | .num a b, .num c d => .num (most a c) (least b d)
  | .word a b, .word c d =>
    cond (leb 0 a && leb b (2^64-1) && leb 0 c && leb d (2^64-1)) (.word (most a c) (least b d))
      (.word c d)
  | A, .any => A
  | _, B => B

/-- `i` is below `n`, for all definitions that a value uses. -/
def Val.lt (n : Nat) : Val → Bool
  | .const _ | .image _ => true
  | .node i | .plus i _ | .mix i _ => Nat.blt i n

def Node.lt (n : Nat) : Node → Bool
  | .un _ a | .load _ a => a.lt n
  | .bi _ a b => a.lt n && b.lt n
  | .tr _ a b c => a.lt n && b.lt n && c.lt n
  | .rom _ _ i => Nat.blt i n
  | .app _ _ l => l.all (Val.lt n)

/-- The number whose code without the sign is at most `b`. -/
def around (b : Nat) : Abs := cond (Nat.ble b 0x7ff0000000000000) (.num (-b) b) .any

/-- `v` is in the range `A` too. This also says something about the operands of `v`. -/
def Facts.also : Nat → Facts → Val → Abs → Facts
  | 0, F, _, _ => F
  | n+1, F, v, A =>
    match v with
    | .node i =>
      let G := { F with ranges := F.ranges.put i (some (meet (F.range i) A)) }
      match F.defs.get i with
      | some (.un .dabs a) => G.also n a (around (A.ints.nats 64).2)
      | some (.bi .and a (.const m)) =>
        cond (Nat.beq m 0x7fffffffffffffff) (G.also n a (around (A.ints.nats 64).2)) G
      | some (.bi .shr x (.const k)) => cond (Nat.blt k 64)
          (G.also n x (.word ((A.ints.nats 64).1 * 2^k) ((A.ints.nats 64).2 * 2^k + (2^k - 1)))) G
      | some (.un (.zext w) x) =>
        cond (Nat.ble w 64 && Nat.blt ((F.val x).ints.nats 64).2 (2^w)) (G.also n x A) G
      | _ => G
    | .plus i o => match A.ints.nats 64 with
      | (a, b) => F.also n (.node i) (.word ((a:Int) - o) (b - o))
    | _ => F

/-- The value of a number is above or below these. -/
def above (a : Int) : Abs := .num a top
def under (b : Int) : Abs := .num (-top) b

/-- Two more ranges. -/
def Facts.both (n : Nat) (F : Facts) (a : Val) (A : Abs) (b : Val) (B : Abs) : Facts :=
  (F.also n a A).also n b B

/-- What follows if the value `v` is not 0 (`t`) or 0. -/
def Facts.learn : Nat → Facts → Val → Bool → Facts
  | 0, F, _, _ => F
  | n+1, F, .node i, t =>
    match F.defs.get i with
    | some (.bi .dlt a b) => cond t
        (F.both n a (under (match (F.val b).nums with | some (_, h) => h - 1 | none => top - 1))
          b (above (match (F.val a).nums with | some (l, _) => l + 1 | none => 1 - top)))
        (match (F.val a).nums, (F.val b).nums with
          | some (_, h), some (l, _) => F.both n a (above l) b (under h)
          | _, _ => F)
    | some (.bi .dle a b) => cond t
        (F.both n a (under (match (F.val b).nums with | some (_, h) => h | none => top))
          b (above (match (F.val a).nums with | some (l, _) => l | none => -top)))
        (match (F.val a).nums, (F.val b).nums with
          | some (_, h), some (l, _) => F.both n a (above (l+1)) b (under (h-1))
          | _, _ => F)
    | some (.bi .duno a b) => cond t F (F.both n a (.num (-top) top) b (.num (-top) top))
    | some (.bi .or a b) => cond t F ((F.learn n a false).learn n b false)
    | some (.bi .and a b) => cond t ((F.learn n a true).learn n b true) F
    | some (.bi .xor a (.const c)) =>
      cond (Nat.beq c 1 && Nat.ble ((F.val a).ints.nats 64).2 1) (F.learn n a (!t)) F
    | some (.bi .eq a (.const 0)) =>
      cond (t || Nat.ble ((F.val a).ints.nats 64).2 1) (F.learn n a (!t)) F
    | some (.bi .eq a b) => cond t (F.both n a (F.val b) b (F.val a)) F
    | some (.bi .ult a b) => cond t
        (F.both n a (.word 0 (((F.val b).ints.nats 64).2 - 1 : Nat))
          b (.word (((F.val a).ints.nats 64).1 + 1 : Nat) (2^64-1 : Nat)))
        (F.both n a (.word ((F.val b).ints.nats 64).1 (2^64-1 : Nat))
          b (.word 0 ((F.val a).ints.nats 64).2))
    | some (.un (.zext w) a) =>
      cond (Nat.ble w 64 && Nat.blt ((F.val a).ints.nats 64).2 (2^w)) (F.learn n a t) F
    | _ => F
  | _, F, _, _ => F

/-! ### The pass -/

/-- Definition `i` has the range `A`, and it is `nd`. -/
def Facts.set (F : Facts) (i : Nat) (A : Abs) (nd : Option Node) : Facts :=
  match Nat.ble F.next i, nd with
  | true, some nd => ⟨F.ranges.put i (some A), F.defs.put i (cond (nd.lt i) (some nd) none), i+1⟩
  | true, none => ⟨F.ranges.put i (some A), F.defs.put i none, i+1⟩
  | false, _ => ⟨F.ranges.put i (some A), Map.empty 7, i+1⟩

/-- How deep `learn` and `also` look. -/
def looks : Nat := 12

def strip (K : Known) (F : Facts) : Prog → Prog
  | .bind i nd k => .bind i nd (strip K (F.set i (nd.range K F) (some nd)) k)
  | .need p k => cond (p.known K F) (strip K F k) (.need p (strip K F k))
  | .test c yes no =>
    .test c (strip K (F.learn looks c true) yes) (strip K (F.learn looks c false) no)
  | .any i r k => .any i r (strip K (F.set i .any none) k)
  | .peek i n a k => .peek i n a (strip K (F.set i .any none) k)
  | .put n a v k => .put n a v (strip K F k)
  | .heap g l i r k => .heap g l i r k
  | .stop e => .stop e
  | .quit => .quit
  | .fail off => .fail off

/-! ### Soundness -/

variable {X : Ctx} {ρ : Defs} {K : Known} {F : Facts} {A B : Abs} {x y : W64}

/-- Each word is in its range. -/
def Each : List Abs → List W64 → Prop
  | A::As, w::ws => A.Has w ∧ Each As ws
  | [], [] => True
  | _, _ => False

structure Known.Ok (X : Ctx) (K : Known) : Prop where
  rom : X.rom = K.rom
  res : ∀ g k As l, Each As l → (K.res g k As).Has (X.fn g k l)

structure Facts.Ok (X : Ctx) (ρ : Defs) (F : Facts) : Prop where
  ranges : ∀ {i A}, F.ranges.get i = some A → A.Has (ρ i)
  defs : ∀ {i nd}, F.defs.get i = some nd → nd.lt F.next = true ∧ i < F.next ∧ ρ i = nd.eval X ρ

namespace Facts.Ok

theorem range_has (h : F.Ok X ρ) (i : Nat) : (F.range i).Has (ρ i) := by
  unfold Facts.range
  split
  · exact h.ranges ‹_›
  · trivial

theorem val_has (h : F.Ok X ρ) (v : Val) : (F.val v).Has (v.eval X.base ρ) := by
  cases v with
  | const n => exact ofNat_has n
  | image | mix => trivial
  | node i => exact h.range_has i
  | plus i o => exact Bi.range_has .add (h.range_has i) (ofNat_has o)

theorem each (h : F.Ok X ρ) : ∀ l : List Val, Each (l.map F.val) (l.map (·.eval X.base ρ))
  | [] => trivial
  | v::l => ⟨h.val_has v, h.each l⟩

theorem node_has (h : F.Ok X ρ) (k : K.Ok X) (nd : Node) : (nd.range K F).Has (nd.eval X ρ) := by
  cases nd with
  | un o a => exact Un.range_has o (h.val_has a)
  | bi o a b => exact Bi.range_has o (h.val_has a) (h.val_has b)
  | tr o a b c => exact Tr.range_has o (h.val_has a) (h.val_has b) (h.val_has c)
  | load n a =>
    unfold Node.range Node.eval loaded
    dsimp only
    cases e : Nat.ble n 8 with
    | false => trivial
    | true =>
      have lt := Mem.read_lt X.mem (a.eval X.base ρ).toNat n
      have p : 256^n ≤ 256^8 := Nat.pow_le_pow_right (by decide) (Nat.ble_eq.mp e)
      refine ⟨X.mem.read (a.eval X.base ρ).toNat n, by omega, ?_, (BitVec.ofInt_natCast _ _).symm⟩
      have : ((256^n : Nat) : Int) = 256^n := by rw [Int.natCast_pow]; rfl
      omega
  | rom n off i =>
    unfold Node.range Node.eval
    dsimp only
    rw [k.rom]
    exact romRange_has (h.range_has i)
  | app g j l => exact k.res g j _ _ (h.each l)

theorem known (h : F.Ok X ρ) (k : K.Ok X) {p : Need} (e : p.known K F = true) : p.holds X ρ := by
  cases p with
  | num64 a =>
    obtain ⟨⟨l, m⟩, g⟩ := Option.isSome_iff_exists.mp e
    exact ((h.val_has a).nums g).1
  | num32 a => exact (h.val_has a).le (B := .single) e
  | nonzero a =>
    have g := (h.val_has a).nats.1
    have e := Nat.ble_eq.mp e
    intro z
    rw [z] at g
    change _ ≤ 0 at g
    omega
  | table n off i =>
    have : In (BitVec.ofNat 64 off + ρ i) (Bi.range .add (.word off off) (F.range i)) :=
      ⟨Bi.range_has .add (ofNat_has off) (h.range_has i)⟩
    have := In.inside (w := BitVec.ofNat 64 off + ρ i) e
    unfold Need.holds
    rw [k.rom]
    exact this
  | can | apart | pre => cases e

end Facts.Ok

theorem meet_has (h : A.Has x) (g : B.Has x) : (meet A B).Has x := by
  have big (a b c d : Int) (h : (Abs.word a b).Has x) (g : (Abs.word c d).Has x) (a0 : 0 ≤ a)
      (b1 : b ≤ 2^64-1) (c0 : 0 ≤ c) (d1 : d ≤ 2^64-1) :
      (Abs.word (most a c) (least b d)).Has x := by
    obtain ⟨y, y0, y1, ey⟩ := h
    obtain ⟨z, z0, z1, ez⟩ := g
    have e : y = z := by
      have := congrArg BitVec.toNat (ey.symm.trans ez)
      rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at this
      omega
    subst e
    refine ⟨y, most_le y0 z0, ?_, ey⟩
    unfold least
    cases leb b d
    · exact z1
    · exact y1
  unfold meet
  split
  · rename_i a b c d
    refine ⟨h.1, most_le h.2.1 g.2.1, ?_⟩
    unfold least
    cases leb b d
    · exact g.2.2
    · exact h.2.2
  · rename_i a b c d
    cases e : (leb 0 a && leb b (2^64-1) && leb 0 c && leb d (2^64-1)) with
    | false => exact g
    | true =>
      simp only [Bool.and_eq_true, leb_iff] at e
      exact big a b c d h g e.1.1.1 e.1.1.2 e.1.2 e.2
  · exact h
  · exact g

theorem around_has {b : Nat} (h : x.toNat % 2^63 ≤ b) : (around b).Has x := by
  unfold around
  cases e : Nat.ble b 0x7ff0000000000000 with
  | false => trivial
  | true =>
    have e := Nat.ble_eq.mp e
    have k := key_abs x
    refine ⟨nan_iff.mpr ?_, ?_, ?_⟩
    · change (-0x7ff0000000000000 : Int) ≤ _ ∧ _ ≤ (0x7ff0000000000000 : Int); omega
    · omega
    · omega

theorem setWidth_setWidth_of_lt {w : Nat} (l : x.toNat < 2^w) :
    (x.setWidth w).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt x.isLt]

namespace Facts.Ok

theorem put (h : F.Ok X ρ) {i : Nat} (g : A.Has (ρ i)) :
    ({ F with ranges := F.ranges.put i (some A) } : Facts).Ok X ρ where
  ranges e := by
    rcases Map.get_of_put e with ⟨e', e⟩ | ⟨-, e⟩
    · rw [e', ← Option.some.inj e]; exact g
    · exact h.ranges e
  defs e := h.defs e

theorem also : ∀ (n : Nat) {F : Facts} {v : Val} {A : Abs}, F.Ok X ρ →
    A.Has (v.eval X.base ρ) → (F.also n v A).Ok X ρ
  | 0, _, _, _, h, _ => h
  | n+1, F, v, A, h, g => by
    cases v with
    | const | image | mix => exact h
    | plus i o =>
      have b := g.nats
      refine also n (v := .node i) h ?_
      refine ⟨(ρ i + BitVec.ofNat 64 o).toNat - o, ?_, ?_, ?_⟩
      · exact Int.sub_le_sub_right (Int.ofNat_le.mpr b.1) _
      · exact Int.sub_le_sub_right (Int.ofNat_le.mpr b.2) _
      · change ρ i = _
        rw [Int.sub_eq_add_neg, BitVec.ofInt_add, ← ofInt_toNat, BitVec.ofInt_neg,
          BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
    | node i =>
      change A.Has (ρ i) at g
      have G := h.put (meet_has (h.range_has i) g)
      have b := g.nats
      unfold Facts.also
      dsimp only
      split
      · rename_i a e
        have e := (h.defs e).2.2
        refine also n G (around_has ?_)
        rw [← abs_toNat, show dabs (a.eval X.base ρ) = ρ i from e.symm]
        exact b.2
      · rename_i a m e
        have e := (h.defs e).2.2
        cases c : Nat.beq m 0x7fffffffffffffff with
        | false => exact G
        | true =>
          cases Nat.eq_of_beq_eq_true c
          refine also n G (around_has ?_)
          rw [← abs_toNat, show dabs (a.eval X.base ρ) = ρ i from e.symm]
          exact b.2
      · rename_i x k e
        have e := (h.defs e).2.2
        cases c : Nat.blt k 64 with
        | false => exact G
        | true =>
          have c : k < 64 := Nat.ble_eq.mp c
          refine also n G ?_
          have e : (ρ i).toNat = (x.eval X.base ρ).toNat / 2^k := by
            rw [e]
            change (x.eval X.base ρ >>> ((BitVec.ofNat 64 k).toNat % 64)).toNat = _
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_trans c (by decide)), Nat.mod_eq_of_lt c]
          have p : 0 < 2^k := Nat.pow_pos (by decide)
          have t := Nat.div_add_mod (x.eval X.base ρ).toNat (2^k)
          have m := Nat.mod_lt (x.eval X.base ρ).toNat p
          have l := Nat.mul_le_mul_right (2^k) b.1
          have u := Nat.mul_le_mul_right (2^k) b.2
          rw [← e, Nat.mul_comm] at t
          have q : ((2^k : Nat) : Int) = 2^k := by rw [Int.natCast_pow]; rfl
          refine ⟨(x.eval X.base ρ).toNat, ?_, ?_, ofInt_toNat _⟩ <;>
            rw [← q, ← Int.natCast_mul] <;> omega
      · rename_i w x e
        have e := (h.defs e).2.2
        cases c : (Nat.ble w 64 && Nat.blt ((F.val x).ints.nats 64).2 (2^w)) with
        | false => exact G
        | true =>
          rw [Bool.and_eq_true] at c
          have lt : ((F.val x).ints.nats 64).2 < 2^w := Nat.ble_eq.mp c.2
          have l := (h.val_has x).nats.2
          refine also n G ?_
          have : x.eval X.base ρ = ρ i := by
            rw [e]
            exact (setWidth_setWidth_of_lt (Nat.lt_of_le_of_lt l lt)).symm
          rwa [this]
      · exact G

theorem both (n : Nat) (h : F.Ok X ρ) {a b : Val} (ha : A.Has (a.eval X.base ρ))
    (hb : B.Has (b.eval X.base ρ)) : (F.both n a A b B).Ok X ρ :=
  (h.also n ha).also n hb

end Facts.Ok

theorem above_has {n : Int} (h : isNaN64 x = false) (l : n ≤ key x) : (above n).Has x :=
  ⟨h, l, (nan_iff.mp h).2⟩

theorem under_has {n : Int} (h : isNaN64 x = false) (l : key x ≤ n) : (under n).Has x :=
  ⟨h, (nan_iff.mp h).1, l⟩

/-- `a ^ 1` for a flag `a`. -/
theorem flips {t : Bool} (l : x.toNat ≤ 1) (h : cond t (x ^^^ 1#64 ≠ 0#64) (x ^^^ 1#64 = 0#64)) :
    cond (!t) (x ≠ 0#64) (x = 0#64) := by
  have e : x = 0#64 ∨ x = 1#64 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with l | l
    · exact .inl (BitVec.eq_of_toNat_eq l)
    · exact .inr (BitVec.eq_of_toNat_eq l)
  rcases e with rfl | rfl <;> cases t
  · exact absurd h (by decide)
  · rfl
  · exact (by decide : (1#64) ≠ 0#64)
  · exact absurd rfl h

/-- A flag that is not 0 is true. -/
theorem flag_eq {b t : Bool} (h : cond t (bit64 b ≠ 0#64) (bit64 b = 0#64)) : b = t := by
  cases b <;> cases t <;> first | rfl | exact absurd h (by decide) | exact absurd rfl h

namespace Facts.Ok

theorem learn : ∀ (n : Nat) {F : Facts} {v : Val} {t : Bool}, F.Ok X ρ →
    cond t (v.eval X.base ρ ≠ 0#64) (v.eval X.base ρ = 0#64) → (F.learn n v t).Ok X ρ
  | 0, _, _, _, h, _ => h
  | n+1, F, v, t, h, g => by
    cases v with
    | const | image | mix | plus => exact h
    | node i =>
      change cond t (ρ i ≠ 0#64) (ρ i = 0#64) at g
      unfold Facts.learn
      split
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        have g : dlt (a.eval X.base ρ) (b.eval X.base ρ) = t := flag_eq g
        cases t with
        | true =>
          obtain ⟨na, nb, l⟩ := dlt_key.mp g
          refine h.both n (under_has na ?_) (above_has nb ?_)
          · split
            · have := ((h.val_has b).nums ‹_›).2.2; omega
            · have := (nan_iff.mp nb).2; omega
          · split
            · have := ((h.val_has a).nums ‹_›).2.1; omega
            · have := (nan_iff.mp na).1; omega
        | false =>
          rw [Bool.cond_false]
          split
          · have p := (h.val_has a).nums ‹_›
            have q := (h.val_has b).nums ‹_›
            have l : ¬ key (a.eval X.base ρ) < key (b.eval X.base ρ) := fun l => by
              rw [dlt_key.mpr ⟨p.1, q.1, l⟩] at g; cases g
            exact h.both n (above_has p.1 (by omega)) (under_has q.1 (by omega))
          · exact h
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        have g : dle (a.eval X.base ρ) (b.eval X.base ρ) = t := flag_eq g
        cases t with
        | true =>
          obtain ⟨na, nb, l⟩ := dle_key.mp g
          refine h.both n (under_has na ?_) (above_has nb ?_)
          · split
            · have := ((h.val_has b).nums ‹_›).2.2; omega
            · exact (nan_iff.mp na).2
          · split
            · have := ((h.val_has a).nums ‹_›).2.1; omega
            · exact (nan_iff.mp nb).1
        | false =>
          rw [Bool.cond_false]
          split
          · have p := (h.val_has a).nums ‹_›
            have q := (h.val_has b).nums ‹_›
            have l : ¬ key (a.eval X.base ρ) ≤ key (b.eval X.base ρ) := fun l => by
              rw [dle_key.mpr ⟨p.1, q.1, l⟩] at g; cases g
            exact h.both n (above_has p.1 (by omega)) (under_has q.1 (by omega))
          · exact h
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        have g : (isNaN64 (a.eval X.base ρ) || isNaN64 (b.eval X.base ρ)) = t := flag_eq g
        cases t with
        | true => exact h
        | false =>
          rw [Bool.or_eq_false_iff] at g
          exact h.both n ⟨g.1, nan_iff.mp g.1⟩ ⟨g.2, nan_iff.mp g.2⟩
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        cases t with
        | true => exact h
        | false =>
          have g := BitVec.or_eq_zero_iff.mp g
          exact learn n (learn n h (t := false) g.1) (t := false) g.2
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        cases t with
        | false => exact h
        | true =>
          refine learn n (learn n h (t := true) fun z => g ?_) (t := true) fun z => g ?_
          · change a.eval X.base ρ &&& b.eval X.base ρ = 0#64
            rw [z, BitVec.zero_and]
          · change a.eval X.base ρ &&& b.eval X.base ρ = 0#64
            rw [z, BitVec.and_zero]
      · rename_i a c e
        rw [(h.defs e).2.2] at g
        cases l : (Nat.beq c 1 && Nat.ble ((F.val a).ints.nats 64).2 1) with
        | false => exact h
        | true =>
          rw [Bool.and_eq_true] at l
          cases Nat.eq_of_beq_eq_true l.1
          have l := Nat.le_trans (h.val_has a).nats.2 (Nat.ble_eq.mp l.2)
          exact learn n h (flips l g)
      · rename_i a e
        rw [(h.defs e).2.2] at g
        have g : (a.eval X.base ρ == 0#64) = t := flag_eq g
        cases t with
        | true => exact learn n h (t := false) (eq_of_beq g)
        | false =>
          cases l : Nat.ble ((F.val a).ints.nats 64).2 1 with
          | false => exact h
          | true => exact learn n h (t := true) (ne_of_beq_false g)
      · rename_i a b _ e
        rw [(h.defs e).2.2] at g
        have g : (a.eval X.base ρ == b.eval X.base ρ) = t := flag_eq g
        cases t with
        | false => exact h
        | true =>
          have g := eq_of_beq g
          exact h.both n (g ▸ h.val_has b) (g ▸ h.val_has a)
      · rename_i a b e
        rw [(h.defs e).2.2] at g
        have g : BitVec.ult (a.eval X.base ρ) (b.eval X.base ρ) = t := flag_eq g
        have p := (h.val_has a).nats
        have q := (h.val_has b).nats
        have la := (a.eval X.base ρ).isLt
        have lb := (b.eval X.base ρ).isLt
        cases t with
        | true =>
          have g : (a.eval X.base ρ).toNat < (b.eval X.base ρ).toNat := of_decide_eq_true g
          exact h.both n (of_nats (Nat.zero_le _) (by omega)) (of_nats (by omega) (by omega))
        | false =>
          have g : ¬ (a.eval X.base ρ).toNat < (b.eval X.base ρ).toNat := of_decide_eq_false g
          exact h.both n (of_nats (by omega) (by omega)) (of_nats (Nat.zero_le _) (by omega))
      · rename_i w a e
        rw [(h.defs e).2.2] at g
        cases c : (Nat.ble w 64 && Nat.blt ((F.val a).ints.nats 64).2 (2^w)) with
        | false => exact h
        | true =>
          rw [Bool.and_eq_true] at c
          have lt : ((F.val a).ints.nats 64).2 < 2^w := Nat.ble_eq.mp c.2
          have s : (Node.un (.zext w) a).eval X ρ = a.eval X.base ρ :=
            setWidth_setWidth_of_lt (Nat.lt_of_le_of_lt (h.val_has a).nats.2 lt)
          rw [s] at g
          exact learn n h g
      · exact h

end Facts.Ok

/-! A new definition does not change what the old ones say. -/

theorem Val.eval_set {B w : W64} {ρ : Defs} {n i : Nat} (le : n ≤ i) :
    ∀ v : Val, v.lt n = true → v.eval B (ρ.set i w) = v.eval B ρ := by
  have old {j : Nat} (h : Nat.blt j n = true) : ρ.set i w j = ρ j := by
    have h : j < n := Nat.ble_eq.mp h
    unfold Defs.set
    cases e : Nat.beq j i with
    | false => rfl
    | true => have := Nat.eq_of_beq_eq_true e; omega
  intro v h
  cases v with
  | const | image => rfl
  | node j | plus j _ | mix j _ => unfold Val.eval; dsimp only; rw [old h]

theorem Node.eval_set {w : W64} {n i : Nat} (le : n ≤ i) (nd : Node) (h : nd.lt n = true) :
    nd.eval X (ρ.set i w) = nd.eval X ρ := by
  cases nd <;> simp only [Node.lt, Bool.and_eq_true] at h
  case un => simp only [Node.eval, Val.eval_set le _ h]
  case bi => simp only [Node.eval, Val.eval_set le _ h.1, Val.eval_set le _ h.2]
  case tr =>
    simp only [Node.eval, Val.eval_set le _ h.1.1, Val.eval_set le _ h.1.2, Val.eval_set le _ h.2]
  case load => simp only [Node.eval, Val.eval_set le _ h]
  case rom =>
    have := Val.eval_set (B := 0#64) (ρ := ρ) (w := w) le (.node _) h
    simp only [Val.eval] at this
    simp only [Node.eval, this]
  case app =>
    simp only [Node.eval]
    congr 1
    exact List.map_congr_left fun v m => Val.eval_set le v (List.all_eq_true.mp h v m)

theorem Val.lt_mono {n m : Nat} (le : n ≤ m) : ∀ v : Val, v.lt n = true → v.lt m = true := by
  intro v h
  cases v with
  | const | image => rfl
  | node | plus | mix => exact Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp h) le)

theorem Node.lt_mono {n m : Nat} (le : n ≤ m) (nd : Node) (h : nd.lt n = true) :
    nd.lt m = true := by
  cases nd <;> simp only [Node.lt, Bool.and_eq_true] at h ⊢
  case un | load => exact Val.lt_mono le _ h
  case bi => exact ⟨Val.lt_mono le _ h.1, Val.lt_mono le _ h.2⟩
  case tr => exact ⟨⟨Val.lt_mono le _ h.1.1, Val.lt_mono le _ h.1.2⟩, Val.lt_mono le _ h.2⟩
  case rom => exact Nat.ble_eq.mpr (Nat.le_trans (Nat.ble_eq.mp h) le)
  case app => exact List.all_eq_true.mpr fun v m => Val.lt_mono le v (List.all_eq_true.mp h v m)

theorem Defs.set_self (ρ : Defs) (i : Nat) (w : W64) : ρ.set i w i = w := by
  unfold Defs.set; rw [Nat.beq_refl, Bool.cond_true]

theorem Defs.set_other {ρ : Defs} {i j : Nat} (w : W64) (h : j ≠ i) : ρ.set i w j = ρ j := by
  unfold Defs.set
  cases e : Nat.beq j i with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem Facts.Ok.set (h : F.Ok X ρ) {i : Nat} {nd : Option Node} (g : A.Has x)
    (e : ∀ n, nd = some n → x = n.eval X ρ) : (F.set i A nd).Ok X (ρ.set i x) := by
  have r : ∀ {j B}, (F.ranges.put i (some A)).get j = some B → B.Has (ρ.set i x j) := by
    intro j B m
    rcases Map.get_of_put m with ⟨e', m⟩ | ⟨ne, m⟩
    · rw [e', Defs.set_self, ← Option.some.inj m]; exact g
    · rw [Defs.set_other _ ne]; exact h.ranges m
  have old (le : F.next ≤ i) {j : Nat} {n : Node} (ne : j ≠ i) (m : F.defs.get j = some n) :
      n.lt (i+1) = true ∧ j < i+1 ∧ ρ.set i x j = n.eval X (ρ.set i x) := by
    obtain ⟨a, b, c⟩ := h.defs m
    refine ⟨n.lt_mono (by omega) a, by omega, ?_⟩
    rw [Defs.set_other _ ne, c, Node.eval_set le n a]
  unfold Facts.set
  split
  · rename_i n le
    have le := Nat.ble_eq.mp le
    refine ⟨r, fun {j m} f => ?_⟩
    rcases Map.get_of_put f with ⟨rfl, f⟩ | ⟨ne, f⟩
    · cases l : n.lt j with
      | false => rw [l] at f; cases f
      | true =>
        rw [l] at f
        cases f
        refine ⟨n.lt_mono (Nat.le_succ _) l, Nat.lt_succ_self _, ?_⟩
        rw [Defs.set_self, e n rfl, Node.eval_set (Nat.le_refl _) n l]
    · exact old le ne f
  · rename_i le
    have le := Nat.ble_eq.mp le
    refine ⟨r, fun {j m} f => ?_⟩
    rcases Map.get_of_put f with ⟨-, f⟩ | ⟨ne, f⟩
    · cases f
    · exact old le ne f
  · exact ⟨r, fun f => by rw [Map.get_empty] at f; cases f⟩

/-- **What `strip` leaves suffices.** `F` holds for the definitions at the start. -/
theorem strip_wp {Q : Exit → Defs → Prop} (k : K.Ok X) : ∀ (p : Prog) {F : Facts} {ρ : Defs},
    F.Ok X ρ → (strip K F p).wp X Q ρ → p.wp X Q ρ
  | .bind i nd p, F, ρ, h, w =>
    strip_wp k p (h.set (h.node_has k nd) fun n e => by rw [← Option.some.inj e]) w
  | .need n p, F, ρ, h, w => by
    unfold strip at w
    cases e : n.known K F with
    | true => rw [e] at w; exact ⟨h.known k e, strip_wp k p h w⟩
    | false => rw [e] at w; exact ⟨w.1, strip_wp k p h w.2⟩
  | .test c yes no, F, ρ, h, w => by
    unfold strip Prog.wp at w
    unfold Prog.wp
    cases e : (c.eval X.base ρ == 0#64) with
    | true =>
      rw [e] at w
      exact strip_wp k no (h.learn looks (t := false) (eq_of_beq e)) w
    | false =>
      rw [e] at w
      exact strip_wp k yes (h.learn looks (t := true) (ne_of_beq_false e)) w
  | .any i r p, F, ρ, h, w => fun b fits =>
    strip_wp k p (h.set (A := .any) trivial fun n e => by cases e) (w b fits)
  | .stop _, _, _, _, w | .quit, _, _, _, w | .fail _, _, _, _, w => w
  | .peek .., _, _, _, w | .put .., _, _, _, w | .heap .., _, _, _, w => False.elim w

end AsIf.Machine.Sym
