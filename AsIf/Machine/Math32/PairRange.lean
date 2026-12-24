import AsIf.Machine.Math32.Errors
import AsIf.MathCore.Source

/-!
Interval arithmetic for pairs of floats. `twoSum`, `fastSum`, `addPair`, `addWord`, `mulPair` and
`mulWord` follow the code of the functions `asif_df_*` step by step, with the rules of Errors.lean
for the error terms. The kernel evaluates them, for example to show that a product is not zero.
-/

namespace AsIf.Machine.Range32

open AsIf.MathCore
open Range (forceInt forceInt_eq)

/-- `k A`, with the ends of `A` as literals, so that the kernel computes them once. -/
def share {α : Type} (A : Abs) (k : Abs → α) : α :=
  match A with
  | .any => k .any
  | .num a b => forceInt a fun a => forceInt b fun b => k (.num a b)

theorem share_eq {α : Type} (A : Abs) (k : Abs → α) : share A k = k A := by
  cases A <;> simp only [share, forceInt_eq]

/-- An interval for each part of a pair. -/
structure Pair where
  hi : Abs
  lo : Abs

abbrev Pair.Has (P : Pair) (r : DF) : Prop := P.hi.Has r.hi ∧ P.lo.Has r.lo

def Pair.use {α : Type} (P : Pair) (k : Abs → Abs → α) : α :=
  match P with
  | ⟨A, B⟩ => share A fun A => share B fun B => k A B

theorem Pair.use_eq {α : Type} (P : Pair) (k : Abs → Abs → α) : P.use k = k P.hi P.lo := by
  cases P
  simp only [use, share_eq]

variable {A B : Abs} {P Q : Pair} {a b : W} {p q : DF}

/-- `asif_df_fast2sum`. No order between the operands is needed. -/
def fastSum (A B : Abs) : Pair :=
  share A fun A => share B fun B => share (addRange A B) fun S =>
    share (sumError A B S (subRange S A)) fun E => ⟨S, E⟩

theorem fastSum_has (ha : A.Has a) (hb : B.Has b) :
    (fastSum A B).Has (asif_df_fast2sum a b) := by
  have s := addRange_has ha hb
  have e := sumError_has ha hb s (subRange_has s ha) rfl
  simp only [fastSum, share_eq]
  exact ⟨s, e⟩

def twoSum (A B : Abs) : Pair :=
  share A fun A => share B fun B => share (addRange A B) fun S => share (subRange S A) fun V =>
    share (addRange (backError A S V (subRange S V)) (sumError A B S V)) fun E => ⟨S, E⟩

theorem twoSum_has (ha : A.Has a) (hb : B.Has b) : (twoSum A B).Has (asif_df_2sum a b) := by
  have s := addRange_has ha hb
  have v := subRange_has s ha
  have e := addRange_has (backError_has ha s v (subRange_has s v)) (sumError_has ha hb s v rfl)
  simp only [twoSum, share_eq]
  exact ⟨s, e⟩

def addWord (P : Pair) (B : Abs) : Pair :=
  P.use fun H L => (twoSum H B).use fun S T => fastSum S (addRange T L)

theorem addWord_has (hp : P.Has p) (hb : B.Has b) : (addWord P B).Has (asif_df_add_f p b) := by
  have s := twoSum_has hp.1 hb
  have r := fastSum_has s.1 (addRange_has s.2 hp.2)
  simp only [addWord, Pair.use_eq]
  exact r

def addPair (P Q : Pair) : Pair :=
  P.use fun A B => Q.use fun C D => (twoSum A C).use fun S E => (twoSum B D).use fun T F =>
    (fastSum S (addRange E T)).use fun U G => fastSum U (addRange G F)

theorem addPair_has (hp : P.Has p) (hq : Q.Has q) : (addPair P Q).Has (asif_df_add p q) := by
  have s := twoSum_has hp.1 hq.1
  have t := twoSum_has hp.2 hq.2
  have u := fastSum_has s.1 (addRange_has s.2 t.1)
  have r := fastSum_has u.1 (addRange_has u.2 t.2)
  simp only [addPair, Pair.use_eq]
  exact r

def mulPair (P Q : Pair) : Pair :=
  P.use fun A B => Q.use fun C D => share (mulRange A C) fun S =>
    fastSum S (fmaRange A D (fmaRange B C (prodError A C S)))

theorem mulPair_has (hp : P.Has p) (hq : Q.Has q) : (mulPair P Q).Has (asif_df_mul p q) := by
  have s := mulRange_has hp.1 hq.1
  have r := fastSum_has s
    (fmaRange_has hp.1 hq.2 (fmaRange_has hp.2 hq.1 (prodError_has hp.1 hq.1 s rfl)))
  simp only [mulPair, Pair.use_eq, share_eq]
  exact r

def mulWord (P : Pair) (B : Abs) : Pair :=
  P.use fun A L => share B fun B => share (mulRange A B) fun S =>
    fastSum S (fmaRange L B (prodError A B S))

theorem mulWord_has (hp : P.Has p) (hb : B.Has b) : (mulWord P B).Has (asif_df_mul_f p b) := by
  have s := mulRange_has hp.1 hb
  have r := fastSum_has s (fmaRange_has hp.2 hb (prodError_has hp.1 hb s rfl))
  simp only [mulWord, Pair.use_eq, share_eq]
  exact r

/-- The interval of one word. -/
def point (w : W) : Abs := one w.toNat w.toNat

theorem point_has (w : W) : (point w).Has w := one_has (Nat.le_refl _) (Nat.le_refl _)

/-- The intervals of one pair. -/
def only (d : DF) : Pair := ⟨point d.hi, point d.lo⟩

theorem only_has (d : DF) : (only d).Has d := ⟨point_has _, point_has _⟩

theorem within_set {x : W} {S T : Span} (h : Span.Is x S) (e : Span.minus S T = []) :
    Span.Is x T := by
  have m := Span.mem_minus x.toNat S T
  rw [e, show Span.mem x.toNat S = true from h, Bool.true_and] at m
  unfold Span.Is
  cases g : Span.mem x.toNat T with
  | true => rfl
  | false => rw [g] at m; cases m

theorem is_one {w : W} {a b : Nat} : Span.Is w [(a, b)] ↔ a ≤ w.toNat ∧ w.toNat ≤ b := by
  unfold Span.Is Span.mem Span.mem
  rw [Bool.or_false, Span.within_iff]

/-- `+0` is not in the interval. -/
def Abs.nonzero (A : Abs) : Bool := (Span.minus A.span [(1, 0xffffffff)]).isEmpty

theorem Abs.Has.nonzero (h : A.Has a) (p : A.nonzero = true) : Span.Is a [(1, 0xffffffff)] :=
  within_set h.span (List.isEmpty_iff.mp p)

end AsIf.Machine.Range32
