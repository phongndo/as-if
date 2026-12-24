import AsIf.Machine.Math32.PairRange
import AsIf.Machine.Math32.Reflect

/-!
# `asif_lgamma_sinpi_half_df` is not zero

The logarithm of the reflection formula of `lgammaf` needs `sin(pi r) > 0`. Here `r` is in `[2^-24,
1/2]`. The code of `asif_mc_sincos_reduced` takes a multiple `j` of `pi/64` from its argument. The
kernel evaluates intervals of the rest for each `j` that the argument can give.
-/

namespace AsIf.Machine.Math32.Sine

open AsIf.MathCore Range32
open Range (leb leb_iff)

/-- The table index for the rounded quotient `jf`, and whether it was negative. -/
def index (jf : W) : W × W :=
  let j : W := (toInt jf)
  let neg_j : W := 0#32
  let (j, neg_j) :=
    cond (BitVec.slt j 0#32)
      (let j := (-j)
      let neg_j := 1#32
      (j, neg_j))
      ((j, neg_j))
  let j :=
    cond (BitVec.slt 32#32 j)
      (let j := 32#32
      j)
      (j)
  (j, neg_j)

/-- `sin(j pi/64)` from the table. -/
def sine (jf : W) : DF :=
  let j := (index jf).1
  let sj : DF := (DF.mk (at1 ASIF_SIN64_HI j) (at1 ASIF_SIN64_LO j))
  cond ((index jf).2 != 0) ⟨fneg sj.hi, fneg sj.lo⟩ sj

def cosine (jf : W) : DF :=
  let j := (index jf).1
  (DF.mk (at1 ASIF_COS64_HI j) (at1 ASIF_COS64_LO j))

/-- The sine and the cosine of `r + m pi/64`, with those of `-m pi/64`. -/
def core (r : DF) (m : W) (sj cj : DF) : DF × DF :=
  let d : DF := asif_df_add r (asif_df_mul_f (DF.mk 0x3d490fdb#32 0xb0bbbd2e#32) m)
  let d2 : DF := asif_df_mul d d
  let sp : DF := asif_df_add_f (DF.mk 0x3c088889#32 0xafeeeeef#32) (fmul d2.hi 0xb9500d01#32)
  let sp : DF := asif_df_add (DF.mk 0xbe2aaaab#32 0x31aaaaab#32) (asif_df_mul sp d2)
  let sd : DF := asif_df_add d (asif_df_mul (asif_df_mul d d2) sp)
  let cp : DF := asif_df_add_f (DF.mk 0x3d2aaaab#32 0xb0aaaaab#32) (fmul d2.hi 0xbab60b61#32)
  let cp : DF := asif_df_add (DF.mk 0xbf000000#32 0#32) (asif_df_mul cp d2)
  let cd : DF := asif_df_add (DF.mk 0x3f800000#32 0#32) (asif_df_mul d2 cp)
  (asif_df_add (asif_df_mul sj cd) (asif_df_mul cj sd),
    asif_df_add (asif_df_mul cj cd) (asif_df_mul (DF.mk (fneg sj.hi) (fneg sj.lo)) sd))

theorem source (r : DF) : asif_mc_sincos_reduced r =
    core r (fneg (rintf (fmul r.hi 0x41a2f983#32))) (sine (rintf (fmul r.hi 0x41a2f983#32)))
      (cosine (rintf (fmul r.hi 0x41a2f983#32))) := by
  unfold asif_mc_sincos_reduced core sine cosine index
  generalize rintf (fmul r.hi 0x41a2f983#32) = jf
  dsimp only

/-- `core` with intervals. -/
def range (R : Range32.Pair) (m : W) (sj cj : DF) : Range32.Pair × Range32.Pair :=
  (addPair R (mulWord (only ⟨0x3d490fdb#32, 0xb0bbbd2e#32⟩) (point m))).use fun D D' =>
  (mulPair ⟨D, D'⟩ ⟨D, D'⟩).use fun E E' =>
  (addPair ⟨D, D'⟩ (mulPair (mulPair ⟨D, D'⟩ ⟨E, E'⟩) (addPair (only ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩)
    (mulPair (addWord (only ⟨0x3c088889#32, 0xafeeeeef#32⟩) (mulRange E (point 0xb9500d01#32)))
      ⟨E, E'⟩)))).use fun S S' =>
  (addPair (only ⟨0x3f800000#32, 0#32⟩) (mulPair ⟨E, E'⟩ (addPair (only ⟨0xbf000000#32, 0#32⟩)
    (mulPair (addWord (only ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩) (mulRange E (point 0xbab60b61#32)))
      ⟨E, E'⟩)))).use fun C C' =>
  (addPair (mulPair (only sj) ⟨C, C'⟩) (mulPair (only cj) ⟨S, S'⟩),
    addPair (mulPair (only cj) ⟨C, C'⟩) (mulPair (only ⟨fneg sj.hi, fneg sj.lo⟩) ⟨S, S'⟩))

theorem range_has {R : Range32.Pair} {r : DF} (h : R.Has r) (m : W) (sj cj : DF) :
    (range R m sj cj).1.Has (core r m sj cj).1 ∧ (range R m sj cj).2.Has (core r m sj cj).2 := by
  have d := addPair_has h (mulWord_has (only_has ⟨0x3d490fdb#32, 0xb0bbbd2e#32⟩) (point_has m))
  have e := mulPair_has d d
  have s := addPair_has d (mulPair_has (mulPair_has d e)
    (addPair_has (only_has ⟨0xbe2aaaab#32, 0x31aaaaab#32⟩) (mulPair_has
      (addWord_has (only_has ⟨0x3c088889#32, 0xafeeeeef#32⟩)
        (mulRange_has e.1 (point_has 0xb9500d01#32))) e)))
  have c := addPair_has (only_has ⟨0x3f800000#32, 0#32⟩) (mulPair_has e
    (addPair_has (only_has ⟨0xbf000000#32, 0#32⟩) (mulPair_has
      (addWord_has (only_has ⟨0x3d2aaaab#32, 0xb0aaaaab#32⟩)
        (mulRange_has e.1 (point_has 0xbab60b61#32))) e)))
  have a := addPair_has (mulPair_has (only_has sj) c) (mulPair_has (only_has cj) s)
  have b := addPair_has (mulPair_has (only_has cj) c)
    (mulPair_has (only_has ⟨fneg sj.hi, fneg sj.lo⟩) s)
  simp only [range, Pair.use_eq]
  exact ⟨a, b⟩

/-- `f` holds for each integer that the first float of the angle can give. -/
def turns (H : Abs) (f : W → Bool) : Bool :=
  match (mulRange H (point 0x41a2f983#32)).inner with
  | some (x, y) => leb 1 x && leb 0 (nearestInt (num x) (2^149)) &&
      (List.range (nearestInt (num y) (2^149)).toNat.succ).all fun n =>
        !leb (nearestInt (num x) (2^149)) n || f (ofInteger n false)
  | none => false

theorem turns_sound {H : Abs} {h : W} {f : W → Bool} (hh : H.Has h) (t : turns H f = true) :
    f (rintf (fmul h 0x41a2f983#32)) = true := by
  have v := mulRange_has hh (point_has 0x41a2f983#32)
  generalize fmul h 0x41a2f983#32 = w at v ⊢
  unfold turns at t
  generalize mulRange H (point 0x41a2f983#32) = V at v t
  split at t
  · rename_i x y i
    rw [Bool.and_eq_true, Bool.and_eq_true, leb_iff, leb_iff, List.all_eq_true] at t
    obtain ⟨⟨x1, x0⟩, all⟩ := t
    obtain ⟨fin, l, u⟩ := v.inner i
    have sign : w.toNat < 2^31 := by
      cases V with
      | any => cases i
      | num a b =>
        have e : a = x := by
          unfold Abs.inner at i
          dsimp only at i
          cases g : leb (1 - top) a && leb b (top - 1) with
          | true => rw [g, Bool.cond_true] at i; cases i; rfl
          | false => rw [g, Bool.cond_false] at i; cases i
        have k := v.2.1
        rw [e, key_eq] at k
        split at k <;> omega
    have l := rintf_mono _ _ l
    have u := rintf_mono _ _ u
    have e : rintf w = ofInteger (nearestInt (EFT.Lane.val w) (2^149)) false := by
      unfold rintf integral
      have fin : w.toNat % EFT.Lane.F.sign < EFT.Lane.F.inf := fin
      rw [ite_eq_left fin,
        decide_eq_false (show ¬ EFT.Lane.F.sign ≤ w.toNat from Nat.not_le.mpr sign)]
    rw [e]
    generalize nearestInt (EFT.Lane.val w) (2^149) = n at l u ⊢
    have c : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (Int.le_trans x0 l)
    have g : (!leb (nearestInt (num x) (2^149)) (n.toNat : Int) ||
        f (ofInteger (n.toNat : Int) false)) = true :=
      all n.toNat (List.mem_range.mpr (Nat.lt_succ_of_le (Int.toNat_le_toNat u)))
    rw [c, leb_iff.mpr l] at g
    exact g
  · cases t

/-- The angle for `r` from `a` to `b`, and for `1/2 - r`. -/
def angle (A : Abs) : Range32.Pair := mulWord (only ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) A

def low (a b : Nat) : Bool := (angle (one a b)).use fun H L => turns H fun jf =>
  (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).1.hi.nonzero

def high (a b : Nat) : Bool := (angle (subRange (point 0x3f000000#32) (one a b))).use fun H L =>
  turns H fun jf => (range ⟨H, L⟩ (fneg jf) (sine jf) (cosine jf)).2.hi.nonzero

variable {r : W} {a b : Nat}

theorem low_sound (h : low a b = true) (h0 : a ≤ r.toNat) (h1 : r.toNat ≤ b) :
    Span.Is (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ r)).1.hi
      [(1, 0xffffffff)] := by
  have t := mulWord_has (only_has ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩) (one_has h0 h1)
  unfold low angle at h
  rw [Pair.use_eq] at h
  have h := turns_sound t.1 h
  rw [source]
  exact (range_has t _ _ _).1.1.nonzero h

theorem high_sound (h : high a b = true) (h0 : a ≤ r.toNat) (h1 : r.toNat ≤ b) :
    Span.Is (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩
      (fsub 0x3f000000#32 r))).2.hi [(1, 0xffffffff)] := by
  have t := mulWord_has (only_has ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩)
    (subRange_has (point_has 0x3f000000#32) (one_has h0 h1))
  unfold high angle at h
  rw [Pair.use_eq] at h
  have h := turns_sound t.1 h
  rw [source]
  exact (range_has t _ _ _).2.1.nonzero h

/-- `f` for the intervals from `a` on, with these last elements. -/
def sweep (f : Nat → Nat → Bool) : Nat → List Nat → Bool
  | _, [] => true
  | a, b::l => f a b && sweep f (b+1) l

def stop : Nat → List Nat → Nat
  | a, [] => a
  | _, b::l => stop (b+1) l

theorem sweep_sound {f : Nat → Nat → Bool} {p : Prop} {n : Nat}
    (one : ∀ a b, f a b = true → a ≤ n → n ≤ b → p) : ∀ (l : List Nat) (a : Nat),
    sweep f a l = true → a ≤ n → n < stop a l → p
  | [], _, _, h0, h1 => absurd h1 (Nat.not_lt.mpr h0)
  | b::l, a, h, h0, h1 => by
    rw [sweep, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge b n with g | g
    · exact sweep_sound one l (b+1) h.2 g h1
    · exact one a b h.1 h0 g

/-- Below `1/128`: one interval for each power of two. -/
def binades : List Nat := (List.range 17).map fun i => 0x33ffffff + 0x800000 * i

/-- Up to `1/4`: `1/64` for each. -/
def steps : List Nat := [0x3cbfffff, 0x3d1fffff, 0x3d5fffff, 0x3d8fffff, 0x3dafffff, 0x3dcfffff,
  0x3defffff, 0x3e07ffff, 0x3e17ffff, 0x3e27ffff, 0x3e37ffff, 0x3e47ffff, 0x3e57ffff, 0x3e67ffff,
  0x3e77ffff, 0x3e800000]

def wide : List Nat := [0x3e9fffff, 0x3ebfffff, 0x3edfffff, 0x3effffff]

theorem not_zero (h : Span.Is r [(0x33800000, 0x3f000000)]) :
    Span.Is (asif_lgamma_sinpi_half_df r).hi [(1, 0xffffffff)] := by
  have b := is_one.mp h
  unfold asif_lgamma_sinpi_half_df
  cases e : fle r 0x3e800000#32 with
  | true =>
    have g := is_one.mp (h.yes (T := [(0x33800000, 0x3e800000)]) (c := .test .fle 0x3e800000 []) rfl
      (by decide +kernel) e)
    show Span.Is (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩ r)).1.hi _
    rcases Nat.lt_or_ge r.toNat 0x3c000000 with s | s
    · exact sweep_sound (fun _ _ => low_sound) binades 0x33800000 (by decide +kernel) g.1
        (Nat.lt_of_lt_of_le s (by decide +kernel))
    · exact sweep_sound (fun _ _ => low_sound) steps 0x3c000000 (by decide +kernel) s
        (Nat.lt_of_le_of_lt g.2 (by decide +kernel))
  | false =>
    have g := is_one.mp (h.no (T := [(0x3e800001, 0x3f000000)]) (c := .test .fle 0x3e800000 []) rfl
      (by decide +kernel) e)
    show Span.Is (asif_mc_sincos_reduced (asif_df_mul_f ⟨0x40490fdb#32, 0xb3bbbd2e#32⟩
      (fsub 0x3f000000#32 r))).2.hi _
    rcases Nat.lt_or_ge r.toNat 0x3f000000 with s | s
    · exact sweep_sound (fun _ _ => high_sound) wide 0x3e800001 (by decide +kernel) g.1
        (Nat.lt_of_lt_of_le s (by decide +kernel))
    · rw [show r = 0x3f000000#32 from BitVec.eq_of_toNat_eq (Nat.le_antisymm g.2 s)]
      unfold Span.Is
      decide +kernel

/-- For `lgammaf`, with the conditions on `x` as a `cond`, so that `word_cases` can use it on each
path. -/
theorem reflected (x : W) : Span.Is (cond (BitVec.ule 0xbf000000#32 x &&
      BitVec.ult x 0xcb000000#32 && (BitVec.ult x 0xbf800000#32 || !feq (floorf x) x))
    (asif_lgamma_sinpi_half_df (fabsf (fsub x (floorf (fadd x 0x3f000000#32))))).hi 1#32)
      [(1, 0xffffffff)] := by
  cases c : BitVec.ule 0xbf000000#32 x && BitVec.ult x 0xcb000000#32 &&
      (BitVec.ult x 0xbf800000#32 || !feq (floorf x) x) with
  | false => rw [Bool.cond_false]; unfold Span.Is; decide +kernel
  | true =>
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
    obtain ⟨⟨c0, c1⟩, c2⟩ := c
    have c0 : 0xbf000000 ≤ x.toNat := of_decide_eq_true c0
    have c1 : x.toNat < 0xcb000000 := of_decide_eq_true c1
    rw [Bool.cond_true]
    exact not_zero (Reflect.distance (is_one.mpr ⟨c0, by omega⟩)
      (c2.imp (fun h => of_decide_eq_true h) id))

end AsIf.Machine.Math32.Sine
