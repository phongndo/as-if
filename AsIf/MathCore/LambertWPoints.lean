import AsIf.MathCore.LambertWGrid
import AsIf.MathCore.RsqrtTools

/-!
The midpoints that the sweeps skip. For each of them the kernel compares `m * e^m`, from a
polynomial of degree 10, with the nearest input, runs the C program on that input, and compares its
unrounded result with `m`. The first guess needs a logarithm or a reciprocal square root of the
library. Their values are data here, and a comparison with the neighbouring midpoints determines
them, because those functions are correctly rounded.
-/

namespace AsIf.Lam
open Poly Program MathCore EFT EFT.Lane Grid
set_option exponentiation.threshold 600

local instance (w : W) : Decidable (finite w) := inferInstanceAs (Decidable (_ < _))

/-! The first guess on numbers. -/

/-- The number of a word. -/
def code (w : W) : Nat := (val w + (B:Int)).toNat

def wordOk (w : W) : Bool := decide (w.toNat % F.sign < F.inf) && Nat.ble (val w).natAbs (2^275)

theorem code_is {w : W} (h : wordOk w = true) : Is (code w) w := by
  simp only [wordOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  have := B_big
  have : 2^275 < 2^278 := by decide +kernel
  refine ⟨h.1, ?_, h.2⟩
  unfold code
  generalize 2^275 = P at *
  omega

/-- Any finite word. -/
def anyOk (w : W) : Bool := decide (w.toNat % F.sign < F.inf) && Nat.ble (val w).natAbs (2^277)

theorem code_num {w : W} (h : anyOk w = true) : Num (code w) w := by
  simp only [anyOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  have := B_big
  have : 2^277 < 2^278 := by decide +kernel
  refine ⟨h.1, ?_⟩
  unfold code
  generalize 2^277 = P at *
  omega

theorem wordOk_iff {w : W} : wordOk w = true ↔ finite w ∧ (val w).natAbs ≤ 2^275 := by
  simp only [wordOk, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq]; rfl

noncomputable def withK (w : W) (k : Nat → Bool) : Bool := frc (code w) k

theorem withK_sound {w : W} {k : Nat → Bool} (ok : wordOk w = true) (h : withK w k = true) :
    ∃ z, Is z w ∧ k z = true := ⟨_, code_is ok, by unfold withK at h; rwa [frc_eq] at h⟩

noncomputable def gapK (X : Nat) (k : Nat → Bool) : Bool :=
  withK 0x402df854#32 fun a => withK 0x33a2bb56#32 fun b => withK 0x3f800000#32 fun o => withK 0x40000000#32 fun t =>
  dfMulWK a b X fun h l => dfAddWK h l o fun h l => addK h l fun s => mulK t s k

noncomputable def edgeK (p : Nat) (k : Nat → Bool) : Bool :=
  withK 0x3e1c71c7#32 fun a => withK (fneg 0x3eaaaaab#32) fun b => withK 0x3f800000#32 fun o =>
  withK (fneg 0x3f800000#32) fun c => mulK p a fun t => addK b t fun t => mulK p t fun t => addK o t fun t =>
  mulK p t fun t => addK c t k

noncomputable def numK (X : Nat) (k : Nat → Bool) : Bool :=
  withK 0x3eb33333#32 fun a => withK 0x3fcccccd#32 fun b => withK 0x3f800000#32 fun o =>
  mulK a X fun t => addK b t fun t => mulK X t fun t => addK o t fun t => mulK X t k

noncomputable def denK (X : Nat) (k : Nat → Bool) : Bool :=
  withK 0x3e0f5c29#32 fun a => withK 0x3fb9999a#32 fun b => withK 0x40266666#32 fun c => withK 0x3f800000#32 fun o =>
  mulK a X fun t => addK b t fun t => mulK X t fun t => addK c t fun t => mulK X t fun t => addK o t k

noncomputable def plainK (X : Nat) (k : Nat → Bool) : Bool := numK X fun n => denK X fun d => divK n d k

noncomputable def farK (L M : Nat) (k : Nat → Bool) : Bool :=
  rndS 1 L M fun s => divK M L fun q => addK s q k

section
variable {X P L M : Nat} {x p l m : W} {k : Nat → Bool}

theorem gapK_sound (hx : Is X x) (h : gapK X k = true) : ∃ z, Is z (gap x) ∧ k z = true := by
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, _, u, h⟩ := dfMulWK_sound (u := ⟨0x402df854#32, 0x33a2bb56#32⟩) ⟨a, b⟩ hx h
  obtain ⟨_, _, u, h⟩ := dfAddWK_sound u o h
  obtain ⟨_, s, h⟩ := addK_sound u.hi u.lo h
  exact mulK_sound t s h

theorem edgeK_sound (hp : Is P p) (h : edgeK P k = true) : ∃ z, Is z (edge p) ∧ k z = true := by
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, c, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := mulK_sound hp a h
  obtain ⟨_, t, h⟩ := addK_sound b t h
  obtain ⟨_, t, h⟩ := mulK_sound hp t h
  obtain ⟨_, t, h⟩ := addK_sound o t h
  obtain ⟨_, t, h⟩ := mulK_sound hp t h
  exact addK_sound c t h

theorem plainK_sound (hx : Is X x) (h : plainK X k = true) : ∃ z, Is z (plain x) ∧ k z = true := by
  unfold plainK numK at h
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := mulK_sound a hx h
  obtain ⟨_, t, h⟩ := addK_sound b t h
  obtain ⟨_, t, h⟩ := mulK_sound hx t h
  obtain ⟨_, t, h⟩ := addK_sound o t h
  obtain ⟨_, n, h⟩ := mulK_sound hx t h
  unfold denK at h
  obtain ⟨_, a, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, b, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, c, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, o, h⟩ := withK_sound (by decide +kernel) h
  obtain ⟨_, t, h⟩ := mulK_sound a hx h
  obtain ⟨_, t, h⟩ := addK_sound b t h
  obtain ⟨_, t, h⟩ := mulK_sound hx t h
  obtain ⟨_, t, h⟩ := addK_sound c t h
  obtain ⟨_, t, h⟩ := mulK_sound hx t h
  obtain ⟨_, d, h⟩ := addK_sound o t h
  exact divK_sound n d h

theorem farK_sound (hl : Is L l) (hm : Is M m) (h : farK L M k = true) : ∃ z, Is z (far l m) ∧ k z = true := by
  obtain ⟨_, s, h⟩ := subK_sound hl hm h
  obtain ⟨_, q, h⟩ := divK_sound hm hl h
  exact addK_sound s q h

end

/-! The values of the library functions. -/

/-- `e^t < v/2^149` or `>` for `t = s/2^60`, with a margin. -/
def expBelow (s : Int) (v : Int) : Bool :=
  let c := Exp.cellOf (2^100) 60 s
  Exp.inCell (Exp.offset (2^100) 60 s c) && decide (0 ≤ 1551 - c/32) && decide (s.natAbs ≤ 2^67) &&
  decide (Exp.precise (2^100) 60 s c + Exp.units 1615 < v*Exp.units (1551 - c/32).toNat)
def expAbove (s : Int) (v : Int) : Bool :=
  let c := Exp.cellOf (2^100) 60 s
  Exp.inCell (Exp.offset (2^100) 60 s c) && decide (0 ≤ 1551 - c/32) && decide (s.natAbs ≤ 2^67) &&
  decide (v*Exp.units (1551 - c/32).toNat + Exp.units 1615 < Exp.precise (2^100) 60 s c)

/-- The logarithm of `x` rounds to the word `a`. -/
def logOk (x : W) (a : Nat) : Bool :=
  Nat.blt 0 a && Nat.blt a 0x7f800000 && Nat.beq (mid (a-1) % 2^90) 0 && Nat.beq (mid a % 2^90) 0 &&
  expBelow (mid (a-1)/2^90 : Nat) (val x) && expAbove (mid a/2^90 : Nat) (val x)

/-- The reciprocal square root of `v/2^149` rounds to the word `a`. -/
def rootOk (v a : Nat) : Bool :=
  Nat.blt 0 a && Nat.blt a 0x7f800000 && Nat.blt (v*mid (a-1)^2) (2^449) && Nat.blt (2^449) (v*mid a^2)

noncomputable def startK (x : W) (X a b : Nat) (k : Nat → Bool) : Bool :=
  cond (flt x (fneg 0x3ea3d70a#32))
    (wordOk x && gapK X fun g => Nat.blt B g && (rootOk (g-B) a && (wordOk (BitVec.ofNat 32 a) &&
      withK (BitVec.ofNat 32 a) fun r => mulK g r fun p => edgeK p k)))
    (cond (flt x 0x40400000#32) (wordOk x && plainK X k)
      (logOk x a && (logOk (BitVec.ofNat 32 a) b && (wordOk (BitVec.ofNat 32 a) && (wordOk (BitVec.ofNat 32 b) &&
        withK (BitVec.ofNat 32 a) fun L => withK (BitVec.ofNat 32 b) fun M => farK L M k)))))

/-- What has to be known about the two library functions. -/
structure Library (x : W) (a b : Nat) : Prop where
  root : finite (gap x) → ∀ v : Nat, val (gap x) = v → 0 < v → rootOk v a = true → as_if_rsqrtf_cr (gap x) = BitVec.ofNat 32 a
  log : logOk x a = true → as_if_logf_cr x = BitVec.ofNat 32 a
  loglog : finite (BitVec.ofNat 32 a) → logOk (BitVec.ofNat 32 a) b = true → as_if_logf_cr (BitVec.ofNat 32 a) = BitVec.ofNat 32 b

theorem startK_sound {x : W} {X a b : Nat} {k : Nat → Bool} (hx : Num X x) (lib : Library x a b)
    (h : startK x X a b k = true) : ∃ z, Is z (guess x) ∧ k z = true := by
  unfold startK at h
  unfold guess
  cases c1 : flt x (fneg 0x3ea3d70a#32) with
  | true =>
    rw [c1, cond_t] at h
    rw [cond_t]
    rw [Bool.and_eq_true] at h
    obtain ⟨g, hg, h⟩ := gapK_sound ⟨hx.fin, hx.eq, (wordOk_iff.mp h.1).2⟩ h.2
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨gB, ok, wa, h⟩ := h
    have v : val (gap x) = ((g - B : Nat) : Int) := by have := hg.eq; omega
    have r := lib.root hg.fin _ v (by omega) ok
    obtain ⟨_, hr, h⟩ := withK_sound wa h
    obtain ⟨_, hp, h⟩ := mulK_sound hg hr h
    have pos : flt 0x00000000#32 (gap x) = true := by
      rw [flt_iff (by decide) hg.fin, v, show val 0x00000000#32 = 0 by decide +kernel]
      omega
    rw [root, pos, cond_t, r]
    exact edgeK_sound hp h
  | false =>
    rw [c1, cond_f] at h
    rw [cond_f]
    cases c2 : flt x 0x40400000#32 with
    | true =>
      rw [c2, cond_t] at h
      rw [cond_t]
      rw [Bool.and_eq_true] at h
      exact plainK_sound ⟨hx.fin, hx.eq, (wordOk_iff.mp h.1).2⟩ h.2
    | false =>
      rw [c2, cond_f] at h
      rw [cond_f]
      simp only [Bool.and_eq_true] at h
      obtain ⟨l1, l2, wa, wb, h⟩ := h
      obtain ⟨_, ha, h⟩ := withK_sound wa h
      obtain ⟨_, hb, h⟩ := withK_sound wb h
      rw [lib.log l1, lib.loglog ha.fin l2]
      exact farK_sound ha hb h

/-! The skipped midpoints. -/

/-- `m * e^m / 2^(c/32)` for `m = Z/2^80`, in units of `2^-1780/10!`. -/
def image (Z c : Int) : Int := Z*Exp.precise (2^80) 60 Z c

/-- A skipped midpoint, `n` places after the first of its walk. `x` is the input next to `m * e^m`, and `a` and `b`
are the words that its first guess takes from the library. With `x = 0` no input is near, because
`m * e^m` lies between two multiples of `10! * 2^a`. -/
structure Item where
  n : Nat
  x : Nat
  a : Nat
  b : Nat

/-- The numbers next to `P` are not multiples of the spacing. -/
noncomputable def farOk (P : Int) (e : Nat) : Bool :=
  forceNat (3628800*2^e) fun S => Nat.ble (S*(2^25+1)) (4*P.natAbs) && Nat.ble P.natAbs (S*2^25) && forceNat (P.natAbs % S) fun q =>
  Nat.ble S (4*q) && Nat.ble (4*q) (3*S)

/-- The computed value lies above (`up`) or below the midpoint. -/
noncomputable def sideK (x : W) (X a b : Nat) (Z : Int) (up : Bool) : Bool :=
  startK x X a b fun w => stepsK X (fun h l => cond up (decide (2*(B:Int) + Z*2^69 < ((Nat.add h l : Nat) : Int)))
    (decide (((Nat.add h l : Nat) : Int) < 2*(B:Int) + Z*2^69))) (steps 0#32 (count x)) w B

noncomputable def nearOk (hard : List W) (Z P K : Int) (i : Item) : Bool :=
  forceWord (BitVec.ofNat 32 i.x) fun x => decide (0 ≤ 1631 - K) && (anyOk x &&
  forceInt (val x*Exp.units (1631 - K).toNat) fun V => Nat.ble ((P - V).natAbs*2^30) P.natAbs &&
  (hard.contains x || forceNat (code x) fun X => forceInt (Z.natAbs*Exp.units 1615) fun E =>
    cond (decide (P < V)) (decide (P + E < V) && sideK x X i.a i.b Z true)
      (decide (V + E < P) && sideK x X i.a i.b Z false)))

noncomputable def itemOk (hard : List W) (Z : Int) (i : Item) : Bool :=
  forceInt (Exp.cellOf (2^80) 60 Z) fun c => Exp.inCell (Exp.offset (2^80) 60 Z c) &&
  forceInt (image Z c) fun P => cond (Nat.beq i.x 0) (farOk P i.a) (nearOk hard Z P (c/32) i)

/-- What an item says. -/
inductive Known (hard : List W) (Z c : Int) (i : Item) : Prop where
  | far (S : Nat) (hS : S = 3628800*2^i.a) (big : S*(2^25+1) ≤ 4*(image Z c).natAbs)
      (top : (image Z c).natAbs ≤ S*2^25)
      (lo : S ≤ 4*((image Z c).natAbs % S)) (hi : 4*((image Z c).natAbs % S) ≤ 3*S)
  | near (x : W) (hx : x = BitVec.ofNat 32 i.x) (fx : finite x) (hK : 0 ≤ 1631 - c/32)
      (close : (image Z c - val x*Exp.units (1631 - c/32).toNat).natAbs*2^30 ≤ (image Z c).natAbs)
      (side : x ∈ hard ∨ (Library x i.a i.b →
        (image Z c + Z.natAbs*Exp.units 1615 < val x*Exp.units (1631 - c/32).toNat ∧
          Z*2^69 < val (final x).hi + val (final x).lo) ∨
        (val x*Exp.units (1631 - c/32).toNat + Z.natAbs*Exp.units 1615 < image Z c ∧
          val (final x).hi + val (final x).lo < Z*2^69)))

theorem sideK_sound {x : W} {X a b : Nat} {Z : Int} {up : Bool} (hx : Num X x) (lib : Library x a b)
    (h : sideK x X a b Z up = true) : cond up (decide (Z*2^69 < val (final x).hi + val (final x).lo))
      (decide (val (final x).hi + val (final x).lo < Z*2^69)) = true := by
  obtain ⟨w, hw, h⟩ := startK_sound hx lib h
  have z : Is B 0x00000000#32 := is_word (by decide +kernel)
  obtain ⟨h', l', t, h⟩ := stepsK_sound hx _ (u := ⟨guess x, 0x00000000#32⟩) ⟨hw, z⟩ h
  change Two h' l' (final x) at t
  have e1 := t.hi.eq
  have e2 := t.lo.eq
  have s : ((Nat.add h' l' : Nat) : Int) = (h':Int) + l' := Int.natCast_add h' l'
  rw [s] at h
  generalize Z*2^69 = T at *
  generalize (B:Int) = C at *
  cases up with
  | true =>
    rw [cond_t, decide_eq_true_eq] at h ⊢
    omega
  | false =>
    rw [cond_f, decide_eq_true_eq] at h ⊢
    omega

theorem itemOk_sound {hard : List W} {Z : Int} {i : Item} (h : itemOk hard Z i = true) :
    ∃ c : Int, Exp.inCell (Exp.offset (2^80) 60 Z c) = true ∧ Known hard Z c i := by
  simp only [itemOk, forceInt_eq, Bool.and_eq_true] at h
  obtain ⟨cell, h⟩ := h
  refine ⟨_, cell, ?_⟩
  generalize Exp.cellOf (2^80) 60 Z = c at *
  cases t : Nat.beq i.x 0 with
  | true =>
    rw [t, cond_t] at h
    simp only [farOk, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    exact .far _ rfl h.1.1 h.1.2 h.2.1 h.2.2
  | false =>
    rw [t, cond_f] at h
    simp only [nearOk, forceWord_eq, forceInt_eq, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq,
      decide_eq_true_eq] at h
    obtain ⟨hK, ok, close, h⟩ := h
    generalize hx : BitVec.ofNat 32 i.x = x at *
    refine .near x hx.symm (code_num ok).fin hK close ?_
    rcases h with h | h
    · exact .inl (List.contains_iff_mem.mp h)
    · right
      intro lib
      generalize val x*Exp.units (1631 - c/32).toNat = V at *
      generalize (Z.natAbs:Int)*Exp.units 1615 = E at *
      cases u : decide (image Z c < V) with
      | true =>
        rw [u, cond_t, Bool.and_eq_true, decide_eq_true_eq] at h
        have s := sideK_sound (code_num ok) lib h.2
        rw [cond_t, decide_eq_true_eq] at s
        exact .inl ⟨h.1, s⟩
      | false =>
        rw [u, cond_f, Bool.and_eq_true, decide_eq_true_eq] at h
        have s := sideK_sound (code_num ok) lib h.2
        rw [cond_f, decide_eq_true_eq] at s
        exact .inr ⟨h.1, s⟩

/-! Inputs whose last iterate is a midpoint. Its two words add to a tie then, which no side decides. -/

/-- The input, its result, and the words that the first guess takes from the library. -/
structure Tie where
  x : W
  y : W
  a : Nat
  b : Nat

noncomputable def tieOk (t : Tie) : Bool :=
  anyOk t.x && (wordOk t.y && (decide (val t.y ≠ 0) &&
  forceNat (code t.x) fun X => forceNat (code t.y) fun Y =>
    startK t.x X t.a t.b fun w => stepsK X (fun h l => addK h l fun z => Nat.beq z Y) (steps 0#32 (count t.x)) w B))

theorem tieOk_sound {t : Tie} (lib : Library t.x t.a t.b) (h : tieOk t = true) : outcome t.x = t.y := by
  simp only [tieOk, forceNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ox, oy, ne, h⟩ := h
  have hx := code_num ox
  have hy := code_is oy
  obtain ⟨w, hw, h⟩ := startK_sound hx lib h
  have z : Is B 0x00000000#32 := is_word (by decide +kernel)
  obtain ⟨h', l', u, h⟩ := stepsK_sound hx _ (u := ⟨guess t.x, 0x00000000#32⟩) ⟨hw, z⟩ h
  change Two h' l' (final t.x) at u
  obtain ⟨s, hs, e⟩ := addK_sound u.hi u.lo h
  change Is s (outcome t.x) at hs
  have e := Nat.eq_of_beq_eq_true e
  subst e
  have v : val (outcome t.x) = val t.y := by
    have a := hs.eq
    have b := hy.eq
    generalize (B:Int) = C at *
    omega
  exact word_eq hs.fin hy.fin v (by rw [v]; exact ne)

/-- The items `i, ..., i+n-1` of a walk. A block of the sweep may pass the end of the walk, and a skipped lane
there is no midpoint of it. -/
noncomputable def Walk.items (r : Walk) (hard : List W) (l : List Item) (i n : Nat) : Bool :=
  ((l.drop i).take n).all fun j => decide (r.hi ≤ r.lo + (j.n : Int)) ||
    forceInt (r.point (r.lo + (j.n : Int))) fun Z => itemOk hard Z j

theorem Walk.items_join {r : Walk} {hard : List W} {l : List Item} {i n j m k : Nat}
    (h : r.items hard l i n = true) (g : r.items hard l j m = true) (ej : j = i+n) (ek : k = n+m) :
    r.items hard l i k = true := by
  subst ej ek
  unfold Walk.items at *
  rw [List.take_add, List.all_append, h, List.drop_drop, g]
  rfl

/-- **What the points prove.** -/
theorem Walk.of_items {r : Walk} {hard : List W} {l : List Item} (names : r.skip = l.map Item.n)
    (h : r.items hard l 0 l.length = true) {s : Int} (lo : r.lo ≤ s) (hi : s < r.hi)
    (hs : (s - r.lo).toNat ∈ r.skip) : ∃ (c : Int) (i : Item),
    Exp.inCell (Exp.offset (2^80) 60 (r.point s) c) = true ∧ Known hard (r.point s) c i := by
  rw [names] at hs
  obtain ⟨j, hj, e⟩ := List.mem_map.mp hs
  unfold Walk.items at h
  rw [List.drop_zero, List.take_length] at h
  have h := List.all_eq_true.mp h j hj
  rw [Bool.or_eq_true, decide_eq_true_eq, forceInt_eq, show r.lo + (j.n : Int) = s by omega] at h
  obtain ⟨c, a, b⟩ := itemOk_sound (h.resolve_left (by omega))
  exact ⟨c, j, a, b⟩

/-! The table of hard cases. -/

/-- `m * e^m < v/2^149` for `m = Z/2^80`, with a margin. -/
def imageBelow (Z v : Int) : Bool :=
  let c := Exp.cellOf (2^80) 60 Z
  Exp.inCell (Exp.offset (2^80) 60 Z c) && decide (0 ≤ 1631 - c/32) &&
  decide (image Z c + Z.natAbs*Exp.units 1615 < v*Exp.units (1631 - c/32).toNat)
def imageAbove (Z v : Int) : Bool :=
  let c := Exp.cellOf (2^80) 60 Z
  Exp.inCell (Exp.offset (2^80) 60 Z c) && decide (0 ≤ 1631 - c/32) &&
  decide (v*Exp.units (1631 - c/32).toNat + Z.natAbs*Exp.units 1615 < image Z c)

/-- The input `x` lies between the numbers `m * e^m` of the midpoints around `y`. -/
def entryOk (p : W × W) : Bool :=
  let n := p.2.toNat % 2^31
  Nat.blt 0 n && Nat.blt n 0x7f800000 && Nat.beq (mid (n-1) % 2^70) 0 && Nat.beq (mid n % 2^70) 0 &&
  decide (finite p.1) && decide ((mid n/2^70 : Nat) ≤ 2^87) &&
  cond (decide (2^31 ≤ p.2.toNat))
    (decide (val p.1 < 0) && imageBelow (-(mid n/2^70 : Nat)) (val p.1) && imageAbove (-(mid (n-1)/2^70 : Nat)) (val p.1))
    (decide (0 < val p.1) && imageBelow (mid (n-1)/2^70 : Nat) (val p.1) && imageAbove (mid n/2^70 : Nat) (val p.1))

theorem entries_ok : hardPairs.all entryOk = true := by decide +kernel

end AsIf.Lam
