import AsIf.Float.Packed
import AsIf.Float.Sweep
import AsIf.Float.Fast32

/-!
Rounding midpoints of a logarithm, checked from the side of the results. A logarithm varies slowly, so
a binade of results has far fewer midpoints than inputs. The input whose logarithm is midpoint `t` is a
geometric progression `X(t)`. The checker walks through it in blocks. In a block `X` is a number times
one packed table, so all its midpoints cost two products. It proves that no input lies close to `X(t)`,
except those it lists.
-/

namespace AsIf.Cross
open Packed Sweep

set_option exponentiation.threshold 300

/-! Lanes have 128 bits. The table has 60 fractional bits and a position has 39. -/

/-! The table of powers. -/

/-- Lane `i` of the table: `2^60*q^i` rounded down in every step. The factors for `2^j` lanes come
in the order of falling `j`, in units of `2^-60`. -/
def lane : List Nat → Nat → Nat
  | [], _ => 2^60
  | q::l, i => if i < 2^l.length then lane l i else q*lane l (i - 2^l.length)/2^60

/-- A bound for all lanes. -/
def top : List Nat → Nat
  | [] => 2^60
  | q::l => max (top l) (q*top l/2^60)

/-- No product overflows its lane. -/
def roomy : List Nat → Bool
  | [] => true
  | q::l => Nat.blt (q*top l) (2^128) && roomy l

theorem lane_le (l : List Nat) (i : Nat) : lane l i ≤ top l := by
  induction l generalizing i with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    unfold lane top
    split
    · exact Nat.le_trans (ih _) (Nat.le_max_left _ _)
    · exact Nat.le_trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (ih _))) (Nat.le_max_right _ _)

/-- Shift every lane to the right. -/
theorem pack_shift {f : Nat → Nat} {n : Nat} (h : ∀ i < n, f i < 2^128) :
    pack 128 f n >>> 60 &&& (2^68-1)*pack 128 (fun _ => 1) n = pack 128 (fun i => f i/2^60) n := by
  have hd : ∀ i < n, f i/2^60 < 2^68 := fun i hi => by
    have := h i hi
    omega
  rw [← pack_const]
  apply Nat.eq_of_testBit_eq
  intro j
  have hb := Nat.mod_lt j (show 0 < 128 by decide)
  rw [← Nat.div_add_mod j 128, Nat.testBit_and, Nat.testBit_shiftRight,
    testBit_pack (fun _ _ => by omega) hb, testBit_pack (fun i hi => Nat.lt_trans (hd i hi) (by decide)) hb,
    Nat.testBit_two_pow_sub_one]
  by_cases c : j % 128 < 68
  · rw [show 60 + (128*(j/128) + j%128) = 128*(j/128) + (j%128 + 60) by omega,
      testBit_pack h (by omega), Nat.testBit_div_two_pow]
    simp only [c, decide_true, Bool.and_true]
    cases decide (j/128 < n) <;> simp
  · simp only [c, decide_false, Bool.and_false]
    by_cases i : j/128 < n
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hd _ i) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    · simp [i]

/-- Build the table and the number with 1 in every lane. -/
noncomputable def grow {α : Type} : List Nat → (Nat → Nat → α) → α
  | [], f => f 1 (2^60)
  | q::l, f => grow l fun o t => forceNat (Nat.shiftRight (Nat.mul q t) 60) fun p =>
      forceNat (Nat.land p (Nat.mul (2^68-1) o)) fun p =>
      forceNat (128*2^l.length) fun n =>
      forceNat (Nat.add o (Nat.shiftLeft o n)) fun o =>
      forceNat (Nat.add t (Nat.shiftLeft p n)) fun t => f o t

theorem grow_eq {α : Type} (l : List Nat) (f : Nat → Nat → α) (h : roomy l = true) :
    grow l f = f (pack 128 (fun _ => 1) (2^l.length)) (pack 128 (lane l) (2^l.length)) := by
  induction l generalizing f with
  | nil => simp [grow, pack, lane]
  | cons q l ih =>
    simp only [roomy, Bool.and_eq_true, Nat.blt_eq] at h
    rw [grow, ih _ h.2]
    simp only [forceNat_eq]
    have bound : ∀ i < 2^l.length, q*lane l i < 2^128 := fun i _ =>
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (lane_le l i)) h.1
    have e : Nat.land (Nat.shiftRight (Nat.mul q (pack 128 (lane l) (2^l.length))) 60)
        (Nat.mul (2^68-1) (pack 128 (fun _ => 1) (2^l.length))) =
        pack 128 (fun i => q*lane l i/2^60) (2^l.length) := by
      rw [← pack_shift bound, pack_mul]
      rfl
    rw [e, List.length_cons, Nat.pow_succ 2 l.length, Nat.mul_two, pack_append, pack_append]
    have lo : pack 128 (lane (q::l)) (2^l.length) = pack 128 (lane l) (2^l.length) :=
      pack_congr fun i hi => by rw [lane, ite_eq_left hi]
    have hi : pack 128 (fun i => lane (q::l) (2^l.length+i)) (2^l.length) =
        pack 128 (fun i => q*lane l i/2^60) (2^l.length) :=
      pack_congr fun i _ => by rw [lane, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    rw [lo, hi]
    congr 1
    · change _ + pack _ _ _ <<< _ = _
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
    · change _ + pack _ _ _ <<< _ = _
      rw [Nat.shiftLeft_eq, Nat.mul_comm]

/-! One block. -/

/-- Drop the fraction of a lane. -/
theorem and_high {x : Nat} (h : x < 2^128) : x &&& (2^29-1)*2^99 = x/2^99*2^99 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases a : 99 ≤ j
  · by_cases b : j < 128
    · simp [a, show j - 99 < 29 by omega, show j - 99 + 99 = j by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [a, show j - 99 + 99 = j by omega,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 128 ≤ j by omega)))]
  · simp [a]

/-- The lanes rise, and lane `i` of `p` has the integer part `n`. -/
noncomputable def listed (p B : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (i, n)::l, lo => Nat.ble lo i && Nat.blt i B &&
      Nat.beq (Nat.mod (Nat.shiftRight p (128*i+99)) (2^29)) n && listed p B l (i+1)

theorem listed_sound {p B : Nat} {l : List (Nat × Nat)} {lo : Nat} (h : listed p B l lo = true) :
    (l.map Prod.fst).Nodup ∧ ∀ x ∈ l, lo ≤ x.1 ∧ x.1 < B ∧ p >>> (128*x.1+99) % 2^29 = x.2 := by
  induction l generalizing lo with
  | nil => simp
  | cons x l ih =>
    obtain ⟨i, n⟩ := x
    simp only [listed, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨a, b⟩, c⟩, h⟩ := h
    obtain ⟨nd, all⟩ := ih h
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, nd⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
      have := (all y hy).1
      dsimp only at e
      omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, b, c⟩
      · have := all x hx
        exact ⟨by omega, this.2⟩

/-- No integer lies between lane `i` of `c*t/2^99` and of `c*u/2^99`, except those listed. The number
`m` keeps the integer part of every lane. -/
noncomputable def block (t u m B c : Nat) (l : List (Nat × Nat)) : Bool :=
  forceNat (Nat.mul c u) fun p => listed p B l 0 &&
    Nat.beq (Nat.add (Nat.land (Nat.mul c t) m) (marks 128 (2^99) (l.map Prod.fst))) (Nat.land p m)

theorem block_sound {f g : Nat → Nat} {B c : Nat} {l : List (Nat × Nat)} (hf : ∀ i < B, c*f i < 2^127)
    (hg : ∀ i < B, c*g i < 2^127)
    (h : block (pack 128 f B) (pack 128 g B) ((2^29-1)*2^99*pack 128 (fun _ => 1) B) B c l = true)
    {i : Nat} (hi : i < B) {n : Nat} (lo : c*f i < n*2^99) (up : n*2^99 ≤ c*g i) : (i, n) ∈ l := by
  simp only [block, forceNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨ls, h⟩ := h
  obtain ⟨nodup, ls⟩ := listed_sound ls
  have inside : ∀ e ∈ l.map Prod.fst, e < B := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (ls x hx).2.1
  change (c*pack 128 f B &&& _) + _ = (c*pack 128 g B &&& _) at h
  have wide : (2:Nat)^127 < 2^128 := by decide
  rw [← pack_const, ← pack_mul, ← pack_mul, marks_eq _ inside,
    pack_and (by decide) (fun i hi => Nat.lt_trans (hf i hi) wide) (fun _ _ => by decide),
    pack_and (by decide) (fun i hi => Nat.lt_trans (hg i hi) wide) (fun _ _ => by decide), ← pack_add] at h
  have count (j : Nat) : (l.map Prod.fst).count j ≤ 1 := List.nodup_iff_count.mp nodup j
  have lane := pack_inj (fun j hj => by
      have a := count j
      have b := Nat.mul_le_mul_left (2^99) a
      have := Nat.lt_of_le_of_lt (Nat.and_le_left (n := c*f j) (m := (2^29-1)*2^99)) (hf j hj)
      omega) (fun j hj => Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_trans (hg j hj) wide)) h hi
  rw [and_high (Nat.lt_trans (hf i hi) wide), and_high (Nat.lt_trans (hg i hi) wide)] at lane
  have c1 := count i
  have gi := hg i hi
  by_cases mem : i ∈ l.map Prod.fst
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
    have v := (ls x hx).2.2
    rw [e, show pack 128 g B = pack 128 g B from rfl] at v
    have word : Nat.mul c (pack 128 g B) >>> (128*i+99) % 2^29 = c*g i/2^99 := by
      change (c*pack 128 g B) >>> (128*i+99) % 2^29 = _
      rw [← pack_mul]
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
      by_cases hb : b < 29
      · rw [show 128*i+99+b = 128*i+(99+b) by omega,
          testBit_pack (fun i hi => Nat.lt_trans (hg i hi) wide) (by omega), Nat.add_comm 99 b]
        simp [hb, hi]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le gi (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [hb]
    rw [word] at v
    have : n = x.2 := by omega
    rw [this, ← e]
    exact hx
  · rw [List.count_eq_zero.mpr mem] at lane
    omega

/-! All blocks. -/

/-- A walk over midpoints. Midpoint `t` has the input `X(t)`, which is `c/2^39` for `t = 0`, in units of the
last place of an input with exponent `e`. `X` grows by `step/2^100` in a block of `2^factors.length`
midpoints. A position below `low` or from `2*low` on moves to the next exponent. The midpoints `t`
in `hits`, with an integer and an exponent, are too close to that integer. -/
structure Walk where
  factors : List Nat
  step : Nat
  low : Nat
  c : Nat
  e : Int
  blocks : Nat
  hits : List (Nat × Nat × Int)

def Walk.next (u : Walk) (x : Nat × Int) : Nat × Int :=
  let d := u.step*x.1/2^100
  if 2*u.low ≤ d then (d/2, x.2+1) else if d < u.low then (2*d, x.2-1) else (d, x.2)

/-- The position and the exponent at the start of a block. -/
def Walk.state (u : Walk) : Nat → Nat × Int
  | 0 => (u.c, u.e)
  | n+1 => u.next (u.state n)

/-- A position moved down by the relative distance `g/2^60`. -/
def shrink (g c : Nat) : Nat := c - c*g/2^60 - 1

/-- What a lane has to gain to end up above the position by the same distance. -/
def gain (g T : Nat) : Nat := 2*g*T/2^60 + 64

/-- `t`, `o` and `T` are the table, 1 in every lane, and a bound for the lanes. `U` is the raised table
for the exponent `e`. -/
noncomputable def loop (G : Int → Nat) (q low B t o m T : Nat) :
    Nat → Nat → Int → Nat → Nat → List (Nat × Nat × Int) → Bool
  | 0, _, _, _, _, _ => true
  | n+1, c, e, U, p, l => forceNat (p+B) fun p' => forceNat (shrink (G e) c) fun c' =>
    Nat.blt (c'*(T + gain (G e) T)) (2^127) &&
    (l.takeWhile fun x => Nat.blt x.1 p').all (fun x => Nat.ble p x.1 && decide (x.2.2 = e)) &&
    block t U m B c' ((l.takeWhile fun x => Nat.blt x.1 p').map fun x => (x.1-p, x.2.1)) &&
    forceNat (q*c/2^100) fun d =>
      cond (Nat.ble (2*low) d)
        (forceNat (d/2) fun c => EFT.Lane.forceInt (e+1) fun e =>
          forceNat (Nat.add t (Nat.mul (gain (G e) T) o)) fun U =>
          loop G q low B t o m T n c e U p' (l.dropWhile fun x => Nat.blt x.1 p'))
        (cond (Nat.blt d low)
          (forceNat (2*d) fun c => EFT.Lane.forceInt (e-1) fun e =>
            forceNat (Nat.add t (Nat.mul (gain (G e) T) o)) fun U =>
            loop G q low B t o m T n c e U p' (l.dropWhile fun x => Nat.blt x.1 p'))
          (loop G q low B t o m T n d e U p' (l.dropWhile fun x => Nat.blt x.1 p')))

/-- The whole walk, with the relative distance `G e/2^60` at the exponent `e`. -/
noncomputable def Walk.clear (G : Int → Nat) (u : Walk) : Bool :=
  roomy u.factors && grow u.factors fun o t => forceNat (top u.factors) fun T =>
    forceNat (2^u.factors.length) fun B => forceNat (Nat.mul ((2^29-1)*2^99) o) fun m =>
    forceNat (Nat.add t (Nat.mul (gain (G u.e) T) o)) fun U =>
    loop G u.step u.low B t o m T u.blocks u.c u.e U 0 u.hits

/-- The raised table. -/
theorem raise_eq (f : Nat → Nat) (a B : Nat) :
    Nat.add (pack 128 f B) (Nat.mul a (pack 128 (fun _ => 1) B)) = pack 128 (fun i => f i + a) B := by
  rw [pack_add (f := f) (g := fun _ => a), pack_const a]
  rfl

theorem loop_sound {G : Int → Nat} {u : Walk} {n b : Nat} {l : List (Nat × Nat × Int)}
    (h : loop G u.step u.low (2^u.factors.length) (pack 128 (lane u.factors) (2^u.factors.length))
      (pack 128 (fun _ => 1) (2^u.factors.length)) ((2^29-1)*2^99*pack 128 (fun _ => 1) (2^u.factors.length))
      (top u.factors) n (u.state b).1 (u.state b).2
      (pack 128 (fun i => lane u.factors i + gain (G (u.state b).2) (top u.factors)) (2^u.factors.length))
      (b*2^u.factors.length) l = true) {j i N : Nat} (lo : b ≤ j) (hi : j < b+n) (lt : i < 2^u.factors.length)
    (above : shrink (G (u.state j).2) (u.state j).1*lane u.factors i < N*2^99)
    (below : N*2^99 ≤ shrink (G (u.state j).2) (u.state j).1*
      (lane u.factors i + gain (G (u.state j).2) (top u.factors))) :
    (j*2^u.factors.length + i, N, (u.state j).2) ∈ l := by
  generalize hB : 2^u.factors.length = B at *
  induction n generalizing b l with
  | zero => omega
  | succ n ih =>
    simp only [loop, forceNat_eq, EFT.Lane.forceInt_eq, raise_eq, Bool.and_eq_true, Nat.blt_eq,
      List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨size, all⟩, bl⟩, more⟩ := h
    by_cases here : j = b
    · subst here
      have bound (i : Nat) : shrink (G (u.state j).2) (u.state j).1*
          (lane u.factors i + gain (G (u.state j).2) (top u.factors)) < 2^127 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lane_le _ _) _)) size
      have mem := block_sound (fun i _ => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (bound i))
        (fun i _ => bound i) bl lt above below
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      have a := all x hx
      have hx := (List.takeWhile_sublist _).subset hx
      obtain ⟨t, N', e'⟩ := x
      simp only [Prod.mk.injEq] at e a
      obtain ⟨e1, rfl⟩ := e
      obtain ⟨a1, rfl⟩ := a
      rwa [show j*B + i = t by omega]
    · have next : (b+1)*B = b*B + B := Nat.succ_mul _ _
      have lo' : b+1 ≤ j := Nat.lt_of_le_of_ne lo (Ne.symm here)
      have hi' : j < b+1+n := by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact hi
      refine (List.dropWhile_sublist _).subset (ih (b := b+1)
        (l := l.dropWhile fun x => Nat.blt x.1 (b*B+B)) lo' hi' ?_)
      rw [next]
      have st : u.state (b+1) = u.next (u.state b) := rfl
      rw [st]
      unfold Walk.next
      dsimp only
      by_cases c1 : 2*u.low ≤ u.step*(u.state b).1/2^100
      · rw [Nat.ble_eq_true_of_le c1, Bool.cond_true] at more
        rw [ite_eq_left c1]
        exact more
      · rw [Bool.eq_false_iff.mpr fun e => c1 (Nat.ble_eq.mp e), Bool.cond_false] at more
        rw [ite_eq_right c1]
        by_cases c2 : u.step*(u.state b).1/2^100 < u.low
        · rw [Nat.blt_eq.mpr c2, Bool.cond_true] at more
          rw [ite_eq_left c2]
          exact more
        · rw [Bool.eq_false_iff.mpr fun e => c2 (Nat.blt_eq.mp e), Bool.cond_false] at more
          rw [ite_eq_right c2]
          exact more

/-- **Every integer close to the input of a midpoint is listed.** -/
theorem Walk.clear_sound {G : Int → Nat} {u : Walk} (h : u.clear G = true) {j i N : Nat} (hj : j < u.blocks)
    (hi : i < 2^u.factors.length)
    (above : shrink (G (u.state j).2) (u.state j).1*lane u.factors i < N*2^99)
    (below : N*2^99 ≤ shrink (G (u.state j).2) (u.state j).1*
      (lane u.factors i + gain (G (u.state j).2) (top u.factors))) :
    (j*2^u.factors.length + i, N, (u.state j).2) ∈ u.hits := by
  unfold Walk.clear at h
  rw [Bool.and_eq_true] at h
  obtain ⟨room, h⟩ := h
  rw [grow_eq _ _ room] at h
  simp only [forceNat_eq, raise_eq] at h
  refine loop_sound (b := 0) (n := u.blocks) ?_ (by omega) (by omega) hi above below
  rw [Nat.zero_mul]
  exact h

/-! The constants of a walk. The kernel compares them with a table of powers of the base. -/

/-- The number `M/2^128*2^E`. -/
structure Power where
  M : Nat
  E : Int

/-- Every number is the square of the one before it, up to rounding. -/
def squares : List Power → Bool
  | p::q::l => decide (2^127 ≤ p.M) && decide (0 ≤ 128+q.E-2*p.E) &&
      decide (((p.M*p.M : Nat) - (q.M*2^(128+q.E-2*p.E).toNat : Nat) : Int).natAbs ≤
        4*2^(128+q.E-2*p.E).toNat) && decide (128+q.E-2*p.E ≤ 129) &&
      decide (2^254 ≤ q.M*2^(128+q.E-2*p.E).toNat) && squares (q::l)
  | _ => true

/-- A lower bound for all lanes. -/
def bottom : List Nat → Nat
  | [] => 2^60
  | q::l => min (bottom l) (q*bottom l/2^60)

theorem bottom_le (l : List Nat) (i : Nat) : bottom l ≤ lane l i := by
  induction l generalizing i with
  | nil => exact Nat.le_refl _
  | cons q l ih =>
    unfold lane bottom
    split
    · exact Nat.le_trans (Nat.min_le_left _ _) (ih _)
    · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.div_le_div_right (Nat.mul_le_mul_left _ (ih _)))

/-- The factor for `2^j` lanes is the power `h+j`. -/
def factorsOk (P : Nat → Power) (h : Nat) : List Nat → Bool
  | [] => true
  | q::l => decide ((P (h+l.length)).E = 0) && decide (((q*2^68 : Nat) - (P (h+l.length)).M : Int).natAbs ≤ 2^68) &&
      decide (2^59 ≤ q) && factorsOk P h l

/-- The constants of the walk over the midpoints `(2^24+2t+1)*2^h`, in units of the smallest exponent, and
the bounds that keep its positions in range. -/
def Walk.fits (P : Nat → Power) (h : Nat) (u : Walk) : Bool :=
  u.factors.length == 15 && factorsOk P (h+1) u.factors &&
  decide ((P (h+16)).E = 0) && decide (((u.step*2^28 : Nat) - (P (h+16)).M : Int).natAbs ≤ 2^28) &&
  decide (2^99+2^60 ≤ u.step) && decide (u.step < 2^101) && decide ((P h).E = 0) &&
  decide (0 ≤ 194+u.e-(P (h+24)).E) && decide (194+u.e-(P (h+24)).E ≤ 194) &&
  decide (2^254 ≤ (P h).M*(P (h+24)).M) && decide (2^254 ≤ u.c*2^(194+u.e-(P (h+24)).E).toNat) &&
  decide (((u.c*2^(194+u.e-(P (h+24)).E).toNat : Nat) - ((P h).M*(P (h+24)).M : Nat) : Int).natAbs ≤
    2^(194+u.e-(P (h+24)).E).toNat) &&
  decide (2^62 ≤ u.low) && decide (u.low ≤ u.c) && decide (u.c < 2*u.low) &&
  decide (2^59 ≤ bottom u.factors) && decide (2^122 ≤ (u.low - u.low/2^36 - 2)*bottom u.factors) &&
  decide (2*u.low*(top u.factors + top u.factors/2^36 + 65) ≤ 2^124) && decide (top u.factors ≤ 2^61)

end AsIf.Cross
