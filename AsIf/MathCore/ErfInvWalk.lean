import AsIf.MathCore.ErfInvMain
import AsIf.MathCore.ErfcfPatch
import AsIf.MathCore.ErfcfOnce
import AsIf.MathCore.LambertWPoints

/-!
A walk over the midpoints `(2*n+1)/2^g` of the results. The function `F`, a tail of the Gaussian, is a polynomial near
each point `i/32` of the tables. The kernel keeps its values away from the inputs, which are multiples of `2^-H`,
and runs the code on the nearest input where it cannot.
-/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Grid Alg Packed Sweep Poly Mills
open Erf (Band headSum segSum segNo segT headT horner hornerF hornerF_eq row_eq rowSum)
open Erfc (tailArg tailRatio)
open Cell (forceInts forceInts_eq moveI moveI_eq)
open Arc (lineFrom loss low low_eq cut_near cutList)
open Sincos (splitOf)
set_option exponentiation.threshold 20000

variable {α : Type}

/-! ### The polynomial at the midpoints -/

/-- The coefficients of `M*p(2*x)`. -/
def dbl : Int → List Int → List Int
  | _, [] => []
  | M, a::l => a*M :: dbl (2*M) l

noncomputable def dblI : Int → List Int → (List Int → α) → α
  | _, [], f => f []
  | M, a::l, f => forceInt (a*M) fun a => forceInt (2*M) fun M => dblI M l fun l => f (a::l)

theorem dblI_eq (M : Int) (l : List Int) (f : List Int → α) : dblI M l f = f (dbl M l) := by
  induction l generalizing M f with
  | nil => rfl
  | cons a l ih => simp only [dblI, forceInt_eq, ih, dbl]

theorem eval_dbl (M : Int) (l : List Int) (x : Int) : eval (dbl M l) x = M*eval l (2*x) := by
  induction l generalizing M with
  | nil => simp [dbl, eval]
  | cons a l ih => rw [dbl, eval, ih, eval]; grind

/-- The tail at `(2*n+1)/2^g` as a polynomial in `n - i*2^(g-6)`. -/
def oddLine (c K i g : Nat) : List Int := dbl 1 (move 1 (tailLine c K i g))

noncomputable def oddLineI (c K i g : Nat) (f : List Int → α) : α :=
  tailLineI c K i g fun L => moveI 1 L fun L => dblI 1 L f

theorem oddLineI_eq (c K i g : Nat) (f : List Int → α) : oddLineI c K i g f = f (oddLine c K i g) := by
  simp only [oddLineI, tailLineI_eq, moveI_eq, dblI_eq, oddLine]

theorem oddLine_eval (c K i : Nat) {g : Nat} (hg : 6 ≤ g) (n : Nat) : eval (oddLine c K i g) ((n:Int)-(i*2^(g-6) : Nat)) =
    eval (tailLine c K i g) (((2*n+1 : Nat) : Int)-(i*2^(g-5) : Nat)) := by
  rw [oddLine, eval_dbl, eval_move, Int.one_mul]
  congr 1
  rw [show g-5 = (g-6)+1 by omega, Nat.pow_succ]
  push_cast; grind

/-- Add `c` to the constant term. -/
def raise (c : Int) : List Int → List Int
  | [] => [c]
  | a::l => (a+c)::l

theorem eval_raise (c : Int) (l : List Int) (x : Int) : eval (raise c l) x = eval l x + c := by
  cases l <;> simp [raise, eval]; omega

/-! ### Tests of a band -/

/-- A test of a band. The polynomial `L` of `n-o` is in units of `2^-U`. -/
abbrev Test := List Int → Nat → Int → Band → Bool
/-- The polynomial stays away from the odd multiples of `2^-h`. -/
def Test.Sound (ok : Test) : Prop := ∀ {L : List Int} {U : Nat} {o : Int} {u : Band}, ok L U o u = true →
  ∀ {n : Nat}, u.lo ≤ n → n < u.lo+u.n → n ∉ u.skip → ∀ {z : Int}, z % 2 = 1 → u.D*2^(U-u.e) ≤ (eval L (n-o) - z*2^(U-u.h)).natAbs

noncomputable def blockTest : Test := fun L U o u => u.clear L U o
theorem block_sound : blockTest.Sound := fun h _ lo hi hs _ hz => Band.clear_sound h lo hi hs hz

/-- `Band.once` for the parts of `2^k` numbers from `a` on. -/
noncomputable def parts (S : List Nat) (w k d : Nat) (L : List Int) (U : Nat) (o : Int) (u : Band) : Nat → Nat → Bool
  | 0, a => Nat.ble (u.lo+u.n) a
  | m+1, a => forceNat (a+2^k) fun b => forceNat (cond (Nat.ble b (u.lo+u.n)) (2^k) (u.lo+u.n-a)) fun n =>
    Band.once S w k d L U o ⟨a, n, u.h, u.k, u.deg, u.e, u.c, u.D, u.skip.filter fun x => Nat.ble a x && Nat.blt x b⟩ &&
    parts S w k d L U o u m b

theorem parts_far {w k d : Nat} {L : List Int} {U : Nat} {o : Int} {u : Band} {m a : Nat}
    (h : parts (Cell.spec w (2^k) 0 d) w k d L U o u m a = true) {n : Nat} (lo : a ≤ n) (hi : n < u.lo+u.n) (hs : n ∉ u.skip)
    {z : Int} (hz : z % 2 = 1) : u.D*2^(U-u.e) ≤ (eval L (n-o) - z*2^(U-u.h)).natAbs := by
  induction m generalizing a with
  | zero => have := Nat.ble_eq.mp h; omega
  | succ m ih =>
    simp only [parts, forceNat_eq, Bool.and_eq_true] at h
    by_cases c : n < a+2^k
    · refine Band.once_far h.1 lo ?_ (fun x => hs (List.mem_filter.mp x).1) hz
      change n < a + cond (Nat.ble (a+2^k) (u.lo+u.n)) (2^k) (u.lo+u.n-a)
      cases Nat.ble (a+2^k) (u.lo+u.n) with
      | true => exact c
      | false => rw [Bool.cond_false]; omega
    · exact ih h.2 (by omega)

/-- `parts` for the first `u.k` coefficients at the start of the band. The others are part of the error. -/
noncomputable def laneTest (S : List Nat) (w k d : Nat) : Test := fun L U o u =>
  moveI ((u.lo:Int)-o) L fun p => Nat.ble (loss 1 u.n u.k p) (u.c*2^(U-u.e)) && low 1 u.k p fun q => forceNat (u.D+u.c) fun D =>
  parts S w k d q U u.lo { u with D := D } ((u.n+2^k-1)/2^k) u.lo

theorem laneTest_sound {w k d : Nat} : (laneTest (Cell.spec w (2^k) 0 d) w k d).Sound := by
  intro L U o u h n lo hi hs z hz
  simp only [laneTest, moveI_eq, low_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  have far := parts_far h.2 lo hi hs hz
  have near := Nat.le_trans (cut_near (M := 1) (by decide) u.k (move ((u.lo:Int)-o) L) (show n-u.lo ≤ u.n by omega)) h.1
  have c : ((n-u.lo : Nat) : Int) = (n:Int)-u.lo := by omega
  rw [c, eval_move, show (n:Int)-u.lo + ((u.lo:Int)-o) = n-o by omega] at near
  dsimp only at far
  rw [Nat.add_mul] at far
  generalize eval (cutList 1 u.k (move ((u.lo:Int)-o) L)) ((n:Int)-u.lo) = q at *
  generalize eval L (n-o) = P at *
  generalize z*2^(U-u.h) = Z at *
  generalize u.D*2^(U-u.e) = A at *
  generalize u.c*2^(U-u.e) = B at *
  omega

/-- `laneTest` for lanes of `w` bits and `d` coefficients. The packed powers serve many bands. -/
noncomputable def lanes (w d k : Nat) (f : Test → Bool) : Bool := Cell.powers w d k fun S => f (laneTest S w k d)

theorem lanes_spec {w d k : Nat} {f : Test → Bool} (h : lanes w d k f = true) : ∃ ok : Test, ok.Sound ∧ f ok = true := by
  rw [lanes, Cell.powers_eq] at h
  exact ⟨_, laneTest_sound, h⟩

/-! ### Strips -/

/-- What a function needs. The tail is `K*2^-98*exp(-c*x^2/2)*M_c(x)`. Its error may be `(base+slope*2^e)*2^-48` of the
tail for kind 0, `wide*2^-48` for kind 1, and `mid*2^-48` of the distance from `top/2` for the others. -/
structure Side where
  c : Nat
  K : Nat
  top : Nat
  base : Nat
  slope : Nat
  wide : Nat
  mid : Nat

/-- The midpoints `(2*n+1)/2^g` for `n` in the band, near `i/32`, and inputs that are multiples of `2^-H`. -/
structure Strip where
  g : Nat
  i : Nat
  H : Nat
  e : Nat
  kind : Nat
  band : Band

/-- The error in units of `2^-(T+48)`, from the first and the last value, in units of `2^-T`. -/
def Side.tol (w : Side) (kind e T : Nat) (A B : Int) : Int :=
  match kind with
  | 0 => ((w.base+w.slope*2^e : Nat) : Int)*A
  | 1 => ((w.wide*2^T : Nat) : Int)
  | _ => (w.mid : Int)*(((w.top*2^(T-1) : Nat) : Int) - B)

/-- The value `A` is above `2^(23-H)`. -/
def gridOk (T H : Nat) (A : Int) : Bool := Nat.beq H 149 || decide ((((2^19+1)*2^(23+T) : Nat) : Int) ≤ A*((2^(H+19) : Nat) : Int))

/-- Where the strip lies. -/
def Strip.place (c : Nat) (s : Strip) : Bool :=
  Nat.ble 6 s.g && Nat.ble s.g 60 && Nat.ble s.i (limOf c) && Nat.ble (c*(2*(s.band.lo+s.band.n))^2*1025) (1024*2^(s.e+1+2*s.g)) &&
  Nat.ble (s.i*2^(s.g-5)) (2*s.band.lo+1+2^(s.g-5)) && Nat.ble (2*(s.band.lo+s.band.n)) ((s.i+1)*2^(s.g-5)+1) &&
  Nat.ble (2^23) s.band.lo && Nat.ble (s.band.lo+s.band.n) (2^24) && Nat.blt 0 s.band.n &&
  Nat.ble s.H 149 && Nat.beq (s.band.h+(gaussAt c s.i).2) (s.H+1) && Nat.ble 1 s.band.h && Nat.ble s.e 7

/-- `eF` and `eX` are the lowest possible `H` for the inputs `F` and `top/2 - F`, or 0. -/
noncomputable def Strip.clear (ok : Test) (w : Side) (s : Strip) : Bool :=
  s.place w.c && oddLineI w.c w.K s.i s.g fun L => forceNat (tailScale s.g) fun U => forceNat (U+(gaussAt w.c s.i).2) fun T =>
  forceInt ((s.i*2^(s.g-6) : Nat) : Int) fun o =>
  Arc.evalI L ((s.band.lo:Int)-o) fun A => Arc.evalI L (((s.band.lo+s.band.n-1 : Nat) : Int)-o) fun B =>
  forceInt (w.tol s.kind s.e T A B + ((2^(U-27) : Nat) : Int)) fun N =>
  decide (N ≤ ((s.band.D*2^(U-s.band.e+48) : Nat) : Int)) && decide (N ≤ ((2^(T-s.H+47) : Nat) : Int)) &&
  (cond (Nat.ble s.kind 1) (gridOk T s.H B)
    ((Nat.ble 25 s.H || gridOk T s.H B) && (Nat.beq w.top 1 && Nat.ble 26 s.H || gridOk T s.H (((w.top*2^(T-1) : Nat) : Int) - A)))) &&
  forceInts (raise ((2^(U-s.band.h) : Nat) : Int) L) fun L => ok L U o s.band

/-- The code on the inputs next to the listed midpoints. -/
noncomputable def Strip.runs (w : Side) (code : Nat → Nat → (W → Bool) → Bool) (s : Strip) : Bool :=
  oddLineI w.c w.K s.i s.g fun L => forceNat (tailScale s.g) fun U => forceNat (U+(gaussAt w.c s.i).2-s.H) fun j =>
  forceNat (2^j) fun q => forceInt ((s.i*2^(s.g-6) : Nat) : Int) fun o => s.band.skip.all fun n => Nat.ble (s.band.lo+s.band.n) n ||
    Arc.evalI L ((n:Int)-o) fun S => forceInt ((S+((q/2 : Nat) : Int))/(q:Int)) fun z => forceInt (S-z*q) fun r =>
      Nat.ble (2^(U-76)) r.natAbs && decide (0 ≤ z) && forceNat z.toNat fun z =>
      code s.H z fun y => Nat.blt ((150-s.g)*2^23+n) y.toNat == decide (0 < r)

/-- The input `z/2^H` lies between the values at the two midpoints of the band. The result is the word between them. -/
noncomputable def Strip.exact (w : Side) (s : Strip) (z : Nat) : Bool :=
  s.place w.c && Nat.beq s.band.n 2 && oddLineI w.c w.K s.i s.g fun L => forceNat (tailScale s.g) fun U =>
  forceInt ((z*2^(U+(gaussAt w.c s.i).2-s.H) : Nat) : Int) fun p => forceInt ((s.i*2^(s.g-6) : Nat) : Int) fun o =>
  forceInt ((2^(U-77) : Nat) : Int) fun d => Arc.evalI L ((s.band.lo:Int)-o) fun A => Arc.evalI L (((s.band.lo+1 : Nat) : Int)-o) fun B =>
  decide (p+d < A) && decide (B+d < p)

theorem Strip.exact_spec {w : Side} {s : Strip} {z : Nat} (h : s.exact w z = true) : s.place w.c = true ∧ s.band.n = 2 ∧
    ((z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) : Nat) : Int) + ((2^(tailScale s.g-77) : Nat) : Int) <
      eval (oddLine w.c w.K s.i s.g) ((s.band.lo:Int)-(s.i*2^(s.g-6) : Nat)) ∧
    eval (oddLine w.c w.K s.i s.g) (((s.band.lo+1 : Nat) : Int)-(s.i*2^(s.g-6) : Nat)) + ((2^(tailScale s.g-77) : Nat) : Int) <
      ((z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) : Nat) : Int) := by
  simp only [Strip.exact, oddLineI_eq, forceNat_eq, forceInt_eq, Arc.evalI_eq, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
  exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- The strips are adjacent, for the words from `a` up to `z`. -/
def adjacent (z : Nat) : List Strip → Nat → Bool
  | [], a => Nat.beq a z
  | s::l, a => Nat.beq ((150-s.g)*2^23+s.band.lo) a && adjacent z l (a+s.band.n)

theorem adjacent_spec {l : List Strip} {a z m : Nat} (h : adjacent z l a = true) (lo : a ≤ m) (hi : m < z) :
    ∃ s ∈ l, (150-s.g)*2^23+s.band.lo ≤ m ∧ m < (150-s.g)*2^23+s.band.lo+s.band.n := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons s l ih =>
    rw [adjacent, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < a+s.band.n
    · exact ⟨s, List.mem_cons_self, by omega, by omega⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- `clear` with a test that is sound. -/
def Strip.Clear (w : Side) (s : Strip) : Prop := ∃ ok : Test, ok.Sound ∧ s.clear ok w = true

theorem blocks_all {w : Side} {l : List Strip} (h : l.all (Strip.clear blockTest w) = true) : ∀ s ∈ l, s.Clear w :=
  fun s hs => ⟨_, block_sound, List.all_eq_true.mp h s hs⟩
theorem lanes_all {a d k : Nat} {w : Side} {l : List Strip} (h : lanes a d k (fun ok => l.all (Strip.clear ok w)) = true) :
    ∀ s ∈ l, s.Clear w := by
  obtain ⟨ok, sound, h⟩ := lanes_spec h
  exact fun s hs => ⟨ok, sound, List.all_eq_true.mp h s hs⟩

/-- What `clear` says about the integers. In the end the polynomial stays away from the multiples of `2^-H`. -/
theorem Strip.clear_spec {w : Side} {s : Strip} (h : s.Clear w) : s.place w.c = true ∧
    let L := oddLine w.c w.K s.i s.g
    let U := tailScale s.g
    let T := U+(gaussAt w.c s.i).2
    let o : Int := (s.i*2^(s.g-6) : Nat)
    let A := eval L ((s.band.lo:Int)-o)
    let B := eval L (((s.band.lo+s.band.n-1 : Nat) : Int)-o)
    let N := w.tol s.kind s.e T A B + ((2^(U-27) : Nat) : Int)
    N ≤ ((s.band.D*2^(U-s.band.e+48) : Nat) : Int) ∧ N ≤ ((2^(T-s.H+47) : Nat) : Int) ∧
    (s.kind ≤ 1 → gridOk T s.H B = true) ∧
    (2 ≤ s.kind → (25 ≤ s.H ∨ gridOk T s.H B = true) ∧
      ((w.top = 1 ∧ 26 ≤ s.H) ∨ gridOk T s.H (((w.top*2^(T-1) : Nat) : Int) - A) = true)) ∧
    ∀ {n : Nat}, s.band.lo ≤ n → n < s.band.lo+s.band.n → n ∉ s.band.skip → ∀ z : Int,
      s.band.D*2^(U-s.band.e) ≤ (eval L (n-o) - z*2^(U-s.band.h+1)).natAbs := by
  obtain ⟨ok, sound, h⟩ := h
  simp only [Strip.clear, oddLineI_eq, forceNat_eq, forceInt_eq, Arc.evalI_eq, forceInts_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, ⟨⟨a, b⟩, c⟩, d⟩ := h
  refine ⟨p, a, b, fun k => ?_, fun k => ?_, fun lo hi skip z => ?_⟩
  · rwa [Nat.ble_eq_true_of_le k, Bool.cond_true] at c
  · rw [Bool.eq_false_iff.mpr (fun e => by have := Nat.ble_eq.mp e; omega : Nat.ble s.kind 1 ≠ true), Bool.cond_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at c
    exact c
  · have := sound d lo hi skip (z := 2*z+1) (by omega)
    rw [eval_raise] at this
    refine Nat.le_trans this (Nat.le_of_eq ?_)
    congr 1
    rw [Int.pow_succ]; push_cast; grind

/-- What `runs` says about a listed midpoint. -/
theorem Strip.runs_spec {w : Side} {code : Nat → Nat → (W → Bool) → Bool} {s : Strip} (h : s.runs w code = true) {n : Nat}
    (hn : n ∈ s.band.skip) (hi : n < s.band.lo+s.band.n) :
    ∃ z : Nat, ∃ r : Int, eval (oddLine w.c w.K s.i s.g) ((n:Int)-(s.i*2^(s.g-6) : Nat)) = z*2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) + r ∧
      2*r.natAbs ≤ 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) ∧ 2^(tailScale s.g-76) ≤ r.natAbs ∧
      code s.H z (fun y => Nat.blt ((150-s.g)*2^23+n) y.toNat == decide (0 < r)) = true := by
  simp only [Strip.runs, oddLineI_eq, forceNat_eq, forceInt_eq, Arc.evalI_eq, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq,
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h n hn with a | ⟨⟨a, z0⟩, b⟩
  · omega
  refine ⟨_, _, ?_, ?_, a, b⟩
  · rw [Int.toNat_of_nonneg z0]; push_cast; omega
  · have q0 : 0 < 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) := Nat.pow_pos (by decide)
    generalize eval (oddLine w.c w.K s.i s.g) ((n:Int)-(s.i*2^(s.g-6) : Nat)) = S at *
    generalize 2^(tailScale s.g+(gaussAt w.c s.i).2-s.H) = q at *
    have a := Int.emod_add_mul_ediv (S+((q/2 : Nat) : Int)) q
    have b := Int.emod_nonneg (S+((q/2 : Nat) : Int)) (show (q:Int) ≠ 0 by omega)
    have c := Int.emod_lt_of_pos (S+((q/2 : Nat) : Int)) (show (0:Int) < q by omega)
    rw [Int.mul_comm] at a
    generalize (S+((q/2 : Nat) : Int))/(q:Int) = z at *
    generalize (S+((q/2 : Nat) : Int))%(q:Int) = m at *
    generalize z*(q:Int) = zq at *
    omega

end AsIf.ErfInv
