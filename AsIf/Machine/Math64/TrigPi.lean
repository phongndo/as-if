import AsIf.Machine.Convert
import AsIf.Machine.Places
import AsIf.Machine.Math64.Trig
import AsIf.Machine.Math64.TrigFloat

/-!
`asif_m64_sinpi_tiny` and `asif_m64_sinpi_guess` in the images.

The program for Apple silicon has one `fnmadd` for `-fma(n, -1/512, g)`. The two differ for a sum
that is exactly zero: `fnmadd` gives `+0`, and the sign changed after the sum gives `-0`. That is
the case for `g = n/512`. Here it changes nothing, because `sine_core` gives the row of its table
for both zeros: `core_row` and `core_zero`.
-/

namespace AsIf.Machine.Math64.Trig

open AsIf.Math64 AsIf.Machine.Range Grid Format Fused

set_option exponentiation.threshold 4000

/-! ### `-a * b - c` and `-(a * b + c)` -/

/-- One of the two zeros. -/
def Zero (w : W64) : Prop := w = 0#64 ∨ w = minus0

theorem word_zero (z : Bool) : Zero (word (.finite 0 z)) := by
  cases z
  · exact .inl (by decide +kernel)
  · exact .inr (by decide +kernel)

/-- The sign of a zero does not matter for another number. -/
theorem word_sign {v : Int} (h : v ≠ 0) (y z : Bool) : word (.finite v y) = word (.finite v z) := by
  have n : negative v y = negative v z := by
    unfold negative
    rw [decide_eq_false h, Bool.false_and, Bool.false_and]
  show BitVec.ofNat 64 (Float64.F.pack (negative v y) (magnitude _ .nearest (negative v y) _)) =
    BitVec.ofNat 64 (Float64.F.pack (negative v z) (magnitude _ .nearest (negative v z) _))
  rw [n]

theorem scale_neg (a : Exact) (q : Nat) : a.neg.scale q = (a.scale q).neg := by
  cases a <;> simp only [Exact.scale, Exact.neg, Int.neg_mul]

/-- `-a - b` and `-(a + b)`. -/
theorem add_neg {a b : Exact} (h : a.add .nearest b ≠ .nan) :
    word (a.neg.add .nearest b.neg) = word (a.add .nearest b).neg ∨
      Zero (word (a.neg.add .nearest b.neg)) ∧ Zero (word (a.add .nearest b).neg) := by
  cases a with
  | nan => exact absurd (by cases b <;> rfl) h
  | infinity s =>
    cases b with
    | nan => exact absurd rfl h
    | infinity t =>
      revert h
      cases s <;> cases t <;> intro h <;> first | exact .inl rfl | exact absurd rfl h
    | finite v z => exact .inl rfl
  | finite u w =>
    cases b with
    | nan => exact absurd rfl h
    | infinity t => exact .inl rfl
    | finite v z =>
      show word (.finite (-u + -v) _) = word (.finite (-(u + v)) _) ∨
        Zero (word (.finite (-u + -v) _)) ∧ Zero (word (.finite (-(u + v)) _))
      rw [← Int.neg_add]
      by_cases c : u + v = 0
      · rw [c]
        exact .inr ⟨word_zero _, word_zero _⟩
      · exact .inl (word_sign (by omega) _ _)

/-- `fnmadd` for a negated `fma`: equal, or both are a zero. -/
theorem dfma_neg {a b c : W64} (h : isNaN64 (dfma a b c) = false) :
    dfma (dneg a) b (dneg c) = dneg (dfma a b c) ∨
      Zero (dfma (dneg a) b (dneg c)) ∧ Zero (dneg (dfma a b c)) := by
  have e : dfma a b c = word (((see a).mul (see b)).add .nearest ((see c).scale Float64.F.q)) := rfl
  have e' : dfma (dneg a) b (dneg c) = word (((see (dneg a)).mul (see b)).add .nearest
    ((see (dneg c)).scale Float64.F.q)) := rfl
  rw [see_neg, see_neg, neg_mul', scale_neg] at e'
  have n : ((see a).mul (see b)).add .nearest ((see c).scale Float64.F.q) ≠ .nan := fun t => by
    rw [e, t] at h
    exact absurd h (by decide +kernel)
  rw [e', e, word_neg n]
  exact add_neg n

/-! ### Sums and products with a zero -/

theorem see_num {c : W64} (f : Float64.finite c) : see c = .finite
    (if decide (2^63 ≤ c.toNat) then -((value Float64.F.n (c.toNat % 2^63) : Nat) : Int)
      else ((value Float64.F.n (c.toNat % 2^63) : Nat) : Int)) (decide (2^63 ≤ c.toNat)) := by
  have f : c.toNat % 2^63 < 0x7ff0000000000000 := f
  unfold see Fused.read
  dsimp only
  rw [ite_eq_right (show ¬ Float64.F.inf < c.toNat % Float64.F.sign by
    change ¬ 0x7ff0000000000000 < c.toNat % 2^63; omega), ite_eq_right (show
    ¬ c.toNat % Float64.F.sign = Float64.F.inf by
      change ¬ c.toNat % 2^63 = 0x7ff0000000000000; omega)]
  rfl

/-- A finite number that is not `-0`, read and written again. -/
theorem back {c : W64} (f : Float64.finite c) (hb : c ≠ minus0) : ∃ v z, see c = .finite v z ∧
    (v = 0 → z = false) ∧
    ∀ y, (v = 0 → y = false) → word (.finite (v * ((2^Float64.F.q : Nat) : Int)) y) = c := by
  have l := c.isLt
  have q := pos1074
  have e := see_num f
  have f : c.toNat % 2^63 < 0x7ff0000000000000 := f
  refine ⟨_, _, e, fun v0 => see_zero hb (e.trans (by rw [v0])), fun y hy => ?_⟩
  have r := round_exact Float64.F (d := 2^1074) (i := c.toNat % 2^63) (Nat.pow_pos (by decide))
    (by change _ ≤ 0x7ff0000000000000; omega)
  have pos (h : c.toNat % 2^63 ≠ 0) : 0 < value Float64.F.n (c.toNat % 2^63) := by
    have := mag_lt (i := 0) (j := c.toNat % 2^63) (by omega)
    rw [mag_eq, mag_eq] at this
    omega
  have n0 (h : c.toNat % 2^63 = 0) : c.toNat = 0 := by
    have : c.toNat ≠ 2^63 := fun t => hb (BitVec.eq_of_toNat_eq t)
    omega
  apply BitVec.eq_of_toNat_eq
  obtain ⟨m, -, em, t⟩ := word_finite ((if decide (2^63 ≤ c.toNat) then
    -((value Float64.F.n (c.toNat % 2^63) : Nat) : Int) else
      ((value Float64.F.n (c.toNat % 2^63) : Nat) : Int)) * ((2^Float64.F.q : Nat) : Int)) y
  rw [t, em, Int.natAbs_mul, Int.natAbs_natCast]
  have abs : (if decide (2^63 ≤ c.toNat) = true then
      -((value Float64.F.n (c.toNat % 2^63) : Nat) : Int) else
        ((value Float64.F.n (c.toNat % 2^63) : Nat) : Int)).natAbs =
      value Float64.F.n (c.toNat % 2^63) := by split <;> omega
  rw [abs, Nat.mul_comm, show 2^Float64.F.q = 2^1074 from rfl, r]
  clear t em abs r e
  revert hy pos
  generalize value Float64.F.n (c.toNat % 2^63) = k
  intro hy pos
  rw [show ((2^Float64.F.q : Nat) : Int) = ((2^1074 : Nat) : Int) from rfl] at q
  generalize ((2^1074 : Nat) : Int) = w at q
  by_cases s : 2^63 ≤ c.toNat
  · have i : c.toNat % 2^63 ≠ 0 := fun h => by have := n0 h; omega
    have k0 := pos i
    have : -(k : Int) * w < 0 := Int.mul_neg_of_neg_of_pos (by omega) q
    rw [decide_eq_true s]
    simp only [↓reduceIte]
    unfold negative
    rw [decide_eq_true this]
    simp only [Bool.true_or, ↓reduceIte]
    omega
  · rw [decide_eq_false s] at hy ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
    have t : negative ((k : Int) * w) y = false := by
      have h0 : 0 ≤ (k : Int) * w := Int.mul_nonneg (by omega) (by omega)
      unfold negative
      rw [decide_eq_false (by omega), Bool.false_or]
      by_cases k0 : k = 0
      · rw [hy (by omega), Bool.and_false]
      · have : 0 < (k : Int) * w := Int.mul_pos (by omega) q
        rw [decide_eq_false (by omega), Bool.false_and]
    rw [t]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

/-- By its bits. -/
theorem fin {c : W64} (h : c.toNat % 2^63 < 0x7ff0000000000000) : Float64.finite c := h

theorem Zero.see {z : W64} (h : Zero z) : ∃ s, see z = .finite 0 s := by
  rcases h with rfl | rfl
  · exact ⟨false, by decide +kernel⟩
  · exact ⟨true, by decide +kernel⟩

theorem Zero.finite {z : W64} (h : Zero z) : Float64.finite z := by
  rcases h with rfl | rfl <;> exact finite_iff.mpr (by decide +kernel)

theorem Zero.neg {z : W64} (h : Zero z) : Zero (dneg z) := by
  rcases h with rfl | rfl
  · exact .inr (by decide +kernel)
  · exact .inl (by decide +kernel)

section
variable {a c z z' : W64} (hz : Zero z)
include hz

theorem zero_mul' (f : Float64.finite a) : Zero (dmul z a) := by
  obtain ⟨s, e⟩ := hz.see
  show Zero (word ((see z).mul (see a)))
  rw [e, see_num f]
  show Zero (word (.finite (0 * _) _))
  rw [Int.zero_mul]
  exact word_zero _

theorem mul_zero' (f : Float64.finite a) : Zero (dmul a z) := by
  rw [dmul_comm]; exact zero_mul' hz f

theorem zero_add' (hz' : Zero z') : Zero (dadd z z') := by
  rcases hz with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    first | exact .inl (by decide +kernel) | exact .inr (by decide +kernel)

/-- A sum with a zero. -/
theorem add_zero' (f : Float64.finite c) (n : c ≠ minus0) : dadd c z = c := by
  obtain ⟨s, e⟩ := hz.see
  obtain ⟨v, t, h, t0, k⟩ := back f n
  rw [dadd_word, e, h]
  show word (.finite ((v + 0) * _) (negative v t && negative 0 s)) = c
  rw [Int.add_zero]
  exact k _ fun v0 => by rw [t0 v0, v0]; rfl

/-- A product with a zero does not change what is added. -/
theorem zero_fma (fa : Float64.finite a) (f : Float64.finite c) (n : c ≠ minus0) :
    dfma z a c = c := by
  obtain ⟨s, e⟩ := hz.see
  obtain ⟨v, t, h, t0, k⟩ := back f n
  show word (((see z).mul (see a)).add .nearest ((see c).scale Float64.F.q)) = c
  rw [e, see_num fa, h]
  show word (.finite (0 * _ + v * _) (_ && negative (v * _) t)) = c
  rw [Int.zero_mul, Int.zero_add]
  exact k _ fun v0 => by rw [t0 v0, v0, Int.zero_mul]; exact Bool.and_false _

theorem fma_zero (fa : Float64.finite a) (f : Float64.finite c) (n : c ≠ minus0) :
    dfma a z c = c := by
  rw [dfma_comm]; exact zero_fma hz fa f n

theorem zero_fma_zero (fa : Float64.finite a) (hz' : Zero z') : Zero (dfma z a z') := by
  obtain ⟨s, e⟩ := hz.see
  obtain ⟨s', e'⟩ := hz'.see
  show Zero (word (((see z).mul (see a)).add .nearest ((see z').scale Float64.F.q)))
  rw [e, see_num fa, e']
  show Zero (word (.finite (0 * _ + 0 * _) _))
  rw [Int.zero_mul, Int.zero_mul]
  exact word_zero _
end

theorem sub_same {s : W64} (f : Float64.finite s) : Zero (dsub s s) := by
  show Zero (word (((see s).add .nearest (see (dneg s))).scale Float64.F.q))
  rw [see_neg, see_num f]
  show Zero (word (.finite ((_ + -_) * _) _))
  rw [Int.add_right_neg, Int.zero_mul]
  exact word_zero _

/-! ### The steps of `sinpi_guess` -/

/-- `sine_core` for `pi d`. -/
def coreOf (d : W64) (j : W) : Sdd :=
  let p := asif_m64_two_prod d 0x400921fb54442d18#64
  asif_m64_sine_core p.hi (dfma d 0x3ca1a62633145c07#64 p.lo) j

/-- The number of steps of 1/512. -/
def steps (g : W64) : W64 := drint (dmul g 0x4080000000000000#64)

/-- What is left after the steps. -/
def rest (g : W64) : W64 := dfma (steps g) 0xbf60000000000000#64 g

/-- A finite number that is not `-0`. -/
def Plain (c : W64) : Prop := c.toNat % 2^63 < 0x7ff0000000000000 ∧ c ≠ 0x8000000000000000#64

instance (c : W64) : Decidable (Plain c) := inferInstanceAs (Decidable (_ ∧ _))

theorem sine_rows : ∀ i < 257, Plain (get (get ASIF_M64_SINE (BitVec.ofNat 32 i)) 0#32) ∧
    Plain (get (get ASIF_M64_SINE (BitVec.ofNat 32 i)) 1#32) := by decide +kernel

/-- **For a zero of either sign `sine_core` gives the row of its table.** -/
theorem core_row (j : W) {x y : W64} (hx : Zero x) (hy : Zero y) : asif_m64_sine_core x y j =
    ⟨get (get ASIF_M64_SINE (sineRow j)) 0#32, get (get ASIF_M64_SINE (sineRow j)) 1#32⟩ := by
  have lt := sineRow_lt j
  have lt' : (256#32 - sineRow j).toNat < 257 := by
    rw [BitVec.toNat_sub]
    have : (256#32).toNat = 256 := rfl
    omega
  have rows (i : W) (l : i.toNat < 257) := row_below (P := fun i =>
    Plain (get (get ASIF_M64_SINE i) 0#32) ∧ Plain (get (get ASIF_M64_SINE i) 1#32)) sine_rows l
  obtain ⟨⟨fsh, nsh⟩, fsl, nsl⟩ := rows _ lt
  obtain ⟨⟨fch, nch⟩, fcl, -⟩ := rows _ lt'
  unfold asif_m64_sine_core
  rw [show cond (BitVec.ult 256#32 j) 256#32 j = sineRow j from rfl]
  dsimp only [asif_m64_two_prod, asif_m64_fast_two_sum]
  revert fsh nsh fsl nsl fch nch fcl
  generalize get (get ASIF_M64_SINE (sineRow j)) 0#32 = sh
  generalize get (get ASIF_M64_SINE (sineRow j)) 1#32 = sl
  generalize get (get ASIF_M64_SINE (256#32 - sineRow j)) 0#32 = ch
  generalize get (get ASIF_M64_SINE (256#32 - sineRow j)) 1#32 = cl
  intro fsh nsh fsl nsl fch nch fcl
  have lit (n : Nat) (h : Plain (BitVec.ofNat 64 n)) :
    Float64.finite (BitVec.ofNat 64 n) ∧ BitVec.ofNat 64 n ≠ minus0 := h
  have hq := zero_mul' hx hx.finite
  have fsh' : Float64.finite (dneg sh) := Nat.lt_of_le_of_lt (Nat.le_of_eq (neg_parts sh).1) fsh
  rw [
    zero_fma hq (a := dneg _) (fin (by decide +kernel)) (lit _ (by decide)).1 (lit _ (by decide)).2,
    zero_fma hq (a := dneg _) (fin (by decide +kernel)) (lit _ (by decide)).1 (lit _ (by decide)).2,
    zero_fma hq (c := dneg _) (lit _ (by decide)).1 (fin (by decide +kernel)) (by decide +kernel),
    zero_fma hq (c := dneg _) (lit _ (by decide)).1 (fin (by decide +kernel)) (by decide +kernel)]
  have ha := zero_mul' hq (a := dneg 0x3fe0000000000000#64) (fin (by decide +kernel))
  have hb := zero_mul' hq (a := dneg 0x3fc5555555555555#64) (fin (by decide +kernel))
  have hp := mul_zero' hx fch
  have hl : Zero (dfma ch x (dneg (dmul ch x))) := by
    rw [dfma_comm]; exact zero_fma_zero hx fch hp.neg
  rw [add_zero' hp fsh nsh, fma_zero hx fsh' fch nch, fma_zero hx fcl fsl nsl,
    zero_fma hy fch fsl nsl]
  have hh : Zero (dsub (dmul ch x) (dsub sh sh)) := zero_add' hp (sub_same fsh).neg
  rw [add_zero' (zero_add' hl hh) fsl nsl]
  have hs : Zero (dfma sh (dmul (dmul x x) (dneg 0x3fe0000000000000#64))
      (dmul ch (dmul x (dmul (dmul x x) (dneg 0x3fc5555555555555#64))))) := by
    rw [dfma_comm]; exact zero_fma_zero ha fsh (mul_zero' (zero_mul' hx hb.finite) fch)
  rw [dadd_comm, add_zero' hs fsl nsl]

/-- **The sign of a rest that is zero does not reach the result.** -/
theorem core_zero (j : W) {d e : W64} (hd : Zero d) (he : Zero e) : coreOf d j = coreOf e j := by
  have key {d : W64} (h : Zero d) : coreOf d j = ⟨get (get ASIF_M64_SINE (sineRow j)) 0#32,
      get (get ASIF_M64_SINE (sineRow j)) 1#32⟩ := by
    have pi : Float64.finite 0x400921fb54442d18#64 := fin (by decide +kernel)
    have p := zero_mul' h pi
    exact core_row j p (zero_fma_zero h (fin (by decide +kernel)) (zero_fma_zero h pi p.neg))
  rw [key hd, key he]

/-- A word up to that of 1/2 is a number from 0 to 1/2. -/
theorem half_in {g : W64} (h : g.toNat ≤ 0x3fe0000000000000) :
    In g (.num 0 0x3fe0000000000000) := by
  have k := key_eq g
  rw [ite_eq_right (by omega), Nat.mod_eq_of_lt (by omega)] at k
  exact .of_key (nan_iff.mpr ⟨by rw [k]; change (-0x7ff0000000000000 : Int) ≤ _; omega,
    by rw [k]; change _ ≤ (0x7ff0000000000000 : Int); omega⟩) (by omega) (by omega)

section
variable {s : W} {g : W64}

theorem guess_sin (c : (s == 0#32) = true) :
    asif_m64_sinpi_guess s g = asif_m64_sine_round (coreOf (rest g) (d2i32 (steps g))) := by
  show asif_m64_sine_round (coreOf (cond (!(s == 0#32)) (dneg (rest g)) (rest g))
    (cond (!(s == 0#32)) (256#32 - d2i32 (steps g)) (d2i32 (steps g)))) = _
  rw [c]; rfl

theorem guess_cos (c : (s == 0#32) = false) :
    asif_m64_sinpi_guess s g =
      asif_m64_sine_round (coreOf (dneg (rest g)) (256#32 - d2i32 (steps g))) := by
  show asif_m64_sine_round (coreOf (cond (!(s == 0#32)) (dneg (rest g)) (rest g))
    (cond (!(s == 0#32)) (256#32 - d2i32 (steps g)) (d2i32 (steps g)))) = _
  rw [c]; rfl

variable (h : g.toNat ≤ 0x3fe0000000000000)
include h

theorem steps_cut : Cuts 32 (steps g) := (Places.turn_steps (half_in h)).1

theorem core_sin (j : W) : Places.FiniteDD (coreOf (rest g) j) := by
  have p := Places.sinpi_core 0#32 (half_in h)
  exact (Places.sine_core j p.hi p.lo).finite (by decide)

theorem core_cos (j : W) : Places.FiniteDD (coreOf (dneg (rest g)) j) := by
  have p := Places.sinpi_core 1#32 (half_in h)
  exact (Places.sine_core j p.hi p.lo).finite (by decide)

theorem rest_num : isNaN64 (rest g) = false := by
  have := half_in h
  unfold rest steps
  num64_range

/-- The program for Apple silicon. -/
theorem core_fnmadd : coreOf (dfma (dneg (steps g)) 0xbf60000000000000#64 (dneg g))
      (256#32 - d2i32 (steps g)) = coreOf (dneg (rest g)) (256#32 - d2i32 (steps g)) := by
  rcases dfma_neg (rest_num h) with e | ⟨a, b⟩
  · exact congrArg (coreOf · _) e
  · exact core_zero _ a b

theorem tiny_finite : Places.FiniteDD
    (let t := dmul g 0x7e70000000000000#64
     let p := asif_m64_two_prod t 0x400921fb54442d18#64
     ⟨p.hi, dfma t 0x3ca1a62633145c07#64 p.lo⟩) := Places.sinpi_tiny (half_in h)
end

end AsIf.Machine.Math64.Trig
