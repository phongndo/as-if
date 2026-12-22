import AsIf.MathCore.Log2Near
import AsIf.MathCore.Log2Decode

/-!
From the kernel's checks to a statement about every input of a run: the rounded sum is the word
that the comparisons of midpoints with the exact polynomial select.
-/

namespace AsIf.Log2
open Poly Program MathCore EFT.Lane LogTools

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

/-- The polynomial for an input and its exponent, in units of `2^-448`. -/
def target (j m : Nat) (e : Int) : Int := eval (line j) m + e*2^448

theorem line_mono {j m n : Nat} (hj : j < 65) (le : m ≤ n) (lo : cellLo j ≤ m) (hi : n < cellHi j) :
    eval (line j) m ≤ eval (line j) n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, left, right⟩ := cell hj
  rw [eval_line, eval_line]
  generalize reciprocals.getD j 0 = I at *
  have a := Nat.mul_le_mul_right I (show 2^23+cellLo j ≤ 2^23+m by omega)
  have b := Nat.mul_le_mul_right I (show 2^23+m ≤ 2^23+n by omega)
  have c := Nat.mul_le_mul_right I (show 2^23+n ≤ 2^23+cellHi j by omega)
  generalize (2^23+m)*I = X at *
  generalize (2^23+n)*I = Y at *
  refine Int.add_le_add_left ?_ _
  match e : raised 0 coeffs with
  | [] | [_] => simp [coeffs, raised] at e
  | c::d::l =>
    refine rises (B := 77*2^18) (by omega) (by omega) ?_ (by omega)
    have ok : (match raised 0 coeffs with
      | _::d::l => decide ((slope (77*2^18) (0::0::l) : Int) ≤ d)
      | _ => false) = true := by decide +kernel
    rw [e] at ok
    simpa using ok

/-- The bounds of a run: its cell, the binade of its results and the size of its exponents. -/
noncomputable def edgesOk (es : List Int) (u : Run) : Bool :=
  Nat.blt u.j 65 && Nat.ble (cellLo u.j) u.lo && Nat.blt u.lo u.hi && Nat.ble u.hi (cellHi u.j) &&
  Nat.ble 17 u.a && Nat.ble u.a 150 && (Nat.beq u.K 0 || Nat.ble (2*margin u.a) (2^(448-u.a))) &&
  forceInt (eval (line u.j) u.lo) fun p => forceInt (eval (line u.j) (u.hi-1 : Nat)) fun q =>
  forceNat (2^24*2^(448-u.a)) fun H => es.all fun e =>
    ((decide ((H:Int) ≤ p + e*2^448) && decide (q + e*2^448 ≤ (2*H : Nat))) ||
      (decide (-((2*H : Nat):Int) ≤ p + e*2^448) && decide (q + e*2^448 ≤ -(H:Int)))) &&
    (exponents (25-u.a)).any fun x => decide ((e*2^160 - x.1).natAbs ≤ x.2)

/-- The runs cover all inputs from `lo` to `hi`. -/
def chain : Nat → List Run → Nat → Bool
  | lo, [], hi => Nat.beq lo hi
  | lo, u::l, hi => Nat.beq u.lo lo && chain u.hi l hi

theorem chain_sound {l : List Run} {lo hi m : Nat} (h : chain lo l hi = true) (a : lo ≤ m) (b : m < hi) :
    ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  induction l generalizing lo with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    simp only [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.hi
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- The word of an exponent. -/
def expWord (e : Int) : W := ofInt (BitVec.ofInt 32 e)

theorem exp_words : ((List.range 277).all fun i => let w := expWord (i-149)
    decide (w.toNat % F.sign < F.inf) && decide (val w = ((i:Int)-149)*2^149)) = true := by decide +kernel

theorem exp_word {e : Int} (lo : -149 ≤ e) (hi : e < 128) : finite (expWord e) ∧ val (expWord e) = e*2^149 := by
  have := List.all_eq_true.mp exp_words (e+149).toNat (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rwa [show (((e+149).toNat : Nat) : Int) - 149 = e by omega] at this

/-- The rounded result, without the table of hard cases. -/
def roundC (j m : Nat) (e : Int) : W := fadd (sumC j m (expWord e)).hi (sumC j m (expWord e)).lo

theorem point_sound {es : List Int} {u : Run} {n : Nat} (h : pointOk es u n = true) (lt : n < u.hi-u.lo)
    {e : Int} (he : e ∈ es) (v : valid e (u.lo+n) = true) :
    Side (target u.j (u.lo+n) e) (roundC u.j (u.lo+n) e) ∨ word e (u.lo+n) ∈ hardWords := by
  unfold pointOk at h
  rw [Bool.or_eq_true, Nat.ble_eq] at h
  have h := h.resolve_left (by omega)
  simp only [forceNat_eq] at h
  have c1 : (reduction.map width).sum = 9 := by decide +kernel
  have c2 : (body.map width).sum = 108 := by decide +kernel
  have c3 : (tail.map width).sum = 18 := by decide +kernel
  rw [runFast_eq (n := 2) reduction _ rfl (by decide +kernel) (by simp [run_length, c1]) (by simp [run_length, c1]),
    runFast_eq (n := 2) body _ rfl (by decide +kernel) (by simp [run_length, c2]) (by simp [run_length, c2]),
    forceInt_eq] at h
  have h := List.all_eq_true.mp h e he
  simp only [Bool.or_eq_true, v, Bool.not_true, Bool.false_eq_true, or_false] at h
  rcases h with h | h
  · left
    rw [forceWord_eq, runFast_eq (n := 5) tail _ rfl (by decide +kernel) (by simp [run_length, c3])
      (by simp [run_length, c3]), forceWord_eq, addFast_eq] at h
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at h
    have h := side_of_check h
    unfold target roundC sumC expWord significand fadd
    rw [reduce_eq, body_eq, tail_eq]
    dsimp only
    exact h
  · exact .inr (List.contains_iff_mem.mp h)

/-- **Every input of a run**, for every exponent that the run serves. -/
theorem run_sound {es : List Int} {l : List Run} (sweep : l.all Run.clear = true)
    (points : (pairs l).all (pairOk es) = true) (edges : l.all (edgesOk es) = true) {u : Run} (hu : u ∈ l)
    {m : Nat} (lo : u.lo ≤ m) (hi : m < u.hi) {e : Int} (he : e ∈ es) (e1 : -149 ≤ e) (e2 : e < 128)
    (v : valid e m = true) :
    m < 2^23 ∧ u.j = (m+2^16)/2^17 ∧ (Side (target u.j m e) (roundC u.j m e) ∨ word e m ∈ hardWords) := by
  have inside : m - u.lo < u.hi - u.lo := by omega
  have back : u.lo + (m-u.lo) = m := by omega
  have back' : ((m-u.lo : Nat) : Int) + u.lo = m := by omega
  have ed := List.all_eq_true.mp edges u hu
  simp only [edgesOk, forceInt_eq, forceNat_eq, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    Bool.or_eq_true, Nat.beq_eq, List.all_eq_true] at ed
  obtain ⟨⟨⟨⟨⟨⟨⟨j65, c1⟩, c2⟩, c3⟩, a17⟩, a150⟩, fine⟩, ed⟩ := ed
  have cl : cellLo u.j = u.j*2^17 - 2^16 := rfl
  have ch : cellHi u.j ≤ u.j*2^17 + 2^16 ∧ cellHi u.j ≤ 2^23 := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨range, size⟩ := ed e he
  have a448 : u.a + (448-u.a) = 448 := by clear range size ed fine; omega
  by_cases skip : m - u.lo ∈ u.skip
  · have : pointOk es u (m-u.lo) = true := List.all_eq_true.mp points (u, m-u.lo)
      (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨_, skip, rfl⟩⟩)
    have := point_sound this inside he (by rw [back]; exact v)
    rw [back] at this
    exact this
  left
  have cl := List.all_eq_true.mp sweep u hu
  unfold Run.clear at cl
  by_cases K : u.K = 0
  · rw [ite_eq_left K] at cl
    exact absurd (List.contains_iff_mem.mp (List.all_eq_true.mp cl (m-u.lo) (List.mem_range.mpr inside))) skip
  rw [ite_eq_right K, Sweep.forceMoments_eq, Bool.and_eq_true, Nat.ble_eq] at cl
  obtain ⟨room, cl⟩ := cl
  have fine := fine.resolve_left K
  -- The size of the result.
  simp only [decide_eq_true_eq] at range
  have low := line_mono j65 lo c1 (by omega : m < cellHi u.j)
  have high := line_mono j65 (show m ≤ u.hi-1 by omega) (by omega) (by omega : u.hi-1 < cellHi u.j)
  have p25 : 2^25*2^(448-u.a) = 2*(2^24*2^(448-u.a)) := by
    rw [show (2:Nat)^25 = 2*2^24 from rfl, Nat.mul_assoc]
  obtain ⟨x, hx, sx⟩ := List.any_eq_true.mp size
  obtain ⟨fw, vw⟩ := exp_word e1 e2
  obtain ⟨fh, fl, near⟩ := sum_near j65 a17 (by omega : cellLo u.j ≤ m) (by omega) fw vw hx (of_decide_eq_true sx)
  refine side_of_sweep fh fl a150 near fine (fun z hz => ?_) (by unfold target; omega) (by unfold target; omega)
  -- The exponent moves the midpoints by an even number of steps.
  have two : (2:Int)^448 = 2^u.a*((2^(448-u.a) : Nat) : Int) := by
    rw [Int.natCast_pow]
    change (2:Int)^448 = 2^u.a*(2:Int)^(448-u.a)
    rw [← Int.pow_add, a448]
  have even : (2:Int)^u.a % 2 = 0 := by
    rw [show u.a = (u.a-1)+1 by omega, Int.pow_succ, Int.mul_emod_left]
  have := Sweep.sweep_sound (Packed.moments_of 98 u.K) cl (m := m-u.lo) (Nat.lt_of_lt_of_le inside room) skip
    (z := z - e*2^u.a) (by
      have : e*2^u.a % 2 = 0 := by rw [Int.mul_emod, even]; simp
      omega)
  rw [Sweep.eval_move, back', show 388-u.a+60 = 448-u.a by omega] at this
  unfold target
  rw [two]
  have e3 : eval (line u.j) m + e*(2^u.a*((2^(448-u.a) : Nat) : Int)) - z*((2^(448-u.a) : Nat) : Int) =
      eval (line u.j) m - (z - e*2^u.a)*2^(448-u.a) := by
    rw [Int.natCast_pow]
    change _ + e*(2^u.a*(2:Int)^(448-u.a)) - z*(2:Int)^(448-u.a) = _
    generalize (2:Int)^(448-u.a) = H
    grind
  rw [e3]
  exact this

end AsIf.Log2
