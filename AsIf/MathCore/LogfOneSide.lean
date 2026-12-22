import AsIf.MathCore.LogfStrips
import AsIf.MathCore.Log2Side

/-! From the kernel's checks to every input of the branch of `logf` near 1. -/

namespace AsIf.Logf
open Poly Real32 MathCore Program EFT EFT.Lane LogTools Grid

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

theorem joined_sound {l : List Strip} {lo hi m : Nat} (h : joined lo l hi = true) (a : lo ≤ m) (b : m < hi) :
    ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  induction l generalizing lo with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    simp only [joined, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.hi
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

theorem oneTarget_mono {x y : Int} (hx : x.natAbs ≤ 2^19) (hy : y.natAbs ≤ 2^19) (le : y ≤ x) :
    oneTarget y ≤ oneTarget x := by
  unfold oneTarget
  match e : oneRaised 0 oneCoeffs with
  | [] | [_] => simp [oneCoeffs, oneRaised] at e
  | c::d::l =>
    refine rises (B := 2^19) hx hy ?_ le
    have ok : (match oneRaised 0 oneCoeffs with
      | _::d::l => decide ((slope (2^19) (0::0::l) : Int) ≤ d)
      | _ => false) = true := by decide +kernel
    rw [e] at ok
    simpa using ok

theorem word_of_code {w : W} {S : Int} (h : w.toNat = round F 1 S.natAbs + (if S < 0 then 2^31 else 0) ∧
    round F 1 S.natAbs ≤ 0x7f800000) : w = sumCode S := by
  obtain ⟨c, top⟩ := h
  apply BitVec.eq_of_toNat_eq
  unfold sumCode
  rw [c, roundOnce_eq, ← roundTo_eq, cancel_scale F (Nat.pow_pos (by decide)), Bool.cond_decide, toNat_small]
  split <;> omega

theorem onePoint_sound {neg : Bool} {n : Nat} (h : onePoint neg n = true) {u : W} (fu : finite u)
    (vu : val u = n*stride neg*2^125) : Side (oneTarget (n*stride neg)) (oneC u) := by
  simp only [onePoint, forceInt_eq] at h
  rw [← vu, ← one_compiled.2.1] at h
  obtain ⟨r, vr, h⟩ := evalI_sound oneM (ws := [u]) one_compiled.2.2.1
    ⟨rfl, fun i hi => by match i, hi with | 0, _ => exact ⟨fu, rfl⟩⟩ h
  change Values r (run (expand 1 oneM) _) at vr
  rw [one_compiled.1] at vr
  have len : (run one [u]).length = 69 := by rw [run_length, one_compiled.2.2.2]; rfl
  have a := vr.2 67 (by rw [len]; decide)
  have b := vr.2 68 (by rw [len]; decide)
  have c := vr.2 66 (by rw [len]; decide)
  rw [len] at a b c
  rw [a.2, b.2, c.2] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.ble_eq, forceWord_eq] at h
  obtain ⟨⟨⟨a0, small⟩, lim⟩, h⟩ := h
  rw [one_eq, word_of_code (rto_sum a.1 b.1 c.1 small a0 lim).2]
  exact side_of_check h

/-- The sizes of an input and its logarithm, from those of the ends of the strip. -/
theorem strip_sizes {f : Int → Int} (z : f 0 = 0) (mono : ∀ x y : Int, x.natAbs ≤ 2^19 → y.natAbs ≤ 2^19 →
    y ≤ x → f y ≤ f x) {neg : Bool} {l h i n : Nat} (lo : l ≤ n) (hi : n < h) (top : h ≤ 2^18+1)
    (x1 : 2^(23-i) ≤ l*(stride neg).natAbs) (x2 : (h-1)*(stride neg).natAbs ≤ 2^(24-i)) :
    2^(23-i) ≤ ((n:Int)*stride neg).natAbs ∧ ((n:Int)*stride neg).natAbs ≤ 2^(24-i) ∧
      (f (l*stride neg)).natAbs ≤ (f (n*stride neg)).natAbs ∧
      (f (n*stride neg)).natAbs ≤ (f ((h-1 : Nat)*stride neg)).natAbs := by
  cases neg with
  | true =>
    rw [show stride true = -1 from rfl] at *
    rw [show (-1:Int).natAbs = 1 from rfl, Nat.mul_one] at x1 x2
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have a := mono (l*(-1)) (n*(-1)) (by omega) (by omega) (by omega)
      have b := mono (0) (l*(-1)) (by omega) (by omega) (by omega)
      omega
    · have a := mono (n*(-1)) ((h-1 : Nat)*(-1)) (by omega) (by omega) (by omega)
      have b := mono (0) (n*(-1)) (by omega) (by omega) (by omega)
      omega
  | false =>
    rw [show stride false = 2 from rfl] at *
    rw [show (2:Int).natAbs = 2 from rfl] at x1 x2
    refine ⟨by omega, by omega, ?_, ?_⟩
    · have a := mono (n*2) (l*2) (by omega) (by omega) (by omega)
      have b := mono (l*2) (0) (by omega) (by omega) (by omega)
      omega
    · have a := mono ((h-1 : Nat)*2) (n*2) (by omega) (by omega) (by omega)
      have b := mono (n*2) (0) (by omega) (by omega) (by omega)
      omega

/-- The first word is much larger than the others. -/
theorem first_large {a b c P : Int} {i r D : Nat} (i23 : i ≤ 23) (r25 : 25 ≤ r) (r27 : r ≤ 27+i)
    (fine : 2*D ≤ 2^(448-r)) (low : 2^24*2^(448-r) ≤ P.natAbs) (high : P.natAbs ≤ 2^25*2^(448-r))
    (sb : (b*2^11).natAbs ≤ 2^(150-i)) (sc : (c*2^11).natAbs ≤ 2^(150-i))
    (near : ((a+b+c)*((2^299 : Nat) : Int) - P).natAbs + 2^368 < D) :
    32*(b.natAbs + c.natAbs) ≤ a.natAbs ∧ a ≠ 0 ∧ a.natAbs ≤ 2^240 := by
  have q0 : 0 < 2^(139-i) := Nat.pow_pos (by decide)
  have q1 : 2^(150-i) = 2^(139-i)*2^11 := by rw [← Nat.pow_add]; congr 1; omega
  have q2 : 2^(139-i)*2^299*128 ≤ 2^24*2^(448-r) := by
    rw [show 128 = 2^7 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q3 : 2^25*2^(448-r) ≤ 2^448 := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [q1] at sb sc
  have sb : b.natAbs ≤ 2^(139-i) := by omega
  have sc : c.natAbs ≤ 2^(139-i) := by omega
  clear q1 i23 r25 r27
  generalize 2^(139-i) = q at *
  generalize 2^(448-r) = H at *
  omega

/-- **Every input of a strip.** -/
theorem strip_sound {neg : Bool} {l : List Strip} (sweep : l.all (Strip.clear neg) = true)
    (edges : l.all (Strip.edges neg) = true)
    (points : (l.flatMap (Strip.points neg)).all (fun p => onePoint p.1 p.2) = true) {s : Strip} (hs : s ∈ l)
    {n : Nat} (lo : s.lo ≤ n) (hi : n < s.hi) {u : W} (fu : finite u) (vu : val u = n*stride neg*2^125) :
    Side (oneTarget (n*stride neg)) (oneC u) := by
  have inside : n - s.lo < s.hi - s.lo := by omega
  have back : s.lo + (n-s.lo) = n := by omega
  have back' : ((n-s.lo : Nat) : Int) + s.lo = n := by omega
  by_cases skip : n - s.lo ∈ s.skip
  · refine onePoint_sound (List.all_eq_true.mp points (neg, n) (List.mem_flatMap.mpr ⟨s, hs, ?_⟩)) fu vu
    exact List.mem_map.mpr ⟨_, skip, by rw [back]⟩
  have cl := List.all_eq_true.mp sweep s hs
  unfold Strip.clear at cl
  by_cases K : s.K = 0
  · rw [ite_eq_left K] at cl
    exact absurd (List.contains_iff_mem.mp (List.all_eq_true.mp cl (n-s.lo) (List.mem_range.mpr inside))) skip
  rw [ite_eq_right K, Sweep.forceMoments_eq, Bool.and_eq_true, Nat.ble_eq] at cl
  obtain ⟨room, cl⟩ := cl
  have ed := List.all_eq_true.mp edges s hs
  simp only [Strip.edges, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at ed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i6, i23⟩, lh⟩, a25⟩, a27⟩, top⟩, x1⟩, x2⟩, fine⟩, low⟩, high⟩ := ed
  have fine := fine.resolve_left K
  have away := fun (z : Int) (hz : z % 2 = 1) =>
    Sweep.sweep_sound (Packed.moments_of 98 s.K) cl (m := n-s.lo) (Nat.lt_of_lt_of_le inside room) skip hz
  have ev : eval (Sweep.move s.lo (oneLine neg)) ((n-s.lo : Nat) : Int) = oneTarget (n*stride neg) := by
    rw [Sweep.eval_move, back']
    unfold oneLine oneTarget
    rw [eval_stretch, Int.mul_comm]
  simp only [ev, show 388-s.a+60 = 448-s.a by omega] at away
  clear cl sweep points edges ev room skip
  -- The size of the result.
  have sizes := strip_sizes (f := oneTarget) (neg := neg) (by decide +kernel) (fun _ _ => oneTarget_mono) lo hi top x1 x2
  obtain ⟨y1, y2, l1, h1⟩ := sizes
  have low := Nat.le_trans low l1
  have high := Nat.le_trans h1 high
  clear l1 h1 x1 x2
  obtain ⟨fa, fb, fc, sb, sc, near⟩ := one_near fu vu i6 i23 y1 y2
  rw [one_eq]
  generalize get (run one [u]) 67 = a at *
  generalize get (run one [u]) 68 = b at *
  generalize get (run one [u]) 66 = c at *
  generalize oneTarget (n*stride neg) = P at *
  have big := first_large i23 a25 a27 (by omega) low high sb sc near
  refine side_of_sum (fun _ => (rto_sum fa fb fc big.1 big.2.1 big.2.2).2) (a := s.a) (by omega) near fine
    (fun z hz => ?_) low high
  have := away z hz
  rwa [Int.natCast_pow]

/-- **Inputs near 1.** The value of `u` is `n*2^-23` or `-n*2^-24`. -/
theorem one_sound {neg : Bool} {u : W} {n : Nat} (fu : finite u) (vu : val u = n*stride neg*2^125)
    (pos : 0 < n) (top : n*(stride neg).natAbs ≤ 2^18) : Side (oneTarget (n*stride neg)) (oneC u) := by
  cases neg with
  | false =>
    have top : n*2 ≤ 2^18 := top
    have ed := plus_edges
    rw [Bool.and_eq_true] at ed
    obtain ⟨s, hs, a, b⟩ := joined_sound ed.2 (m := n) (by omega) (by omega)
    exact strip_sound plus_clear ed.1 plus_points hs a b fu vu
  | true =>
    have top : n*1 ≤ 2^18 := top
    have ed := minus_edges
    rw [Bool.and_eq_true] at ed
    obtain ⟨s, hs, a, b⟩ := joined_sound ed.2 (m := n) (by omega) (by omega)
    exact strip_sound minus_clear ed.1 minus_points hs a b fu vu

end AsIf.Logf
