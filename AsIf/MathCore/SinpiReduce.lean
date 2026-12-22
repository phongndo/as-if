import AsIf.MathCore.Reduce
import AsIf.MathCore.SincosAgree

/-!
The argument reduction of `sinpif`, `cospif` and `tanpif`: `n` is the integer nearest to `2*a`
and `t = a - n/2`. Both are exact. Every `t` belongs to a run of the sweeps.
-/

namespace AsIf.Sincos
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Grid Fused

/-- `rint_spec` for words up to `2^24`. -/
theorem rint_large {a : W} (fa : finite a) (small : (val a).natAbs ≤ 2^173) :
    ∃ n : Int, finite (rintf a) ∧ val (rintf a) = n*2^149 ∧ toInt (rintf a) = BitVec.ofInt 32 n ∧
      2*val a - 2^149 ≤ 2*(n*2^149) ∧ 2*(n*2^149) ≤ 2*val a + 2^149 := by
  have b := nearestInt_bounds (val a) (d := 2^149) (Nat.pow_pos (by decide))
  have shape : rintf a = store (nearestInt (val a) (2^149)*2^149) (decide (F.sign ≤ a.toNat)) := by
    unfold rintf integral ofInteger
    exact ite_eq_left fa
  refine ⟨nearestInt (val a) (2^149), ?_⟩
  generalize nearestInt (val a) (2^149) = n at *
  have cast : ((2^149 : Nat) : Int) = 2^149 := by decide +kernel
  rw [cast] at b
  have fit : EFT.Fits F (n*2^149) := by
    refine fits_of n.natAbs 149 ?_ ?_ (by decide)
    · rw [Int.natAbs_mul]; rfl
    · omega
  have r := (store_result (n*2^149) (decide (F.sign ≤ a.toNat))).exact fit
  rw [← shape] at r
  refine ⟨r.1, r.2, ?_, b.1, b.2⟩
  unfold toInt
  rw [r.2, Int.mul_tdiv_cancel _ (by decide)]

/-- The nearest integer to `2*a`, as a word, and `a - n/2`. -/
def halves (a : W) : W := rintf (fmul a 0x40000000#32)
def restOf (a : W) : W := fsub a (fmul 0x3f000000#32 (halves a))

structure Halved (a : W) (n : Nat) : Prop where
  int : toInt (halves a) = BitVec.ofInt 32 n
  fin : finite (restOf a)
  rest : val (restOf a) = val a - n*2^148
  small : (val (restOf a)).natAbs ≤ 2^147
  bound : n ≤ 2^24
  grid : n ≠ 0 → 2^124 ∣ (val (restOf a)).natAbs
  grid2 : 2 ≤ n → 2^125 ∣ (val (restOf a)).natAbs

theorem halved {a : W} (fa : finite a) (pos : 0 ≤ val a) (hi : val a < 2^172) :
    ∃ n : Nat, Halved a n := by
  obtain ⟨m, s, e, hm, norm, hs⟩ := mantissa fa
  have top : m*2^s < 2^172 := by omega
  have s148 : s ≤ 148 := by
    rcases norm with z | big
    · omega
    · have := Nat.mul_le_mul_right (2^s) big
      rw [← Nat.pow_add] at this
      have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).mp (Nat.lt_of_le_of_lt this top)
      omega
  have two : val 0x40000000#32 = 2^150 := by decide +kernel
  have f2 : finite (0x40000000#32 : W) := by unfold finite; decide
  have half : val 0x3f000000#32 = 2^148 := by decide +kernel
  have fh : finite (0x3f000000#32 : W) := by unfold finite; decide
  have y : finite (fmul a 0x40000000#32) ∧ val (fmul a 0x40000000#32) = 2*val a := by
    refine mul_exact fa f2 (by rw [two]; omega) (fits_of m (s+1) ?_ (Nat.le_of_lt hm) (by omega))
    rw [Int.natAbs_mul, e, Nat.pow_succ]
    change 2*(m*2^s) = m*(2^s*2)
    grind
  obtain ⟨n, fk, vk, ik, lo, up⟩ := rint_large y.1 (by rw [y.2]; omega)
  rw [y.2] at lo up
  have n0 : 0 ≤ n := by omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le n0
  have fk : finite (halves a) := fk
  have vk : val (halves a) = n*2^149 := vk
  have p : finite (fmul 0x3f000000#32 (halves a)) ∧
      val (fmul 0x3f000000#32 (halves a)) = n*2^148 := by
    refine mul_exact fh fk (by rw [half, vk]; omega) (fits_of n 148 ?_ (by omega) (by decide))
    rw [Int.natAbs_mul]; rfl
  -- The grid of the difference.
  have div {k : Nat} (h : k ≤ s) (h' : k ≤ 148) : 2^k ∣ (val a - n*2^148).natAbs := by
    rw [← Int.natAbs_natCast (2^k), Int.natAbs_dvd_natAbs]
    apply Int.dvd_sub
    · rw [← Int.dvd_natAbs, e]
      exact Int.natCast_dvd_natCast.mpr (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) _)
    · apply Int.dvd_mul_of_dvd_right
      have : (2^k : Nat) ∣ 2^148 := Nat.pow_dvd_pow 2 h'
      exact_mod_cast this
  have grow {k : Nat} (big : 2^(k+23) ≤ (val a).natAbs) : k ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt lt
    have a1 : m*2^s < 2^24*2^s := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide))
    have a2 : 2^24*2^s ≤ 2^(k+23) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have small : (val a - n*2^148).natAbs ≤ 2^147 := by omega
  have g124 : n ≠ 0 → 124 ≤ s := fun h => grow (k := 124) (by omega)
  have g125 : 2 ≤ n → 125 ≤ s := fun h => grow (k := 125) (by omega)
  have fit : EFT.Fits F (val a - n*2^148) := by
    by_cases z : n = 0
    · subst z; exact fits_of m s (by omega) (Nat.le_of_lt hm) (by omega)
    · obtain ⟨k, hk⟩ := div (g124 z) (by decide)
      refine fits_of k 124 (by rw [hk, Nat.mul_comm]) ?_ (by decide)
      rw [hk] at small
      have : (2:Nat)^147 = 2^124*2^23 := by decide +kernel
      rw [this] at small
      have := Nat.le_of_mul_le_mul_left small (show 0 < 2^124 by decide +kernel)
      omega
  have r := (sub_result fa p.1).exact (by rw [p.2]; exact fit)
  rw [p.2] at r
  have v : val (restOf a) = val a - n*2^148 := r.2
  exact ⟨n, ik, r.1, v, by rw [v]; exact small, by omega, fun h => by rw [v]; exact div (g124 h) (by decide),
    fun h => by rw [v]; exact div (g125 h) (by decide)⟩

/-- `|t| = m/2^g`. -/
theorem shape_of {t : W} (ft : finite t) (lo : 2^124 ≤ (val t).natAbs)
    (hi : (val t).natAbs ≤ 2^147) : ∃ g m : Nat, 26 ≤ g ∧ g ≤ 48 ∧ 2^23 ≤ m ∧
      (m < 2^24 ∨ g = 26 ∧ m = 2^24) ∧ (val t).natAbs = m*2^(149-g) := by
  obtain ⟨m, s, e, hm, norm, -⟩ := mantissa ft
  rw [e] at lo hi
  have s101 : 101 ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have a := Nat.mul_le_mul (Nat.le_of_lt hm) (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show s ≤ 100 by omega))
    have b : m*2^s < 2^24*2^100 := Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [← Nat.pow_add] at b
    omega
  have big : 2^23 ≤ m := by omega
  have s124 : s ≤ 124 := by
    have := Nat.le_trans (Nat.mul_le_mul_right (2^s) big) hi
    rw [← Nat.pow_add] at this
    have := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp this
    omega
  by_cases c : s = 124
  · subst c
    have : m = 2^23 := by omega
    subst this
    exact ⟨26, 2^24, by decide, by decide, by decide, .inr ⟨rfl, rfl⟩, by rw [e]⟩
  · exact ⟨149-s, m, by omega, by omega, big, .inl hm, by
      rw [e, show 149-(149-s) = s by omega]⟩

/-! ### The run of an input -/

/-- The sine runs of `g`, one after the other. -/
def sineRuns (g : Nat) : List Nat := (List.range 47).filter fun i => Nat.beq (nth i).g g

/-- Runs that follow each other from `b` to `e`. -/
def chain (cos : Bool) (g e : Nat) : Nat → List Nat → Bool
  | b, [] => decide (b = e)
  | b, i::l => decide (i < 60 ∧ (nth i).cos = cos ∧ (nth i).g = g ∧ (nth i).m0 = b) &&
      chain cos g e (nth i).m1 l

theorem chain_sound {cos : Bool} {g e : Nat} {l : List Nat} {b : Nat} (h : chain cos g e b l = true)
    {m : Nat} (lo : b ≤ m) (hi : m < e) : ∃ i < 60, (nth i).cos = cos ∧ (nth i).g = g ∧
      (nth i).m0 ≤ m ∧ m < (nth i).m1 := by
  induction l generalizing b with
  | nil => simp only [chain, decide_eq_true_eq] at h; omega
  | cons i l ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨i60, c, eg, m0⟩, rest⟩ := h
    by_cases inside : m < (nth i).m1
    · exact ⟨i, i60, c, eg, by omega, inside⟩
    · exact ih rest (by omega)

theorem sine_chains : ((List.range' 26 23).all fun g =>
    chain false g (2^24+1) (2^23) (sineRuns g)) = true := by decide +kernel

theorem cosine_chains : ((List.range' 26 12).all fun g =>
    chain true g (2^24+1) (2^23) [21+g]) = true := by decide +kernel

theorem last_run : (nth 59).cos = true ∧ (nth 59).g = 25 ∧ (nth 59).m0 = 0 ∧ (nth 59).m1 = 2^15 := by
  decide +kernel

/-- The inputs whose sine, and whose cosine, comes from a table. -/
def hardOf (cos : Bool) : List Nat := if cos then [0x390d23e4, 0x398721a7] else
  [0x364d79e0, 0x375d7857, 0x386acaf6, 0x3cc90961, 0x3d273e15, 0x3d80c8a4]

/-- No sweep of the sine skips a hard input of the cosine, nor the converse. -/
theorem other_free : ((List.range 60).all fun i => (nth i).skip.all fun n =>
    (hardOf (!(nth i).cos)).all fun w =>
      !Nat.beq (value F.n w) (((nth i).m0+n)*2^(149-(nth i).g))) = true := by decide +kernel

theorem hard_split (cos : Bool) : (hardWords.all fun w =>
    (hardOf cos).contains w || (hardOf (!cos)).contains w) = true := by cases cos <;> decide

/-- `t` is not a hard case. -/
def Soft (cos : Bool) (t : W) : Prop := (hardOf cos).contains (t.toNat % 2^31) = false

/-- The correctly rounded sine or cosine of `π*|t|`. -/
structure Rounded (cos : Bool) (t : W) (y : W) (g m : Nat) : Prop where
  g48 : g ≤ 48
  quarter : 4*m ≤ 2^g
  value : (val t).natAbs = m*2^(149-g)
  right : Right (eval (line cos g) m) (3*g) 0 0 y

theorem rounded {t : W} {s : Int} {cos three : Bool} (hs : s = 1 ∨ s = -1) (ft : finite t)
    (e : val t = s*(val t).natAbs) (lo : 2^124 ≤ (val t).natAbs) (hi : (val t).natAbs ≤ 2^147)
    (grid : 2^124 ∣ (val t).natAbs ∨
      (s = 1 ∧ three = !cos ∧ (cos = true → 2^135 ≤ (val t).natAbs)))
    (soft : Soft cos t) : ∃ g m y, Rounded cos t y g m ∧
      (fadd (result three cos t).hi (result three cos t).lo).toNat =
        y.toNat + (if sigma cos s = 1 then 0 else 2^31) := by
  -- Any run with this input gives the result.
  have key {i m : Nat} (i60 : i < 60) (c : (nth i).cos = cos) (m0 : (nth i).m0 ≤ m)
      (m1 : m < (nth i).m1) (v : (val t).natAbs = m*2^(149-(nth i).g))
      (q : 4*m ≤ 2^(nth i).g) (cov : Covered cos three s (nth i).g m) :
      ∃ g m y, Rounded cos t y g m ∧ (fadd (result three cos t).hi (result three cos t).lo).toNat =
        y.toNat + (if sigma cos s = 1 then 0 else 2^31) := by
    have pos : 0 < m := by
      apply Nat.pos_of_ne_zero; intro z; rw [z, Nat.zero_mul] at v; omega
    obtain ⟨y, r, w⟩ := right_run (m := m) i60 hs three ft m0 pos m1 (by rw [← v]; exact e)
      (by rw [c]; exact cov) (fun mem => by
        rw [Bool.eq_false_iff]
        intro hard
        have x := List.all_eq_true.mp (hard_split cos) _ (List.contains_iff_mem.mp hard)
        rw [show (hardOf cos).contains (t.toNat % 2^31) = false from soft, Bool.false_or] at x
        have f := List.all_eq_true.mp other_free i (List.mem_range.mpr i60)
        rw [c] at f
        have f := List.all_eq_true.mp (List.all_eq_true.mp f _ mem) _ (List.contains_iff_mem.mp x)
        rw [show (nth i).m0 + (m - (nth i).m0) = m by omega, ← v, (val_code t).1] at f
        simp at f)
    rw [c] at r w
    exact ⟨_, m, y, ⟨(ranged i60).shape.1.1.1.1.2, q, v, r⟩, w⟩
  obtain ⟨g, m, g26, g48, m23, m24, v⟩ := shape_of ft lo hi
  have m24' : m < 2^24+1 := by omega
  have quarter : 4*m ≤ 2^g := by
    have : 2^26 ≤ 2^g := Nat.pow_le_pow_right (by decide) g26
    omega
  have cov : Covered cos three s g m := by
    rcases grid with d | ⟨a, b, -⟩
    · refine .inr ?_
      unfold coarse
      rw [Nat.beq_eq]
      rw [v] at d
      apply Nat.mod_eq_zero_of_dvd
      have e1 : 2^124 = 2^(g-25)*2^(149-g) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e1] at d
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.pow_pos (by decide)) d
    · exact .inl ⟨a, b⟩
  cases cos with
  | false =>
    obtain ⟨i, i60, c, eg, m0, m1⟩ := chain_sound (List.all_eq_true.mp sine_chains g
      (List.mem_range'_1.mpr (by omega))) m23 m24'
    subst eg
    exact key i60 c m0 m1 v quarter cov
  | true =>
    by_cases g37 : g ≤ 37
    · obtain ⟨i, i60, c, eg, m0, m1⟩ := chain_sound (List.all_eq_true.mp cosine_chains g
        (List.mem_range'_1.mpr (by omega))) m23 m24'
      subst eg
      exact key i60 c m0 m1 v quarter cov
    · -- Small multiples of `2^-25` belong to the last run.
      have m24 : m < 2^24 := by omega
      have low : (val t).natAbs < 2^135 := by
        rw [v]
        calc m*2^(149-g) < 2^24*2^(149-g) := Nat.mul_lt_mul_of_pos_right m24 (Nat.pow_pos (by decide))
          _ = 2^(173-g) := by rw [← Nat.pow_add]; congr 1; omega
          _ ≤ 2^135 := Nat.pow_le_pow_right (by decide) (by omega)
      have d : 2^124 ∣ (val t).natAbs := by
        rcases grid with d | ⟨-, -, b⟩
        · exact d
        · exact absurd (b rfl) (by omega)
      obtain ⟨j, hj⟩ := d
      have j15 : j < 2^15 := by omega
      obtain ⟨c, eg, m0, m1⟩ := last_run
      refine key (i := 59) (m := j) (by decide) c (by omega) (by omega) ?_ ?_ ?_
      · rw [hj, eg, Nat.mul_comm]
      · rw [eg]; omega
      · refine .inr ?_
        rw [eg]; unfold coarse
        rw [show 25-25 = 0 from rfl, Nat.pow_zero, Nat.mod_one]; rfl

end AsIf.Sincos
