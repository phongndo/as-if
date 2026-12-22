import AsIf.MathCore.SinpiMain

/-! `as_if_cospif_cr` from `2^-14` to `2^23`, and its other branches. -/

namespace AsIf.Sincos
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Grid Fused

/-- `rounded`, with the sign of the result as a word. -/
theorem rounded_word {t : W} {cos three : Bool} (ft : finite t)
    (lo : 2^124 ≤ (val t).natAbs) (hi : (val t).natAbs ≤ 2^147)
    (grid : 2^124 ∣ (val t).natAbs ∨
      (0 < val t ∧ three = !cos ∧ (cos = true → 2^135 ≤ (val t).natAbs)))
    (soft : Soft cos t) : ∃ g m y, Rounded cos t y g m ∧ y.toNat < 2^31 ∧
      fadd (result three cos t).hi (result three cos t).lo =
        y ^^^ signWord (!cos && decide (val t < 0)) := by
  obtain ⟨s, hs, e, neg, posi⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ val t = s*(val t).natAbs ∧
      decide (val t < 0) = decide (s = -1) ∧ (0 < val t → s = 1) := by
    by_cases h : val t < 0
    · exact ⟨-1, .inr rfl, by omega, by simp [h], fun p => by omega⟩
    · exact ⟨1, .inl rfl, by omega, by simp [h], fun _ => rfl⟩
  obtain ⟨g, m, y, R, w⟩ := rounded hs ft e lo hi
    (grid.imp id fun ⟨a, b, c⟩ => ⟨posi a, b, c⟩) soft
  have y31 : y.toNat < 2^31 := by have := R.right.1; omega
  refine ⟨g, m, y, R, y31, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [w, flip_toNat, decide_eq_false (show ¬2^31 ≤ y.toNat by omega), Bool.false_xor, neg,
    Nat.mod_eq_of_lt y31]
  unfold sigma
  cases cos with
  | true => simp
  | false => rcases hs with h | h <;> simp [h]

/-- The body of the C function for `2^-14 ≤ |x| < 2^23` without the table. -/
def cospiBody (x : W) : W :=
  let q := toInt (halves (mag x)) &&& 3#32
  let t := restOf (mag x)
  cond (feq t 0#32) (cond ((q &&& 1#32) != 0) 0#32
      (cond ((q &&& 2#32) != 0) (fneg 0x3f800000#32) 0x3f800000#32)) <|
    let p := asif_mc_sincos_reduced (argOf false t)
    cond (q == 0#32) (fadd p.2.hi p.2.lo) <|
    cond (q == 1#32) (fneg (fadd p.1.hi p.1.lo)) <|
    cond (q == 2#32) (fneg (fadd p.2.hi p.2.lo)) <| fadd p.1.hi p.1.lo

/-- The inputs of the table. -/
def hardCosine : List Nat := [0x390d23e4, 0x398721a7, 0x3edfcdd7]

theorem cospi_ordinary {x : W} (lo : 2^135 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) (soft : hardCosine.contains (x.toNat % 2^31) = false) :
    as_if_cospif_cr x = cospiBody x := by
  have m := mag_eq x
  have a := code_ge (x := x) (c := 0x38800000)
    (by rw [show value F.n 0x38800000 = 2^135 by decide +kernel]; exact lo)
  have b := code_lt (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact hi)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x38800000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have none : search (fun k => cond (x &&& 0x7fffffff#32 == at1 (at2 ASIF_HARD_COSPI (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_COSPI (BitVec.ofNat 32 k)) 1#32)) none) 3 = none := by
    apply search_none
    intro i hi
    have ne : x &&& 0x7fffffff#32 ≠ at1 (at2 ASIF_HARD_COSPI (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      have all : ((List.range 3).all fun i =>
          hardCosine.contains (at1 (at2 ASIF_HARD_COSPI (BitVec.ofNat 32 i)) 0#32).toNat) = true := by
        decide +kernel
      have := List.all_eq_true.mp all i (List.mem_range.mpr hi)
      rw [← h, m, soft] at this
      exact absurd this (by decide)
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_cospif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ (cospiBody x)

/-- The sign of `cos (π*(n/2+t))`, where `|t| ≤ 1/4`. -/
def cosineSign (n : Nat) (t : W) : Bool :=
  xor (decide (n%4 = 1 ∨ n%4 = 2)) (decide (n%2 = 1) && decide (val t < 0))

/-- The value of the C function between `2^-14` and `2^23`. -/
def CospiOutcome (x : W) (n : Nat) : Prop :=
  (val (restOf (mag x)) = 0 ∧ as_if_cospif_cr x =
    if n%2 = 1 then 0#32 else 0x3f800000#32 ^^^ signWord (decide (2 ≤ n%4))) ∨
  (val (restOf (mag x)) ≠ 0 ∧ ∃ g m y, Rounded (decide (n%2 = 0)) (restOf (mag x)) y g m ∧
    y.toNat < 2^31 ∧ as_if_cospif_cr x = y ^^^ signWord (cosineSign n (restOf (mag x))))

/-- Large words are multiples of a large power of two. -/
theorem grain {x : W} (fx : finite x) {e : Nat} (h : 2^(e+23) ≤ (val x).natAbs) :
    2^e ∣ (val x).natAbs := by
  obtain ⟨m, s, eq, hm, -, -⟩ := mantissa fx
  rw [eq] at h ⊢
  have : e ≤ s := by
    apply Nat.le_of_not_lt
    intro lt
    have a := Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (n := s) (show 0 < 2 by decide))
    have b : 2^24*2^s ≤ 2^(e+23) := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 this) m

/-- The only hard sine that is a multiple of `2^-25` is `0x3d80c8a4`. -/
theorem hard_fine : ((hardOf false).all fun w => Nat.beq w 0x3d80c8a4 ||
    Nat.blt 0 (value F.n w % 2^124)) = true := by decide +kernel

/-- Next to 1/2 this sine belongs to the third entry of the table. -/
theorem soft_first {x t : W} (fx : finite x) (e : val t = (val x).natAbs - 2^148)
    (d : 2^124 ∣ (val t).natAbs) (soft : hardCosine.contains (x.toNat % 2^31) = false) :
    Soft false t := by
  unfold Soft
  rw [Bool.eq_false_iff]
  intro h
  have := List.all_eq_true.mp hard_fine _ (List.contains_iff_mem.mp h)
  rw [Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, ← (val_code t).1, Nat.mod_eq_zero_of_dvd d] at this
  have w := this.resolve_right (by omega)
  have v := (val_code t).1
  rw [w] at v
  by_cases p : 0 ≤ val t
  · -- Above 1/2 the grid is too coarse.
    have g := grain (e := 125) fx (by omega)
    have : value F.n 0x3d80c8a4 % 2^125 ≠ 0 := by decide +kernel
    omega
  · have : (val x).natAbs = value F.n 0x3edfcdd7 := by
      have : value F.n 0x3edfcdd7 + value F.n 0x3d80c8a4 = 2^148 := by decide +kernel
      omega
    rw [(val_code x).1] at this
    rw [value_inj this] at soft
    exact absurd soft (by decide)

/-- The hard inputs, their results, and the same numbers as `m/2^g`. -/
def hardCosines : List (Nat × Nat × Nat × Nat) := [
  (0x390d23e4, 0x3f7fffff, 36, 9249764), (0x398721a7, 0x3f7ffffb, 35, 8855975)]

theorem hard_cosines : hardCosines.all (hardOk true as_if_cospif_cr) = true := by decide +kernel
theorem hard_cosines_negative : (hardCosines.all fun e =>
    as_if_cospif_cr (BitVec.ofNat 32 (e.1+2^31)) == BitVec.ofNat 32 e.2.1) = true := by
  decide +kernel
theorem hard_third : as_if_cospif_cr 0x3edfcdd7#32 = 0x3e48fad5#32 ∧
    as_if_cospif_cr 0xbedfcdd7#32 = 0x3e48fad5#32 := by decide +kernel

theorem two_words {x : W} {c : Nat} (h : x.toNat % 2^31 = c) :
    x = BitVec.ofNat 32 c ∨ x = BitVec.ofNat 32 (c+2^31) := by
  have lt := x.isLt
  rcases Nat.lt_or_ge x.toNat (2^31) with l | l
  · left; apply BitVec.eq_of_toNat_eq; rw [toNat_small (by omega)]; omega
  · right; apply BitVec.eq_of_toNat_eq; rw [toNat_small (by omega)]; omega

/-- **The main branch of `cospif`.** -/
theorem cospi_main {x : W} (fx : finite x) (lo : 2^135 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : ∃ n, Halved (mag x) n ∧ CospiOutcome x n := by
  have ma := mag_val x
  obtain ⟨n, H⟩ := halved (mag_fin fx) (by omega) (by omega)
  refine ⟨n, H, ?_⟩
  have rest := H.rest
  have small := H.small
  rw [ma] at rest
  by_cases soft : hardCosine.contains (x.toNat % 2^31) = false
  · have body := cospi_ordinary lo hi soft
    unfold cospiBody at body
    rw [H.int, quadrant] at body
    dsimp only at body
    have ft := H.fin
    have G1 := H.grid
    have G2 := H.grid2
    unfold CospiOutcome
    generalize restOf (mag x) = t at *
    have z : finite 0#32 := by unfold finite; decide
    have v0 : val 0#32 = 0 := by decide +kernel
    by_cases t0 : val t = 0
    · left
      refine ⟨t0, ?_⟩
      rw [(feq_iff ft z).mpr (by rw [t0, v0]), cond_t, bit0, bit1] at body
      rw [body]
      by_cases e : n%2 = 1
      · rw [decide_eq_true e, cond_t, ite_eq_left e]
      · rw [decide_eq_false e, cond_f, ite_eq_right e]
        cases decide (2 ≤ n%4) <;> decide
    · right
      refine ⟨t0, ?_⟩
      have ne : feq t 0#32 = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact t0 (((feq_iff ft z).mp h).trans v0)
      rw [ne, cond_f] at body
      have lo' : 2^124 ≤ (val t).natAbs := by
        by_cases n0 : n = 0
        · subst n0; omega
        · exact Nat.le_of_dvd (by omega) (G1 n0)
      have key : ∃ g m y, Rounded (decide (n%2 = 0)) t y g m ∧ y.toNat < 2^31 ∧
          fadd (result false (decide (n%2 = 0)) t).hi (result false (decide (n%2 = 0)) t).lo =
            y ^^^ signWord (!decide (n%2 = 0) && decide (val t < 0)) := by
        by_cases n0 : n = 0
        · subst n0
          refine rounded_word ft lo' small (.inr ⟨by omega, rfl, fun _ => by omega⟩) ?_
          have code : t.toNat % 2^31 = x.toNat % 2^31 := by
            apply value_inj
            rw [← (val_code t).1, ← (val_code x).1]; omega
          unfold Soft
          rw [code, Bool.eq_false_iff]
          intro h
          have sub : ((hardOf true).all fun w => hardCosine.contains w) = true := by decide
          have := List.all_eq_true.mp sub _ (List.contains_iff_mem.mp h)
          rw [soft] at this
          exact absurd this (by decide)
        · refine rounded_word ft lo' small (.inl (G1 n0)) ?_
          by_cases even : n%2 = 0
          · rw [decide_eq_true even]; exact soft_of_grid soft_cosine (G1 n0)
          · rw [decide_eq_false even]
            by_cases n1 : n = 1
            · subst n1; exact soft_first fx (by omega) (G1 n0) soft
            · exact soft_of_grid soft_sine (G2 (by omega))
      obtain ⟨g, m, y, R, y31, w⟩ := key
      refine ⟨g, m, y, R, y31, ?_⟩
      unfold result pick at w
      generalize asif_mc_sincos_reduced (argOf false t) = p at *
      rw [body]
      unfold cosineSign
      have h4 : n%4 < 4 := Nat.mod_lt _ (by decide)
      have h2 : n%2 = n%4%2 := by omega
      rw [h2] at w ⊢
      generalize n%4 = k at *
      generalize decide (val t < 0) = b at *
      match k, h4 with
      | 0, _ => exact w
      | 1, _ =>
        change fneg (fadd p.1.hi p.1.lo) = _
        rw [show fadd p.1.hi p.1.lo = y ^^^ signWord b from w]
        change (y ^^^ signWord b) ^^^ signWord true = _
        rw [flip_flip]
        cases b <;> rfl
      | 2, _ =>
        change fneg (fadd p.2.hi p.2.lo) = _
        rw [show fadd p.2.hi p.2.lo = y ^^^ signWord false from w]
        change (y ^^^ signWord false) ^^^ signWord true = _
        rw [flip_flip]
        rfl
      | 3, _ =>
        change fadd p.1.hi p.1.lo = _
        rw [show fadd p.1.hi p.1.lo = y ^^^ signWord b from w]
        cases b <;> rfl
  · -- The table.
    rw [Bool.not_eq_false] at soft
    have mem := List.contains_iff_mem.mp soft
    right
    by_cases third : x.toNat % 2^31 = 0x3edfcdd7
    · have vx := (val_code x).1
      rw [third] at vx
      have half : value F.n 0x3edfcdd7 + value F.n 0x3d80c8a4 = 2^148 := by decide +kernel
      have less : value F.n 0x3d80c8a4 < 2^146 ∧ 0 < value F.n 0x3d80c8a4 := by decide +kernel
      have n1 : n = 1 := by omega
      subst n1
      have code : (restOf (mag x)).toNat % 2^31 = 0x3d80c8a4 := by
        apply value_inj
        rw [← (val_code _).1]; omega
      have ok := List.all_eq_true.mp hard_sine (0x3d80c8a4, 0x3e48fad5, 27, 8439972) (by decide)
      obtain ⟨R, -, -⟩ := hard_rounded ok code
      refine ⟨by omega, _, _, _, R, by decide, ?_⟩
      unfold cosineSign
      rw [decide_eq_true (show val (restOf (mag x)) < 0 by omega)]
      rcases two_words third with h | h <;> rw [h]
      · exact hard_third.1
      · exact hard_third.2
    · have mem : x.toNat % 2^31 ∈ hardCosines.map (·.1) := by
        change x.toNat % 2^31 ∈ [0x390d23e4, 0x398721a7]
        unfold hardCosine at mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
      obtain ⟨e, he, ex⟩ := List.mem_map.mp mem
      have ok := List.all_eq_true.mp hard_cosines e he
      have less : ((hardCosines.all fun e => Nat.blt (value F.n e.1) (2^146)) = true) := by
        decide +kernel
      have less := List.all_eq_true.mp less e he
      rw [Nat.blt_eq, ex, ← (val_code x).1] at less
      have n0 : n = 0 := by omega
      subst n0
      have code : (restOf (mag x)).toNat % 2^31 = e.1 := by
        rw [ex]
        apply value_inj
        rw [← (val_code _).1, ← (val_code x).1]; omega
      obtain ⟨R, top, call⟩ := hard_rounded ok code
      have call' := List.all_eq_true.mp hard_cosines_negative e he
      rw [beq_iff_eq] at call'
      refine ⟨by omega, _, _, _, R, by rw [toNat_small (by omega)]; omega, ?_⟩
      change _ = BitVec.ofNat 32 e.2.1 ^^^ 0#32
      rw [BitVec.xor_zero]
      rcases two_words ex.symm with h | h <;> rw [h]
      · exact call
      · exact call'

/-! ### The other branches -/

theorem cospi_nan {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_cospif_cr x = fsub x x := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_cospif_cr
  dsimp only
  rw [c1, cond_t]

/-- `cos (π*x)` rounds to 1. -/
theorem cospi_tiny {x : W} (h : x.toNat % 2^31 < 0x38800000) :
    as_if_cospif_cr x = 0x3f800000#32 := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x38800000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_cospif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

/-- Integers from `2^23` on: the result is 1 or -1. -/
theorem cospi_large {x : W} (fx : finite x) (h : 2^172 ≤ (val x).natAbs) :
    ∃ k : Nat, (val x).natAbs = k*2^149 ∧
      as_if_cospif_cr x = 0x3f800000#32 ^^^ signWord (decide (k%2 = 1)) := by
  have m := mag_eq x
  have f := fields fx
  have v := (val_code x).1
  have a := code_ge (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact h)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  by_cases big : 0x4b800000 ≤ x.toNat % 2^31
  · have c2 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = true := by
      rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
    obtain ⟨k, hk⟩ := grain (e := 150) fx (by
      rw [v, show 2^(150+23) = value F.n 0x4b800000 by decide +kernel]; exact value_le.mpr big)
    refine ⟨2*k, by rw [hk]; omega, ?_⟩
    rw [decide_eq_false (by omega)]
    unfold as_if_cospif_cr
    dsimp only
    rw [c1, cond_f, c2, cond_t]
    rfl
  · have c2 : BitVec.ule 0x4b800000#32 (x &&& 0x7fffffff#32) = false := by
      rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
    have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = true := by
      rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
    have par : ((x &&& 0x7fffffff#32) &&& 1#32 != 0) = decide (x.toNat%2 = 1) := by
      have e : ((x &&& 0x7fffffff#32) &&& 1#32).toNat = x.toNat%2 := by
        rw [and_low _ (k := 1) rfl, m]; omega
      by_cases o : x.toNat%2 = 1
      · rw [decide_eq_true o, bne_iff_ne]; intro z; rw [z] at e; simp at e; omega
      · rw [decide_eq_false o, bne_eq_false_iff_eq]
        apply BitVec.eq_of_toNat_eq; rw [e]; simp; omega
    refine ⟨2^23 + x.toNat%2^31%2^23, ?_, ?_⟩
    · rw [v, value_fields (by omega), show x.toNat%2^31/2^23 - 1 = 149 by omega]
    · unfold as_if_cospif_cr
      dsimp only
      rw [c1, cond_f, c2, cond_f, c3, cond_t, par,
        show (2^23 + x.toNat%2^31%2^23)%2 = x.toNat%2 by omega]
      cases decide (x.toNat%2 = 1) <;> rfl

end AsIf.Sincos
