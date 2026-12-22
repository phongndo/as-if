import AsIf.MathCore.Exp2Right
import AsIf.MathCore.Compare

/-! The branches of the C function `as_if_exp2f_cr`. -/

namespace AsIf.Exp2
open Poly Program MathCore EFT EFT.Lane Grid

/-- The inputs of the table of hard cases. -/
def hardWords : List W := ASIF_HARD_EXP2.map fun l => at1 l 0#32

def outcome (x : W) : W :=
  let r := asif_exp2_df_core x
  asif_mc_scale_df_pow2 r.1 r.2

theorem fields {x : W} (fx : finite x) : x.toNat % 2^31 < 0x7f800000 := by
  have := fx; unfold finite at this; rwa [F_sign, F_inf] at this

/-- The branch for ordinary inputs, table included. -/
theorem ordinary {x : W} (fx : finite x) (big : 2^124 ≤ (val x).natAbs)
    (lo : -150*2^149 < val x) (hi : val x < 128*2^149) (soft : x ∉ hardWords) :
    as_if_exp2f_cr x = outcome x := by
  have f := fields fx
  have mag : 0x33000000 ≤ x.toNat % 2^31 := by
    apply value_le.mp
    rw [← (val_code x).1, value_fields (by decide)]
    exact big
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : fle 0x43000000#32 x = false := by
    refine fle_false (by unfold finite; decide) fx ?_
    rwa [show val 0x43000000#32 = 128*2^149 by decide +kernel]
  have c4 : fle x (fneg 0x43160000#32) = false := by
    refine fle_false fx (by unfold finite; decide) ?_
    rwa [show val (fneg 0x43160000#32) = -150*2^149 by decide +kernel]
  have c5 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_EXP2 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_EXP2 (BitVec.ofNat 32 k)) 1#32)) none) 14 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_EXP2 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 14).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_EXP2 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_exp2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_f, none]
  exact Bool.cond_self _ (outcome x)

/-- The table index and the exponent that the core computes. -/
theorem outcome_eq {x : W} {n : Int} (red : Reduced x n (rest x)) :
    ∃ k : W, k.toInt = n/64 ∧ outcome x = scaled (rest x) (n%64).toNat k := by
  refine ⟨_, high_part (n := n) (by have := red.bound; omega), ?_⟩
  have e := red.int
  have c : cell x = BitVec.ofInt 32 n &&& 63#32 := by unfold cell; rw [e]
  unfold outcome
  rw [core_eq, c, e]
  have g (r j : W) : registers r j = regs r j.toNat := rfl
  rw [g, low_part]

/-! The table of hard cases. -/

/-- The reduced argument of each entry belongs to no other input. -/
theorem pairs_unique : (hardPairs.all fun p => decide ((val p.2).natAbs % 2^125 ≠ 0) &&
    [(p.1:Int), p.1-64].all fun n => decide (2^148 ≤ (val p.2 + n*2^143).natAbs) ||
      hardWords.any fun w => decide (w.toNat % F.sign < F.inf) && decide (val w = val p.2 + n*2^143)) = true := by decide +kernel

theorem soft_of {x r : W} {n : Int} (fx : finite x) (big : 2^124 ≤ (val x).natAbs)
    (red : Reduced x n r) (soft : x ∉ hardWords) : hardPairs.contains ((n%64).toNat, r) = false := by
  rw [Bool.eq_false_iff]
  intro h
  have := List.all_eq_true.mp pairs_unique _ (List.contains_iff_mem.mp h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨coarse, near⟩ := this
  obtain ⟨-, -, rest, small, -⟩ := red
  by_cases s : 2^148 ≤ (val x).natAbs
  · have := grain (e := 125) fx s
    omega
  · have ex : val x = val r + n*2^143 := by omega
    have : n = ((n%64).toNat : Int) ∨ n = ((n%64).toNat : Int) - 64 := by omega
    have := List.all_eq_true.mp near n (by
      rcases this with h | h
      · rw [← h]; exact List.mem_cons_self
      · rw [← h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    rw [Bool.or_eq_true, decide_eq_true_eq, ← ex] at this
    have := this.resolve_left s
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨w, mem, fw, e⟩ := this
    exact soft (word_eq fx fw e.symm (by omega) ▸ mem)

/-- The table entry for `x` passes the comparisons with its two midpoints. -/
def entryOk (x : W) : Bool :=
  let y := as_if_exp2f_cr x
  let n := nearestInt (val x) (2^143)
  let r := val x - n*2^143
  let P := eval (line (n%64).toNat (decide (r < 0)) 149) r.natAbs
  let p := (n/64).toNat
  let q := (-(n/64)).toNat
  decide (y.toNat ≤ 0x7f800000) && decide (0 < y.toNat) && decide (128*r.natAbs ≤ 2^149) &&
  decide (((mid (y.toNat-1)*2^(q+50+8*149) : Nat) : Int) + ((2^(120+8*149+p) : Nat) : Int) <
    P*((2^p : Nat) : Int)) &&
  decide (P*((2^p : Nat) : Int) + ((2^(120+8*149+p) : Nat) : Int) <
    ((mid y.toNat*2^(q+50+8*149) : Nat) : Int))

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel

/-- `x` is `n/64 ± m/2^g`, and `y` is the word that the comparisons of midpoints with the
polynomial for `2^x` select. -/
def Selected (x y : W) : Prop := ∃ (n : Int) (neg : Bool) (g m : Nat), g ≤ 149 ∧ 128*m ≤ 2^g ∧
  val x = n*2^143 + signed neg (m*2^(149-g)) ∧
  Right (eval (line (n%64).toNat neg g) m) g (n/64).toNat (-(n/64)).toNat y

theorem selected_of {x y : W} {n r P : Int} {p q : Nat} (hr : val x - n*2^143 = r)
    (small : 128*r.natAbs ≤ 2^149) (hP : eval (line (n%64).toNat (decide (r < 0)) 149) r.natAbs = P)
    (hp : (n/64).toNat = p) (hq : (-(n/64)).toNat = q) (h : Right P 149 p q y) : Selected x y := by
  subst hP hp hq
  refine ⟨n, decide (r < 0), 149, r.natAbs, Nat.le_refl _, small, ?_, h⟩
  unfold signed
  rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]
  by_cases h : r < 0
  · rw [ite_eq_left (by simp [h])]; omega
  · rw [ite_eq_right (by simp [h])]; omega

theorem selected_entry {x : W} (h : x ∈ hardWords) : Selected x (as_if_exp2f_cr x) := by
  have := List.all_eq_true.mp entries_ok x h
  unfold entryOk at this
  extract_lets y n r P p q at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨top, pos⟩, small⟩, low⟩, high⟩ := this
  exact selected_of (n := n) (r := r) (P := P) (p := p) (q := q) rfl small rfl rfl rfl
    (right_of_check (g := 149) top pos low high)

/-- **The main branch of `exp2f`**, for every input that is not an integer. -/
theorem selected {x : W} (fx : finite x) (big : 2^124 ≤ (val x).natAbs)
    (lo : -150*2^149 < val x) (hi : val x < 128*2^149) (frac : val x % 2^149 ≠ 0) :
    Selected x (as_if_exp2f_cr x) := by
  by_cases soft : x ∈ hardWords
  · exact selected_entry soft
  obtain ⟨n, red⟩ := reduce fx (show (val x).natAbs ≤ 2^157 by omega)
  have red : Reduced x n (rest x) := red
  obtain ⟨k, hk, e⟩ := outcome_eq red
  obtain ⟨neg, g, m, hg, hm, er, right⟩ :=
    core_right fx red big lo hi frac (soft_of fx big red soft) hk
  rw [ordinary fx big lo hi soft, e]
  exact ⟨n, neg, g, m, hg, hm, by have := red.rest; omega, right⟩

/-! Integers. -/

theorem zero_regs : ([0#32, 0x80000000#32].all fun r =>
    runFast 83 85 program [ASIF_EXP2_LO.getD 0 0, ASIF_EXP2_HI.getD 0 0, r] 3 fun h l =>
      decide (h.toNat = 0x3f800000) && decide (l.toNat % 2^31 = 0)) = true := by decide +kernel

theorem pow_split {a b c d : Nat} (h : a+b = c+d) : 2^a*2^b = 2^c*2^d := by
  rw [← Nat.pow_add, ← Nat.pow_add, h]

theorem exact_integer {x : W} (fx : finite x) {K : Int} (e : val x = K*2^149) (lo : -150 < K)
    (hi : K < 128) (ne : K ≠ 0) (soft : x ∉ hardWords) :
    ∃ c < 0x7f800000, (as_if_exp2f_cr x).toNat = c ∧ value F.n c = 2^(149+K).toNat := by
  obtain ⟨n, red⟩ := reduce fx (show (val x).natAbs ≤ 2^157 by omega)
  have red : Reduced x n (rest x) := red
  obtain ⟨k, hk, out⟩ := outcome_eq red
  have n64 : n = 64*K := by have := red.rest; have := red.small; omega
  have r0 : val (rest x) = 0 := by have := red.rest; omega
  subst n64
  rw [show 64*K/64 = K by omega] at hk
  rw [show (64*K%64).toNat = 0 by omega] at out
  have zero : rest x = 0#32 ∨ rest x = 0x80000000#32 := by
    have c := (val_code (rest x)).1
    rw [r0, show Int.natAbs 0 = value F.n 0 by decide +kernel] at c
    have := value_inj c
    have := (rest x).isLt
    rcases Nat.lt_or_ge (rest x).toNat (2^31) with h | h
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  have regs1 := List.all_eq_true.mp zero_regs (rest x) (by
    rcases zero with h | h <;> rw [h] <;> decide)
  have count : (program.map width).sum = 83 := by decide +kernel
  rw [runFast_eq (n := 3) program (r := [ASIF_EXP2_LO.getD 0 0, ASIF_EXP2_HI.getD 0 0, rest x]) _
    rfl (by decide +kernel) (by simp [run_length, count]) (by simp [run_length, count])] at regs1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at regs1
  obtain ⟨h1, l0⟩ := regs1
  have eh : get (regs (rest x) 0) 83 = 0x3f800000#32 := BitVec.eq_of_toNat_eq h1
  have l0 : get (regs (rest x) 0) 85 = 0#32 ∨ get (regs (rest x) 0) 85 = 0x80000000#32 := by
    have l0 : (get (regs (rest x) 0) 85).toNat % 2^31 = 0 := l0
    generalize get (regs (rest x) 0) 85 = l at *
    have := l.isLt
    rcases Nat.lt_or_ge l.toNat (2^31) with h | h
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  obtain ⟨c, hc, vc⟩ := value_pow (e := (149+K).toNat) (by omega)
  refine ⟨c, hc, ?_, vc⟩
  rw [ordinary fx (by omega) (by omega) (by omega) soft, out]
  unfold scaled
  rw [eh]
  have v1 : val 0x3f800000#32 = 2^149 := by decide +kernel
  have fl : finite (get (regs (rest x) 0) 85) ∧ val (get (regs (rest x) 0) 85) = 0 := by
    rcases l0 with h | h <;> rw [h] <;> exact ⟨by unfold finite; decide, by decide +kernel⟩
  generalize get (regs (rest x) 0) 85 = l at *
  have f1 : finite 0x3f800000#32 := by unfold finite; decide
  have sum : fadd 0x3f800000#32 l = 0x3f800000#32 := by
    change add 0x3f800000#32 l = _
    rw [add_val f1 fl.1, fl.2, Int.add_zero]
    exact word_of_store f1 (fun h => by rw [v1] at h; simp at h)
  rw [scale_near (p := K.toNat) (q := (-K).toNat) f1 fl.1 sum (by rw [v1, fl.2]; omega)
    (by rw [v1, fl.2]; omega) (by omega) (by omega) (by omega), v1, fl.2]
  have : (2^149 + 0 : Int).natAbs*2^K.toNat = 2^(-K).toNat*value F.n c := by
    rw [vc, show (2^149 + 0 : Int).natAbs = 2^149 by omega]
    exact pow_split (by omega)
  rw [this]
  exact round_exact F (Nat.pow_pos (by decide)) (by rw [F_inf]; omega)

/-! The other branches. -/

theorem no_integers : (hardWords.all fun x => decide (val x % 2^149 ≠ 0)) = true := by
  decide +kernel

/-- **Integers**: the result is exactly `2^K`. -/
theorem integer {x : W} (fx : finite x) {K : Int} (e : val x = K*2^149) (lo : -150 < K)
    (hi : K < 128) (ne : K ≠ 0) :
    ∃ c < 0x7f800000, (as_if_exp2f_cr x).toNat = c ∧ value F.n c = 2^(149+K).toNat := by
  refine exact_integer fx e lo hi ne fun h => ?_
  have := List.all_eq_true.mp no_integers x h
  simp only [decide_eq_true_eq] at this
  omega

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_exp2f_cr x = fadd x x := by
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  have c3 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_exp2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t, c3, cond_t]

theorem of_infinity : as_if_exp2f_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_exp2f_cr 0xff800000#32 = 0#32 := by decide +kernel

theorem of_zero : as_if_exp2f_cr 0#32 = 0x3f800000#32 ∧
    as_if_exp2f_cr 0x80000000#32 = 0x3f800000#32 := by decide +kernel

theorem of_large {x : W} (fx : finite x) (h : 128*2^149 ≤ val x) :
    as_if_exp2f_cr x = 0x7f800000#32 := by
  have f := fields fx
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro z; rw [z] at m
    have := (val_code x).1
    rw [← m, show value F.n (0#32 : W).toNat = 0 by decide +kernel] at this
    omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : fle 0x43000000#32 x = true := by
    rw [fle_iff (by unfold finite; decide) fx, show val 0x43000000#32 = 128*2^149 by decide +kernel]
    exact h
  unfold as_if_exp2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_small {x : W} (fx : finite x) (h : val x ≤ -150*2^149) : as_if_exp2f_cr x = 0#32 := by
  have f := fields fx
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro z; rw [z] at m
    have := (val_code x).1
    rw [← m, show value F.n (0#32 : W).toNat = 0 by decide +kernel] at this
    omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : fle 0x43000000#32 x = false := by
    refine fle_false (by unfold finite; decide) fx ?_
    rw [show val 0x43000000#32 = 128*2^149 by decide +kernel]
    omega
  have c4 : fle x (fneg 0x43160000#32) = true := by
    rw [fle_iff fx (by unfold finite; decide),
      show val (fneg 0x43160000#32) = -150*2^149 by decide +kernel]
    exact h
  unfold as_if_exp2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

/-- **Arguments near 0** give 1. -/
theorem of_tiny {x : W} (fx : finite x) (h : (val x).natAbs < 2^124) :
    as_if_exp2f_cr x = 0x3f800000#32 := by
  have f := fields fx
  have m := mag_eq x
  by_cases z : x.toNat % 2^31 = 0
  · have := x.isLt
    rcases Nat.lt_or_ge x.toNat (2^31) with l | l
    · rw [show x = 0#32 by apply BitVec.eq_of_toNat_eq; simp; omega]; exact of_zero.1
    · rw [show x = 0x80000000#32 by apply BitVec.eq_of_toNat_eq; simp; omega]; exact of_zero.2
  have mag : x.toNat % 2^31 < 0x33000000 := by
    apply Nat.lt_of_not_le
    intro le
    have := value_le.mpr le
    rw [← (val_code x).1, value_fields (by decide)] at this
    simp at this
    omega
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c3 : fle 0x43000000#32 x = false := by
    refine fle_false (by unfold finite; decide) fx ?_
    rw [show val 0x43000000#32 = 128*2^149 by decide +kernel]
    omega
  have c4 : fle x (fneg 0x43160000#32) = false := by
    refine fle_false fx (by unfold finite; decide) ?_
    rw [show val (fneg 0x43160000#32) = -150*2^149 by decide +kernel]
    omega
  have c5 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_exp2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, c5, cond_t]
  change add 0x3f800000#32 x = _
  have f1 : finite 0x3f800000#32 := by unfold finite; decide
  have v1 : val 0x3f800000#32 = 2^149 := by decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [add_val f1 fx, stored, v1]
  have neg : Fused.negative (2^149 + val x) (Fused.negative (2^149)
      (decide (F.sign ≤ (0x3f800000#32 : W).toNat)) && Fused.negative (val x)
      (decide (F.sign ≤ x.toNat))) = false := by
    unfold Fused.negative; simp; omega
  rw [neg]
  change round F 1 (2^149 + val x).natAbs = 0x3f800000
  refine round_eq_of_bracket F (by decide) (by rw [F_inf]; decide) (.inr ?_) ?_
  · unfold Above
    rw [show value F.n (0x3f800000-1) = 2^149-2^125 by decide +kernel,
      show value F.n (0x3f800000-1+1) = 2^149 by decide +kernel]
    omega
  · unfold Above
    rw [show value F.n 0x3f800000 = 2^149 by decide +kernel,
      show value F.n (0x3f800000+1) = 2^149+2^126 by decide +kernel]
    omega

end AsIf.Exp2
