import AsIf.MathCore.Softsign

/-!
The branches of `as_if_softsignf_cr`, and the inputs that the sweep skips. The kernel runs the
arithmetic on each of them and compares the result with its two midpoints.
-/

namespace AsIf.Softsign

set_option Elab.async false

open Alg Grid EFT EFT.Lane MathCore
open Sweep (forceNat forceNat_eq)

def hardWords : List W := ASIF_HARD_SOFTSIGN.map fun l => at1 l 0#32

/-- The pair before the last rounding. -/
def core (x : W) : DF := asif_df_div ⟨x, 0#32⟩ (asif_df_2sum 0x3f800000#32 (x &&& 0x7fffffff#32))

theorem ordinary {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4c000000)
    (soft : x ∉ hardWords) : as_if_softsignf_cr x = fadd (core x).hi (core x).lo := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x4c000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_SOFTSIGN (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_SOFTSIGN (BitVec.ofNat 32 k)) 1#32)) none) 22 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_SOFTSIGN (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 22).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_SOFTSIGN (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_softsignf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ (fadd (core x).hi (core x).lo)

/-- `w` has the sign of the input, and `P/Q` lies between the two midpoints next to `w`. -/
def between (neg : Bool) (P Q : Nat) (w : W) : Bool :=
  let m := w.toNat % 2^31
  Nat.beq (w.toNat / 2^31) (if neg then 1 else 0) && Nat.blt 0 m && Nat.blt m 0x7f800000 &&
  Nat.blt (mid (m-1) * Q) (P*2^150) && Nat.blt (P*2^150) (mid m * Q)

noncomputable def pointOk (neg : Bool) (b X : Nat) : Bool :=
  forceWord (wordOf neg b X) fun x =>
  forceNat (X*unitOf b) fun P => forceNat (baseOf b + P) fun Q =>
  cond (hardWords.contains x) (between neg P Q (as_if_softsignf_cr x))
    (forceWord (x &&& 0x7fffffff#32) fun a => twoSumF 0x3f800000#32 a fun d =>
      dfDivF ⟨x, 0#32⟩ d fun r => addF r.hi r.lo fun w => between neg P Q w)

noncomputable def pointsOk (l : List Run) : Bool :=
  l.all fun u => u.skip.all fun X => pointOk false u.b X && pointOk true u.b X

/-- The table entries, which the bloom filter lets through or not. -/
noncomputable def entryOk (x : W) : Bool :=
  pointOk (Nat.ble (2^31) x.toNat) (x.toNat % 2^31 / 2^23) (2^23 + x.toNat % 2^23)

theorem pointOk_eq (neg : Bool) (b X : Nat) (lo : 0x33000000 ≤ (wordOf neg b X).toNat % 2^31)
    (hi : (wordOf neg b X).toNat % 2^31 < 0x4c000000) (h : pointOk neg b X = true) :
    between neg (X*unitOf b) (baseOf b + X*unitOf b) (as_if_softsignf_cr (wordOf neg b X)) = true := by
  simp only [pointOk, forceWord_eq, forceNat_eq, twoSumF_eq, dfDivF_eq, addF_eq] at h
  cases c : hardWords.contains (wordOf neg b X) with
  | true => rwa [c, cond_t] at h
  | false =>
    rw [c, cond_f] at h
    rwa [ordinary lo hi fun mem => by rw [List.contains_iff_mem.mpr mem] at c; cases c]

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel
/-! A few runs in each theorem, to bound the memory of the kernel. -/

theorem points0 : pointsOk ((runs.drop 0).take 10) = true := by decide +kernel
theorem points10 : pointsOk ((runs.drop 10).take 10) = true := by decide +kernel
theorem points20 : pointsOk ((runs.drop 20).take 10) = true := by decide +kernel
theorem points30 : pointsOk ((runs.drop 30).take 10) = true := by decide +kernel
theorem points40 : pointsOk ((runs.drop 40).take 10) = true := by decide +kernel
theorem points50 : pointsOk ((runs.drop 50).take 10) = true := by decide +kernel
theorem points60 : pointsOk ((runs.drop 60).take 10) = true := by decide +kernel
theorem points70 : pointsOk ((runs.drop 70).take 10) = true := by decide +kernel

theorem points_split {l : List Run} (n : Nat) (h : pointsOk (l.take n) = true)
    (g : pointsOk (l.drop n) = true) : pointsOk l = true := by
  unfold pointsOk at *
  rw [← List.take_append_drop n l, List.all_append, h, g]; rfl

theorem points_ok : pointsOk runs = true := by
  refine points_split 10 points0 ?_
  refine points_split 10 points10 ?_
  rw [List.drop_drop]
  refine points_split 10 points20 ?_
  rw [List.drop_drop]
  refine points_split 10 points30 ?_
  rw [List.drop_drop]
  refine points_split 10 points40 ?_
  rw [List.drop_drop]
  refine points_split 10 points50 ?_
  rw [List.drop_drop]
  refine points_split 10 points60 ?_
  rw [List.drop_drop]
  exact points70

/-! The other branches. -/

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_softsignf_cr x = fadd x x := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_softsignf_cr
  dsimp only
  rw [c1, cond_t]

theorem of_infinity : as_if_softsignf_cr 0x7f800000#32 = 0x3f800000#32 ∧
    as_if_softsignf_cr 0xff800000#32 = 0xbf800000#32 := by decide +kernel

theorem of_small {x : W} (h : x.toNat % 2^31 < 0x33000000) : as_if_softsignf_cr x = x := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_softsignf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

theorem of_large {x : W} (h : 0x4c000000 ≤ x.toNat % 2^31) (f : x.toNat % 2^31 < 0x7f800000) :
    as_if_softsignf_cr x = (x &&& 0x80000000#32) ||| 0x3f800000#32 := by
  have m := mag_eq x
  have c1 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ule 0x4c000000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_softsignf_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t]

/-- The points that are checked directly. -/
theorem point_of {x : W} (lo : 0x33000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4c000000)
    (h : x ∈ hardWords ∨ ∃ u ∈ runs, u.b = x.toNat % 2^31 / 2^23 ∧ 2^23 + x.toNat % 2^23 ∈ u.skip) :
    let b := x.toNat % 2^31 / 2^23
    let P := (2^23 + x.toNat % 2^23)*unitOf b
    between (decide (2^31 ≤ x.toNat)) P (baseOf b + P) (as_if_softsignf_cr x) = true := by
  intro b P
  have split := word_split x (by omega)
  have ok : pointOk (decide (2^31 ≤ x.toNat)) b (2^23 + x.toNat % 2^23) = true := by
    rcases h with h | ⟨u, hu, e, mem⟩
    · have := List.all_eq_true.mp entries_ok x h
      unfold entryOk at this
      rwa [show Nat.ble (2^31) x.toNat = decide (2^31 ≤ x.toNat) by
        rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]] at this
    · have := List.all_eq_true.mp (List.all_eq_true.mp points_ok u hu) _ mem
      rw [Bool.and_eq_true, e] at this
      cases decide (2^31 ≤ x.toNat)
      · exact this.1
      · exact this.2
  have := pointOk_eq (decide (2^31 ≤ x.toNat)) b (2^23 + x.toNat % 2^23)
    (by rw [← split]; exact lo) (by rw [← split]; exact hi) ok
  rwa [← split] at this

end AsIf.Softsign
