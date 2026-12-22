import AsIf.MathCore.Log2Side
import AsIf.MathCore.Log2Sweep1
import AsIf.MathCore.Log2Sweep2
import AsIf.MathCore.Log2Sweep3
import AsIf.MathCore.Log2Sweep4
import AsIf.MathCore.Log2Points1
import AsIf.MathCore.Log2Points2

/-! The C function `as_if_log2f_cr` for every positive finite input, and its other branches. -/

namespace AsIf.Log2
open Poly Program MathCore EFT.Lane LogTools

set_option maxRecDepth 100000
set_option exponentiation.threshold 600
set_option Elab.async false

theorem edges24 : ((big 24).all (edgesOk (exponentsOf 0)) && chain 0 (big 24) (2^23)) = true := by
  decide +kernel
theorem edges23 : ((big 23).all (edgesOk (exponentsOf 1)) && chain 0 (big 23) (2^23)) = true := by
  decide +kernel
theorem edges22 : ((big 22).all (edgesOk (exponentsOf 2)) && chain 0 (big 22) (2^23)) = true := by
  decide +kernel
theorem edges21 : ((big 21).all (edgesOk (exponentsOf 3)) && chain 0 (big 21) (2^23)) = true := by
  decide +kernel
theorem edges20 : ((big 20).all (edgesOk (exponentsOf 4)) && chain 0 (big 20) (2^23)) = true := by
  decide +kernel
theorem edges19 : ((big 19).all (edgesOk (exponentsOf 5)) && chain 0 (big 19) (2^23)) = true := by
  decide +kernel
theorem edges18 : ((big 18).all (edgesOk (exponentsOf 6)) && chain 0 (big 18) (2^23)) = true := by
  decide +kernel
theorem edges17 : ((big 17).all (edgesOk (exponentsOf 7)) && chain 0 (big 17) (2^23)) = true := by
  decide +kernel

theorem edges_ones : (ones.all (edgesOk [0]) && chain 1 ones (2^23)) = true := by decide +kernel

theorem edges_halves : (halves.all (edgesOk [-1]) && chain 1 halves (2^23)) = true := by decide +kernel

theorem exponent_classes : ((List.range 277).all fun i => i == 149 || i == 148 ||
    (List.range 8).any fun k => (exponentsOf k).contains ((i:Int)-149)) = true := by decide +kernel

theorem big_checks {k : Nat} (h : k < 8) : (big (24-k)).all Run.clear = true ∧
    (pairs (big (24-k))).all (pairOk (exponentsOf k)) = true ∧
    ((big (24-k)).all (edgesOk (exponentsOf k)) && chain 0 (big (24-k)) (2^23)) = true := by
  match k, h with
  | 0, _ => exact ⟨sweep24, points24, edges24⟩
  | 1, _ => exact ⟨sweep23, points23, edges23⟩
  | 2, _ => exact ⟨sweep22, points22, edges22⟩
  | 3, _ => exact ⟨sweep21, points21, edges21⟩
  | 4, _ => exact ⟨sweep20, points20, edges20⟩
  | 5, _ => exact ⟨sweep19, points19, edges19⟩
  | 6, _ => exact ⟨sweep18, points18, edges18⟩
  | 7, _ => exact ⟨sweep17, points17, edges17⟩

/-- **Every input that is not a power of two**: the arithmetic selects the right word, unless the
input is in the table of hard cases. -/
theorem all_inputs {m : Nat} (m0 : 0 < m) (m1 : m < 2^23) {e : Int} (e1 : -149 ≤ e) (e2 : e < 128)
    (v : valid e m = true) : Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨
      word e m ∈ hardWords := by
  have go {es : List Int} {l : List Run} {lo : Nat} (sw : l.all Run.clear = true)
      (pt : (pairs l).all (pairOk es) = true) (ed : (l.all (edgesOk es) && chain lo l (2^23)) = true)
      (hlo : lo ≤ m) (he : e ∈ es) : Side (target ((m+2^16)/2^17) m e) (roundC ((m+2^16)/2^17) m e) ∨
        word e m ∈ hardWords := by
    rw [Bool.and_eq_true] at ed
    obtain ⟨u, hu, a, b⟩ := chain_sound ed.2 hlo m1
    have := run_sound sw pt ed.1 hu a b he e1 e2 v
    rw [← this.2.1]
    exact this.2.2
  by_cases z : e = 0
  · exact go sweep_ones points_ones edges_ones m0 (by rw [z]; exact List.mem_singleton.mpr rfl)
  by_cases o : e = -1
  · exact go sweep_halves points_halves edges_halves m0 (by rw [o]; exact List.mem_singleton.mpr rfl)
  have := List.all_eq_true.mp exponent_classes (e+149).toNat (List.mem_range.mpr (by omega))
  rw [show (((e+149).toNat : Nat) : Int) - 149 = e by omega] at this
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  have := this.resolve_left (by omega)
  obtain ⟨k, hk, mem⟩ := List.any_eq_true.mp this
  have hk := List.mem_range.mp hk
  obtain ⟨sw, pt, ed⟩ := big_checks hk
  exact go sw pt ed (Nat.zero_le _) (List.contains_iff_mem.mp mem)

/-! The C function. -/

/-- The value of the main branch. -/
def outcome (x : W) : W :=
  let r := decode x
  let mant : W := r.1 &&& 0x7fffff#32
  cond (mant == 0#32) (ofInt r.2) (let j := ((mant + 0x10000#32) >>> 17).toNat
    fadd (tailC (bodyC (reduceC (0x3f800000#32 ||| mant) (ASIF_LOG2_INVC.getD j 0)))
      ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ (ofInt r.2)).hi
    (tailC (bodyC (reduceC (0x3f800000#32 ||| mant) (ASIF_LOG2_INVC.getD j 0)))
      ⟨ASIF_LOG2_HI.getD j 0, ASIF_LOG2_LO.getD j 0⟩ (ofInt r.2)).lo)

theorem ordinary {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000) (soft : x ∉ hardWords) :
    as_if_log2f_cr x = outcome x := by
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c3 : (x &&& 0x80000000#32 != 0) = false := by
    rw [bne_eq_false_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq, Nat.div_eq_of_lt (by omega)]; rfl
  have c4 : (x == 0x7f800000#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at top; simp at top
  have none : search (fun k => cond (x == at1 (at2 ASIF_HARD_LOG2 (BitVec.ofNat 32 k)) 0#32)
      (some (at1 (at2 ASIF_HARD_LOG2 (BitVec.ofNat 32 k)) 1#32)) none) 49 = none := by
    apply search_none
    intro i hi
    have ne : x ≠ at1 (at2 ASIF_HARD_LOG2 (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      apply soft
      rw [h]
      have all : ((List.range 49).all fun i =>
          hardWords.contains (at1 (at2 ASIF_HARD_LOG2 (BitVec.ofNat 32 i)) 0#32)) = true := by
        decide +kernel
      exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_log2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ (outcome x)

/-- The main branch on the fields of the input. -/
theorem outcome_eq {x : W} {e : Int} {m : Nat} (d : Decoded x e m) :
    outcome x = if m = 0 then expWord e else roundC ((m+2^16)/2^17) m e := by
  have b := d.bound
  have he : (decode x).2 = BitVec.ofInt 32 e := by rw [← d.exp, BitVec.ofInt_toInt]
  have hm : (decode x).1 &&& 0x7fffff#32 = BitVec.ofNat 32 m := by
    apply BitVec.eq_of_toNat_eq; rw [d.frac, toNat_small (by omega)]
  unfold outcome
  dsimp only
  rw [he, hm]
  by_cases z : m = 0
  · subst z; rfl
  have c : (BitVec.ofNat 32 m == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have := congrArg BitVec.toNat h
    rw [toNat_small (by omega)] at this
    exact z this
  have j : ((BitVec.ofNat 32 m + 0x10000#32) >>> 17).toNat = (m+2^16)/2^17 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, toNat_small (by omega), Nat.shiftRight_eq_div_pow,
      show (0x10000#32 : W).toNat = 2^16 from rfl, Nat.mod_eq_of_lt (by omega)]
  have s : 0x3f800000#32 ||| BitVec.ofNat 32 m = significand m := by
    apply BitVec.eq_of_toNat_eq
    rw [or_eq_add (k := 23) (by rw [toNat_small (by omega)]; exact b) (by decide), toNat_small (n := m) (by omega)]
    exact (toNat_small (n := 0x3f800000+m) (by omega)).symm
  rw [c, cond_f, ite_eq_right z, j, s]
  rfl

/-- The table entry for `x` passes the comparisons with its two midpoints. -/
def entryOk (x : W) : Bool :=
  let m := ((decode x).1 &&& 0x7fffff#32).toNat
  decide (m ≠ 0) && sideOk (target ((m+2^16)/2^17) m (decode x).2.toInt) (as_if_log2f_cr x)

theorem entries_ok : hardWords.all entryOk = true := by decide +kernel

/-- **Positive finite inputs** `2^e*(1 + m/2^23)`. A power of two gives `e`. -/
theorem selected {x : W} (pos : 0 < x.toNat) (top : x.toNat < 0x7f800000) :
    ∃ e m, Decoded x e m ∧ ((m = 0 ∧ as_if_log2f_cr x = expWord e) ∨
      (0 < m ∧ Side (target ((m+2^16)/2^17) m e) (as_if_log2f_cr x))) := by
  obtain ⟨e, m, d⟩ := decoded pos top
  refine ⟨e, m, d, ?_⟩
  by_cases hard : x ∈ hardWords
  · have := List.all_eq_true.mp entries_ok x hard
    unfold entryOk at this
    dsimp only at this
    rw [d.frac, d.exp, Bool.and_eq_true, decide_eq_true_eq] at this
    exact .inr ⟨by omega, side_of_check this.2⟩
  rw [ordinary pos top hard, outcome_eq d]
  by_cases z : m = 0
  · exact .inl ⟨z, ite_eq_left z⟩
  · right
    rw [ite_eq_right z]
    refine ⟨by omega, (all_inputs (by omega) d.bound d.low d.high d.valid).resolve_right ?_⟩
    rw [← d.word]; exact hard

/-! The other branches. -/

theorem of_zero : as_if_log2f_cr 0#32 = 0xff800000#32 ∧ as_if_log2f_cr 0x80000000#32 = 0xff800000#32 := by
  decide +kernel

theorem of_infinity : as_if_log2f_cr 0x7f800000#32 = 0x7f800000#32 := by decide +kernel

theorem of_nan {x : W} (h : 0x7f800000 < x.toNat % 2^31) : as_if_log2f_cr x = fadd x x := by
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  unfold as_if_log2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_t]

theorem of_negative {x : W} (h : 0x80000000 < x.toNat) (top : x.toNat ≤ 0xff800000) :
    as_if_log2f_cr x = 0x7fc00000#32 := by
  have m := mag_eq x
  have c1 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c2 : BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have c3 : (x &&& 0x80000000#32 != 0) = true := by
    rw [bne_iff_ne]
    intro z
    have s := sign_eq x
    rw [z] at s
    have : (0 : W).toNat = 0 := rfl
    omega
  unfold as_if_log2f_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t]

end AsIf.Log2
