import AsIfReal.ProbeTransfer
import AsIfReal.WindowLoad
import AsIfReal.TrigProbes

/-!
# Exact verification budgets for the two word programs

Here a hidden input is the entire 320-bit table. Each question supplies
an ordinary binary32 magnitude to one of the two loop bodies. The answer
is the packed quadrant and fraction before sign handling.
-/

namespace AsIfReal.ReductionProbes

open AsIf AsIf.MathCore
open AsIf.BesselJ.Run (TT index_word mant_word)
open AsIf.Observation.Verification (Checks path agrees)
open ReductionBounds (pieces splice product table quadrant)
open WindowProbes (Probe)

set_option exponentiation.threshold 600

def field (p : Probe) := if p.width = 160 then 254 - p.shift else 286 - p.shift
def arg (p : Probe) := BitVec.ofNat 32 ((field p - 1)*2^23 + p.m.toNat)

theorem entry (p : Probe) :
    (p.width = 160 ∧ ReductionBounds.Entry 5 (field p) ∨
     p.width = 128 ∧ ReductionBounds.Entry 4 (field p)) ∧
    (arg p).toNat / 2^23 = field p ∧
    0x41000000 ≤ (arg p).toNat ∧ (arg p).toNat < 0x7f800000 ∧
    WindowProbes.index (arg p) = ReductionBounds.index (field p) ∧
    WindowProbes.mantissa (arg p) = BitVec.ofNat 32 p.m.toNat := by
  have norm := p.normal
  have shape := p.shape
  have h : (p.width = 160 ∧ 130 ≤ field p ∧ field p ≤ 254) ∨
      (p.width = 128 ∧ 142 ≤ field p ∧ field p ≤ 254) := by
    unfold field
    split <;> omega
  have val : (arg p).toNat = (field p - 1)*2^23 + p.m.toNat := by
    rw [arg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lo : 0x41000000 ≤ (arg p).toNat := by omega
  have hi : (arg p).toNat < 0x7f800000 := by omega
  refine ⟨by unfold ReductionBounds.Entry; omega, by omega, lo, hi, ?_, ?_⟩
  · unfold WindowProbes.index ReductionBounds.index
    rw [index_word lo hi]
    congr 1
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [WindowProbes.mantissa, mant_word, BitVec.toNat_ofNat]
    omega

def pack4 (a b c : W) : BitVec 128 :=
  (BitVec.setWidth 128 (quadrant a) <<< 64) |||
    BitVec.setWidth 128 (Trig.Reduce.fraction a b c)

def pack5 (a b c d : W) : BitVec 128 :=
  (BitVec.setWidth 128 (quadrant a) <<< 126) |||
    (BitVec.setWidth 128 (a &&& 0x3fffffff#32) <<< 96) |||
    (BitVec.setWidth 128 b <<< 64) ||| (BitVec.setWidth 128 c <<< 32) ||| BitVec.setWidth 128 d

private theorem four (a b c : W) :
    (pack4 a b c).toNat = (quadrant a).toNat * 2^64 + (Trig.Reduce.fraction a b c).toNat := by
  rw [pack4, ReductionBounds.output4, ReductionBounds.quadrant_value, Trig.Reduce.fraction_spec]
  omega

private theorem five (a b c d : W) :
    (pack5 a b c d).toNat = (quadrant a).toNat * 2^126 +
      BesselJ.Run.join4 (a &&& 0x3fffffff#32) b c d := by
  have fa : (a &&& 0x3fffffff#32).toNat = a.toNat % 2^30 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 30
  rw [pack5, ReductionBounds.output5, ReductionBounds.quadrant_value, BesselJ.Run.join4, fa]
  omega

def run (t : ℕ) (p : Probe) : BitVec 128 :=
  let x := arg p
  let n := if p.width = 160 then 5 else 4
  let words := pieces splice n (WindowProbes.index x) (table t)
  let a := product n words (WindowProbes.mantissa x)
  if p.width = 160 then pack5 (at1 a 1#32) (at1 a 2#32) (at1 a 3#32) (at1 a 4#32)
  else pack4 (at1 a 1#32) (at1 a 2#32) (at1 a 3#32)

theorem run_eq (t : ℕ) (p : Probe) :
    ((run t p).toNat : ℤ) = WindowProbes.productRead t p := by
  obtain ⟨shape, _, _, _, idx, m⟩ := entry p
  have pos := p.shape
  simp only [run, idx, m, WindowProbes.productRead]
  rcases shape with ⟨w,h⟩ | ⟨w,h⟩
  · have off : 280-field p = 26+p.shift := by unfold field; rw [ite_eq_left w]; omega
    simp only [w, ite_true, ReductionBounds.bessel_load t h, off, five]
    rfl
  · have off : 312-field p = 26+p.shift := by unfold field; rw [w]; split <;> omega
    simp only [w, show ¬ (128 : ℕ) = 160 by decide, ite_false, ReductionBounds.trig_load t h, off, four]
    rfl

theorem answer (t : ℕ) (p : Probe) :
    ((run t p).toNat : ℤ) = WindowProbes.read (WindowProbes.view t) p :=
  (run_eq _ _).trans (WindowProbes.productRead_eq _ _)

private theorem agree (t : ℕ) (p : Probe) :
    run t p = run TT p ↔
      WindowProbes.read (WindowProbes.view t) p = WindowProbes.read WindowProbes.target p := by
  unfold WindowProbes.target
  rw [← answer, ← answer]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)⟩

theorem shared (t : ℕ) :
    agrees run WindowProbes.suite t TT ↔ run t = run TT := by
  constructor
  · intro ok
    have eq := WindowProbes.sufficient (v := WindowProbes.view t)
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun p h => (agree t p).mp (ok p h))
    funext p
    apply (agree t p).mpr
    rw [eq]
  · exact fun eq p _ => congrFun eq p

/-- The three tests are optimal even among deterministic adaptive tests. -/
theorem shared_minimum (d : ℕ) :
    (∃ t, Checks run (· < 2^320) run TT t ∧
      ∀ v, v < 2^320 → (path run t v).length ≤ d) ↔ 3 ≤ d := by
  refine Iff.trans (ProbeTransfer.transfer run WindowProbes.read id (· < 2^320)
    (· < 2^284) WindowProbes.view TT (by decide +kernel)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) ?_ (fun t _ => agree t) ?_ d)
    (WindowProbes.minimum d)
  · intro v small
    refine ⟨v * 2^26, by omega, ?_⟩
    rw [WindowProbes.view, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt small]
  · intro v small
    constructor
    · exact fun h => WindowProbes.sufficient small (fun p _ => congrFun h p)
    · intro h
      change v = WindowProbes.view TT at h
      rw [h]

def trig (t : ℕ) (p : TrigClass.Probe) := run t p.shared

private theorem trig_agree (t : ℕ) (p : TrigClass.Probe) :
    trig t p = trig TT p ↔
      TrigClass.read (TrigClass.view t) p = TrigClass.read TrigClass.target p := by
  unfold TrigClass.target trig
  rw [← Int.ofNat_inj, TrigClass.shared_read, TrigClass.shared_read, ← run_eq, ← run_eq]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq (Int.ofNat_inj.mp h)⟩

theorem trig_class (t : ℕ) :
    trig t = trig TT ↔
      TrigClass.first ≤ TrigClass.view t ∧ TrigClass.view t ≤ TrigClass.last := by
  rw [← TrigClass.equivalent (v := TrigClass.view t) (Nat.mod_lt _ (Nat.two_pow_pos _))]
  exact ⟨fun h => funext fun p => (trig_agree t p).mp (congrFun h p),
    fun h => funext fun p => (trig_agree t p).mpr (congrFun h p)⟩

theorem four_tests (t : ℕ) :
    agrees trig TrigClass.suite t TT ↔ trig t = trig TT := by
  constructor
  · intro ok
    apply (trig_class t).mpr
    exact TrigClass.sufficient (v := TrigClass.view t) (Nat.mod_lt _ (Nat.two_pow_pos _))
      (fun p h => (trig_agree t p).mp (ok p h))
  · exact fun eq p _ => congrFun eq p

/-- Less information per probe can make the weaker contract cost more. -/
theorem trig_minimum (d : ℕ) :
    (∃ t, Checks trig (· < 2^320) trig TT t ∧
      ∀ v, v < 2^320 → (path trig t v).length ≤ d) ↔ 4 ≤ d := by
  refine Iff.trans (ProbeTransfer.transfer trig TrigClass.read TrigClass.read (· < 2^320)
    (· < 2^240) TrigClass.view TT (by decide +kernel)
    (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) ?_ (fun t _ => trig_agree t)
    (fun _ _ => Iff.rfl) d) (TrigClass.minimum d)
  intro v small
  refine ⟨v * 2^58, by omega, ?_⟩
  rw [TrigClass.view, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt small]

end AsIfReal.ReductionProbes
