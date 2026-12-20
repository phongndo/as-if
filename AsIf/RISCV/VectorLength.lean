import AsIf.RISCV.HypotBlock
import AsIf.RISCV.EFTDot2RVV
import AsIf.RISCV.RMSNormRVV

/-!
RVV 1.0 §30.1.6.3, e32,m1 and rs1 ≠ x0. A block with just one
configuration instruction may run with *any* architecturally allowed vl.
The original ISA evaluator implements the largest legal choice. Relate
the two without making a maximal-choice assumption about hardware.
The statements are about the existing abstract register and memory model.
-/

namespace AsIf.RISCV.VectorLength

open AsIf.RISCV.ISA

/-- Per-call constraints. Allowing every choice also covers deterministic
implementations. The maximum here counts binary32 lanes, not bytes. -/
def Allowed (n m k : Nat) : Prop :=
  0 < m ∧ k ≤ m ∧ k ≤ n ∧
  (n ≤ m → k = n) ∧ (m < n → n < 2*m → n ≤ 2*k) ∧ (2*m ≤ n → k = m)

theorem max_allowed {m : Nat} (n : Nat) (hm : 0 < m) :
    Allowed n m (min n m) := by
  unfold Allowed
  omega

theorem exact_on_fit {n m k : Nat} (h : Allowed n m k) (hn : n ≤ m) : k = n :=
  h.2.2.2.1 hn

theorem progress {n m k : Nat} (h : Allowed n m k) (hn : 0 < n) :
    n - k < n ∧ k ≤ n := by
  unfold Allowed at h
  omega

/-- If a block returns no length, a caller cannot in general advance by
`min n m` unless it has restricted n. -/
theorem nonunique : Allowed 5 4 3 ∧ Allowed 5 4 4 := by
  unfold Allowed
  omega

/-- Only the leading vsetvli consumes an implementation choice. -/
def run (s : State) (k : Nat) : List Instr → State
  | .vsetvliE32M1 rd _ :: tail =>
    eval (({ s with vl := k }).setX rd (BitVec.ofNat 64 k)) tail
  | ops => eval s ops

def fixed : Instr → Bool
  | .vsetvliE32M1 .. | .vsetvliE16M4 .. | .vsetvliE8M2 .. | .vsetivliE32M1 .. => false
  | _ => true

private def cap (s : State) (m : Nat) : State := { s with vlmax := m }

private theorem cap_setX (s : State) (m : Nat) (r : Reg) (x : QWord) :
    cap (s.setX r x) m = (cap s m).setX r x := by
  unfold State.setX
  split <;> rfl

private theorem cap_step (s : State) (m : Nat) (i : Instr) (hi : fixed i) :
    cap (step s i) m = step (cap s m) i := by
  cases i <;> first | rfl | exact cap_setX _ _ _ _ | contradiction

private theorem cap_eval (s : State) (m : Nat) (ops : List Instr) (h : ops.all fixed) :
    cap (eval s ops) m = eval (cap s m) ops := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    change cap (eval (step s i) tail) m = eval (step (cap s m) i) tail
    rw [ih _ h.2, cap_step _ _ _ h.1]

/-- Capacity substitution. A single-vsetvli block's state for a legal
choice k equals its old semantics with capacity k, restoring the real
capacity afterwards. This applies even to the empty request. -/
theorem capacity (s : State) (rd rs : Reg) (tail : List Instr) {k : Nat}
    (_hrs : rs.val ≠ 0) (hk : Allowed (s.readX rs).toNat s.vlmax k) (hf : tail.all fixed) :
    run s k (.vsetvliE32M1 rd rs :: tail) =
      { eval { s with vlmax := k } (.vsetvliE32M1 rd rs :: tail) with vlmax := s.vlmax } := by
  have hmin : min ((cap s k).readX rs).toNat (cap s k).vlmax = k :=
    Nat.min_eq_right hk.2.2.1
  change _ = cap (eval (step (cap s k) (.vsetvliE32M1 rd rs)) tail) s.vlmax
  rw [cap_eval _ _ _ hf]
  simp only [run, step, hmin, cap_setX]
  rfl

/-- A caller that limits the request can directly reuse the original
model at its actual capacity, without any hypothesis on the suffix. -/
theorem fitted (s : State) (rd rs : Reg) (tail : List Instr) {k : Nat}
    (_hrs : rs.val ≠ 0) (hk : Allowed (s.readX rs).toNat s.vlmax k)
    (hn : (s.readX rs).toNat ≤ s.vlmax) :
    run s k (.vsetvliE32M1 rd rs :: tail) = eval s (.vsetvliE32M1 rd rs :: tail) := by
  change _ = eval (step s (.vsetvliE32M1 rd rs)) tail
  simp only [run, step, Nat.min_eq_left hn, exact_on_fit hk hn]

private abbrev a0 : Reg := 10
private abbrev a1 : Reg := 11
private abbrev a2 : Reg := 12
private abbrev a3 : Reg := 13
private abbrev a4 : Reg := 14
private abbrev t0 : Reg := 5

open RMSNormRVV in
/-- Decoded RMSNorm sum-of-squares, including the exact write footprint. -/
theorem squares (s : State) {k : Nat} (hk : Allowed (s.readX a2).toNat s.vlmax k) :
    decodeBytes bytesSq = some opsSq ∧
    let e := run s k opsSq
    let p := (s.readX a0).toNat
    e.vl = k ∧
    (∀ i < k, readD e.mem (p + 4*i) =
      sqLaneRvv (readD s.mem (p + 4*i)) (readD s.mem ((s.readX a1).toNat + 4*i))) ∧
    (∀ j, (j < p ∨ p + 4*k ≤ j) → e.mem j = s.mem j) := by
  have same : run s k opsSq = { eval { s with vlmax := k } opsSq with vlmax := s.vlmax } :=
    capacity s t0 a2 opsSq.tail (by decide) hk (by decide)
  have hmin : min (s.readX a2).toNat k = k := Nat.min_eq_right hk.2.2.1
  have h := (rvv_rmsnorm_sq_correct { s with vlmax := k }).2
  dsimp only [State.readX] at h hmin
  erw [hmin] at h
  refine ⟨decode_sq_ok, rfl, ?_⟩
  rw [same]
  exact h

open RMSNormRVV in
/-- With capacity four and request five, the fourth lane of the test
in tests/cross/vl.c can actually differ in memory. -/
theorem squares_difference (s : State)
    (hn : (s.readX a2).toNat = 5) (hm : s.vlmax = 4)
    (hz : readD s.mem ((s.readX a0).toNat + 12) = 0)
    (hx : readD s.mem ((s.readX a1).toNat + 12) = 0x3f800000) :
    let p := (s.readX a0).toNat + 12
    readD (run s 3 opsSq).mem p = 0 ∧ readD (run s 4 opsSq).mem p = 0x3f800000 := by
  have hs := (squares s (k := 3) (by rw [hn, hm]; exact nonunique.1)).2.2.2
  have hl := (squares s (k := 4) (by rw [hn, hm]; exact nonunique.2)).2.2.1 3 (by decide)
  constructor
  · rw [← hz]
    dsimp only [readD]
    simp only [hs _ (Or.inr (Nat.le_refl _)), hs _ (Or.inr (Nat.le_add_right _ 1)),
      hs _ (Or.inr (Nat.le_add_right _ 2)), hs _ (Or.inr (Nat.le_add_right _ 3))]
  · rw [hl, hz, hx]
    decide +kernel

open EFTDot2RVV in
/-- Decoded Dot2 for any legal per-call choice. The addresses and the
frame refer to the actual k rather than the maximal length. -/
theorem dot2 (s : State) {k : Nat}
    (hk : Allowed (s.readX a4).toNat s.vlmax k)
    (hd : (s.readX a2).toNat + 4*k ≤ (s.readX a3).toNat ∨
          (s.readX a3).toNat + 4*k ≤ (s.readX a2).toNat) :
    decodeBytes bytes = some ops ∧
    let e := run s k ops
    let pS := (s.readX a2).toNat
    let pC := (s.readX a3).toNat
    e.vl = k ∧ (∀ r, r ≠ t0 → e.readX r = s.readX r) ∧
    (∀ i < k, (readD e.mem (pS + 4*i), readD e.mem (pC + 4*i)) =
      dot2RvvStepLane (readD s.mem (pS + 4*i)) (readD s.mem (pC + 4*i))
        (readD s.mem ((s.readX a0).toNat + 4*i)) (readD s.mem ((s.readX a1).toNat + 4*i))) ∧
    (∀ p, (p < pS ∨ pS + 4*k ≤ p) → (p < pC ∨ pC + 4*k ≤ p) → e.mem p = s.mem p) := by
  have same : run s k ops = { eval { s with vlmax := k } ops with vlmax := s.vlmax } :=
    capacity s t0 a4 ops.tail (by decide) hk (by decide)
  have hmin : min (s.readX a4).toNat k = k := Nat.min_eq_right hk.2.2.1
  have h := rvv_dot2_step_correct { s with vlmax := k }
  change ((s.readX a2).toNat + 4 * min (s.readX a4).toNat k ≤ (s.readX a3).toNat ∨
    (s.readX a3).toNat + 4 * min (s.readX a4).toNat k ≤ (s.readX a2).toNat) → _ at h
  refine ⟨decode_ok, rfl, ?_⟩
  rw [same]
  have hw := h (by rw [hmin]; exact hd)
  dsimp only [State.readX] at hw hmin
  erw [hmin] at hw
  exact ⟨hw.1, fun i hi => Prod.ext (hw.2.1 i hi) (hw.2.2.1 i hi), hw.2.2.2⟩

private abbrev fa0 : FReg := 10
private abbrev fa1 : FReg := 11
private abbrev fa2 : FReg := 12

open AsIf AsIf.Grid AsIf.Format AsIf.Fused AsIf.Ordered AsIf.Hypot AsIf.HypotCompare
open HypotBlock in
/-- The norm block returns its actual length in a0. Only the first k
bits are specified. If a guard reports ambiguity the caller must fall back. -/
theorem hypot (s : State) {k : Nat}
    (hk : Allowed (s.x a0).toNat s.vlmax k)
    {r cut cap dcap eps : Nat}
    (hr0 : 0 < r) (hr : r < Format.binary32.inf)
    (heps0 : 0 < eps) (heps_inf : eps < Format.binary32.inf)
    (hcut_err : Int.natAbs (↑(4 * 2 ^ Format.binary32.q * value Format.binary32.n cut) -
        ↑(midpoint4 Format.binary32.n (r - 1))) ≤ 2 * 2 ^ Format.binary32.q * spacing Format.binary32.n cut)
    (hcut_le : cut ≤ cap) (hcap : cap < Format.binary32.inf) (hdcap : dcap < Format.binary32.inf)
    (hx_bound : value Format.binary32.n (r - 1) ^ 2 ≤ 2 ^ Format.binary32.q * value Format.binary32.n cap)
    (hd_bound : value Format.binary32.n (r - 1) ^ 2 + 2 ^ Format.binary32.q * value Format.binary32.n cap ≤
        2 ^ Format.binary32.q * value Format.binary32.n dcap)
    (heps_bound : 2 * spacing Format.binary32.n cap + spacing Format.binary32.n dcap ≤
        2 * value Format.binary32.n eps)
    (hr_reg : s.f fa0 = BitVec.ofNat 32 r)
    (hcut_reg : s.f fa1 = BitVec.ofNat 32 (Format.binary32.pack true cut))
    (heps_reg : s.f fa2 = BitVec.ofNat 32 eps)
    (hdisj : (s.x a3).toNat + maskBytes k ≤ (s.x a4).toNat ∨
             (s.x a4).toNat + maskBytes k ≤ (s.x a3).toNat) :
    decodeBytes bytes = some ops ∧
    let e := run s k ops
    e.vl = k ∧ (e.x a0).toNat = k ∧
    ∀ i, i < k →
        let xi := readD s.mem ((s.x a1).toNat + 4 * i)
        let yi := readD s.mem ((s.x a2).toNat + 4 * i)
        let ltBit := readMaskBit e.mem (s.x a3).toNat i
        let ambBit := readMaskBit e.mem (s.x a4).toNat i
        (ambBit = false →
          ltBit = Ordered.ordLt .binary32 (Hypot.hypot .binary32 qnan32 xi.toNat yi.toNat) r) := by
  have same : run s k ops = { eval { s with vlmax := k } ops with vlmax := s.vlmax } :=
    capacity s a0 a0 ops.tail (by decide) hk (by decide)
  have hmin : min (s.x a0).toNat k = k := Nat.min_eq_right hk.2.2.1
  have hret : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt hk.2.2.1 (s.x a0).isLt
  obtain ⟨p, hp, _, ok⟩ := block_rvv_correct { s with vlmax := k }
    hr0 hr heps0 heps_inf hcut_err hcut_le hcap hdcap hx_bound hd_bound heps_bound
    hr_reg hcut_reg heps_reg (by dsimp only; erw [hmin]; exact hdisj)
  rw [decoded] at hp
  cases hp
  dsimp only at ok
  erw [hmin] at ok
  refine ⟨decoded, rfl, hret, ?_⟩
  rw [same]
  exact ok

end AsIf.RISCV.VectorLength
