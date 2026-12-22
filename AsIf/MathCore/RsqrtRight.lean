import AsIf.MathCore.RsqrtNear
import AsIf.MathCore.RsqrtCells
import AsIf.Float.Fast32

/-! The core returns the word nearest to `1/sqrt a`, for every reduced argument. -/

namespace AsIf.Rsqrt
open Grid MathCore Real32 Model EFT EFT.Lane Program

/-- The word of `a = m*2^r/2^23`. -/
def unit (r m : Nat) : W := BitVec.ofNat 32 ((126+r)*2^23 + m)

/-- `n/2^24` is the result, and `1/sqrt a` lies strictly between the midpoints around it. -/
def Right (r m n : Nat) : Prop := core (unit r m) = root n ∧ 2^23 ≤ n ∧ n ≤ 2^24 ∧
  2^r*m*((2*n-1)*(2*n-1)) < 2^73 ∧ 2^73 < 2^r*m*((2*n+1)*(2*n+1))

/-! The skipped inputs are evaluated. -/

noncomputable def newtonFast {α : Type} (a y : W) (f : W → α) : α :=
  forceWord (mulFast 0x3f000000#32 a) fun h => forceWord (neg h) fun h =>
  forceWord (mulFast y y) fun s => forceWord (fusedFast h s 0x3fc00000#32) fun g =>
  forceWord (mulFast y g) f

noncomputable def squareFast {α : Type} (y : W) (f : W → W → α) : α :=
  forceWord (mulFast y y) fun p => forceWord (fusedFast y y (neg p)) fun e => f p e

noncomputable def polishFast {α : Type} (a y : W) (f : W → α) : α :=
  squareFast y fun p e => forceWord (mulFast a p) fun q =>
  forceWord (fusedFast a p (neg q)) fun g => forceWord (fusedFast a e g) fun l =>
  forceWord (addFast 0x3f800000#32 (neg q)) fun d => forceWord (addFast d (neg l)) fun r =>
  forceWord (mulFast 0x3f000000#32 y) fun h => forceWord (fusedFast h r y) f

noncomputable def sideFast {α : Type} (a hi lo : W) (f : W → α) : α :=
  forceWord (mulFast a hi) fun q => forceWord (fusedFast a hi (neg q)) fun e =>
  forceWord (fusedFast a lo e) fun l => forceWord (addFast q (neg 0x3f800000#32)) fun d =>
  forceWord (addFast d l) f

noncomputable def middleFast {α : Type} (a y z : W) (f : W → α) : α :=
  forceWord (addFast z (neg y)) fun d => forceWord (mulFast 0x3f000000#32 d) fun h =>
  squareFast y fun p e => forceWord (mulFast 0x40000000#32 y) fun c =>
  forceWord (mulFast c h) fun c => forceWord (addFast p c) fun t =>
  forceWord (addFast p (neg t)) fun x => forceWord (addFast x c) fun x =>
  forceWord (addFast x e) fun x => forceWord (mulFast h h) fun g =>
  forceWord (addFast x g) fun x => sideFast a t x f

noncomputable def pickFast {α : Type} (a y : W) (f : W → α) : α :=
  squareFast y fun p e => sideFast a p e fun s =>
  cond (flt 0x00000000#32 s)
    (forceWord (y - 1#32) fun z => middleFast a z y fun m =>
      cond (flt 0x00000000#32 m || (feq m 0x00000000#32 && ((y &&& 1#32) != 0))) (f z) (f y))
    (cond (flt s 0x00000000#32)
      (forceWord (y + 1#32) fun z => middleFast a y z fun m =>
        cond (flt m 0x00000000#32 || (feq m 0x00000000#32 && ((y &&& 1#32) != 0))) (f z) (f y))
      (f y))

noncomputable def coreFast {α : Type} (a : W) (f : W → α) : α :=
  forceWord (seed a) fun y => newtonFast a y fun y => newtonFast a y fun y =>
  polishFast a y fun y => pickFast a y f

variable {α : Type}

theorem newtonFast_eq (a y : W) (f : W → α) : newtonFast a y f = f (newton a y) := by
  simp only [newtonFast, forceWord_eq, mulFast_eq, fusedFast_eq]; rfl
theorem squareFast_eq (y : W) (f : W → W → α) :
    squareFast y f = f (fmul y y) (fmaf y y (fneg (fmul y y))) := by
  simp only [squareFast, forceWord_eq, mulFast_eq, fusedFast_eq]; rfl
theorem polishFast_eq (a y : W) (f : W → α) : polishFast a y f = f (polish a y) := by
  simp only [polishFast, squareFast_eq, forceWord_eq, mulFast_eq, fusedFast_eq, addFast_eq]; rfl
theorem sideFast_eq (a hi lo : W) (f : W → α) : sideFast a hi lo f = f (side a hi lo) := by
  simp only [sideFast, forceWord_eq, mulFast_eq, fusedFast_eq, addFast_eq]; rfl
theorem middleFast_eq (a y z : W) (f : W → α) : middleFast a y z f = f (middle a y z) := by
  simp only [middleFast, squareFast_eq, sideFast_eq, forceWord_eq, mulFast_eq, addFast_eq]; rfl

theorem pickFast_eq (a y : W) (f : W → α) : pickFast a y f = f (pick a y) := by
  simp only [pickFast, squareFast_eq, sideFast_eq, middleFast_eq, forceWord_eq]
  unfold pick residual
  cases flt 0x00000000#32 (side a (fmul y y) (fmaf y y (fneg (fmul y y)))) <;>
    cases flt (side a (fmul y y) (fmaf y y (fneg (fmul y y)))) 0x00000000#32 <;>
    cases (flt 0x00000000#32 (middle a (y - 1#32) y) ||
      (feq (middle a (y - 1#32) y) 0x00000000#32 && ((y &&& 1#32) != 0))) <;>
    cases (flt (middle a y (y + 1#32)) 0x00000000#32 ||
      (feq (middle a y (y + 1#32)) 0x00000000#32 && ((y &&& 1#32) != 0))) <;> rfl

theorem coreFast_eq (a : W) (f : W → α) : coreFast a f = f (core a) := by
  simp only [coreFast, forceWord_eq, newtonFast_eq, polishFast_eq, pickFast_eq, core]

noncomputable def rightAt (r m : Nat) : Bool :=
  coreFast (unit r m) fun w => forceNat (w.toNat - 125*2^23) fun n =>
  Nat.beq w.toNat (125*2^23 + n) && Nat.ble (2^23) n && Nat.ble n (2^24) &&
    Nat.blt (2^r*m*((2*n-1)*(2*n-1))) (2^73) && Nat.blt (2^73) (2^r*m*((2*n+1)*(2*n+1)))

theorem rightAt_sound {r m : Nat} (h : rightAt r m = true) : ∃ n, Right r m n := by
  simp only [rightAt, coreFast_eq, forceNat_eq, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨e, lo⟩, hi⟩, a⟩, b⟩ := h
  refine ⟨_, ?_, lo, hi, a, b⟩
  apply BitVec.eq_of_toNat_eq
  unfold root
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact e

set_option maxRecDepth 100000 in
theorem points0 : (points near0).all (rightAt 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem points1 : (points near1).all (rightAt 1) = true := by decide +kernel
/-- `a = 1`, where the residual is exactly 0. -/
theorem point_one : rightAt 0 (2^23) = true := by decide +kernel

/-! The seed. -/

theorem unit_spec {r m : Nat} (hr : r < 2) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    finite (unit r m) ∧ (unit r m).toNat = (126+r)*2^23 + m ∧
      rv (unit r m) = ((2^r*m : Nat) : Rat)/2^23 := by
  have h := rv_code (k := 126+r) lo (Nat.le_of_lt hi) (by omega)
  refine ⟨h.1, h.2.1, ?_⟩
  unfold unit
  rw [h.2.2, show m*2^(126+r) = 2^126*(2^r*m) by rw [Nat.pow_add]; ac_rfl, Rat.natCast_mul]
  generalize ((2^r*m : Nat) : Rat) = y
  rw [show ((2^126 : Nat) : Rat) = 2^126 by decide +kernel]
  grind

/-- The code of the seed falls as the code `c` of the argument rises. -/
def seedOk (i : Nat) : Bool :=
  let c := 127*2^23 + i*2^17
  let a0 := value F.n c
  let a1 := value F.n (c + 2^17)
  let y0 := value F.n (0x5f375a86 - (c + 2^17)/2)
  let y1 := value F.n (0x5f375a86 - c/2)
  Nat.ble (9*2^447) (10*(a0*y0*y0)) && Nat.ble (10*(a1*y1*y1)) (11*2^447)

theorem seeds : (List.range 128).all seedOk = true := by decide +kernel

set_option exponentiation.threshold 500 in
theorem seed_near {a : W} (lo : 127*2^23 ≤ a.toNat) (hi : a.toNat < 129*2^23) :
    finite (seed a) ∧ 0 ≤ rv (seed a) ∧ Within (rv a*rv (seed a)*rv (seed a) - 1) (1/10) := by
  have ok := List.all_eq_true.mp seeds ((a.toNat - 127*2^23)/2^17) (List.mem_range.mpr (by omega))
  simp only [seedOk, Bool.and_eq_true, Nat.ble_eq] at ok
  generalize hc : 127*2^23 + (a.toNat - 127*2^23)/2^17*2^17 = c at ok
  have e : (seed a).toNat = 0x5f375a86 - a.toNat/2 := by
    unfold seed
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have sa : a = BitVec.ofNat 32 a.toNat := by simp
  have ss : seed a = BitVec.ofNat 32 (0x5f375a86 - a.toNat/2) := by rw [← e]; simp
  have ha := of_code (c := a.toNat) (by omega)
  have hs := of_code (c := 0x5f375a86 - a.toNat/2) (by omega)
  rw [← sa] at ha
  rw [← ss] at hs
  have a0 := value_le.mpr (show c ≤ a.toNat by omega)
  have a1 := value_le.mpr (show a.toNat ≤ c + 2^17 by omega)
  have y0 := value_le.mpr (show 0x5f375a86 - (c + 2^17)/2 ≤ 0x5f375a86 - a.toNat/2 by omega)
  have y1 := value_le.mpr (show 0x5f375a86 - a.toNat/2 ≤ 0x5f375a86 - c/2 by omega)
  have low := Nat.le_trans ok.1 (Nat.mul_le_mul_left 10 (Nat.mul_le_mul (Nat.mul_le_mul a0 y0) y0))
  have high := Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.mul_le_mul (Nat.mul_le_mul a1 y1) y1)) ok.2
  have va : rv a = (value F.n a.toNat : Rat)/2^149 := by unfold rv; rw [ha.2.1]; rfl
  have vs : rv (seed a) = (value F.n (0x5f375a86 - a.toNat/2) : Rat)/2^149 := by
    unfold rv; rw [hs.2.1]; rfl
  refine ⟨hs.1, ?_, ?_⟩
  · rw [vs]
    have : (0:Rat) ≤ value F.n (0x5f375a86 - a.toNat/2) := by exact_mod_cast Nat.zero_le _
    grind
  · rw [va, vs]
    generalize value F.n a.toNat = A at *
    generalize value F.n (0x5f375a86 - a.toNat/2) = Y at *
    have low := Rat.natCast_le_natCast.mpr low
    have high := Rat.natCast_le_natCast.mpr high
    rw [Rat.natCast_mul, Rat.natCast_mul 10, Rat.natCast_mul (A*Y), Rat.natCast_mul A,
      show ((2^447 : Nat) : Rat) = 2^447 by decide +kernel] at low
    rw [Rat.natCast_mul 11, Rat.natCast_mul 10, Rat.natCast_mul (A*Y), Rat.natCast_mul A,
      show ((2^447 : Nat) : Rat) = 2^447 by decide +kernel] at high
    generalize (A:Rat) = A at *
    generalize (Y:Rat) = Y at *
    constructor <;> grind

end AsIf.Rsqrt
