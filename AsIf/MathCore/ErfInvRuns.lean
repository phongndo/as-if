import AsIf.MathCore.ErfInvFast
import AsIf.MathCore.LogfMain

/-! The code of the inverse error functions for the kernel. -/

namespace AsIf.ErfInv
open MathCore EFT EFT.Lane Grid Alg Packed Mills
open Sincos (splitOf)
open Sweep (forceNat forceNat_eq)
set_option exponentiation.threshold 20000

/-! ### The logarithm -/

/-- `Σ t^(2*j+1)/(2*j+1)` in units of `2^-80`, for `t` and `t^2` in the same units. -/
noncomputable def atanhSum (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, s => s
  | k+1, j, t, s => forceNat (s + t/j) fun s => forceNat (t*w/2^80) fun t => atanhSum w k (j+2) t s

/-- A word close to the logarithm of `m`, for `1 < m < 2`. Nothing has to be proved about it. -/
noncomputable def logNear (m : W) : W :=
  forceNat (m.toNat-0x3f800000) fun f => forceNat (f*2^80/(2^24+f)) fun t => forceNat (t*t/2^80) fun w =>
  forceNat (2*atanhSum w 28 1 t 0) fun v => forceNat (length v-23) fun s =>
  BitVec.ofNat 32 ((s+69)*2^23 + (v+2^(s-1))/2^s)

/-- What is known about the logarithm of the library. -/
def Logs : Prop := ∀ (x : W) (a : Nat), finite x → Lam.logOk x a = true → as_if_logf_cr x = BitVec.ofNat 32 a

/-- The two numbers that `Lam.expBelow` and `Lam.expAbove` compare, with every step evaluated once. -/
noncomputable def expSides (s v : Int) (f : Int → Int → Bool) : Bool :=
  forceInt (Exp.cellOf (2^100) 60 s) fun c => forceInt (Exp.offset (2^100) 60 s c) fun D =>
  (Exp.inCell D && decide (0 ≤ 1551 - c/32) && decide (s.natAbs ≤ 2^67)) && Arc.evalI Exp.fine D fun y =>
  forceNat (Exp2.entry (2*(c%32).toNat+1)) fun e => f ((e : Int)*y) (v*Exp.units (1551 - c/32).toNat)

theorem expSides_eq (s v : Int) (f : Int → Int → Bool) : expSides s v f =
    ((Exp.inCell (Exp.offset (2^100) 60 s (Exp.cellOf (2^100) 60 s)) && decide (0 ≤ 1551 - Exp.cellOf (2^100) 60 s/32) && decide (s.natAbs ≤ 2^67)) &&
      f (Exp.precise (2^100) 60 s (Exp.cellOf (2^100) 60 s)) (v*Exp.units (1551 - Exp.cellOf (2^100) 60 s/32).toNat)) := by
  simp only [expSides, forceInt_eq, forceNat_eq, Arc.evalI_eq, Exp.precise]

noncomputable def logOkF (x : W) (a : Nat) : Bool :=
  Nat.blt 0 a && Nat.blt a 0x7f800000 && forceNat (mid (a-1)) fun l => forceNat (mid a) fun h => forceInt (val x) fun v =>
  Nat.beq (l % 2^90) 0 && Nat.beq (h % 2^90) 0 && (expSides (l/2^90 : Nat) v fun P Q => decide (P + Exp.units 1615 < Q)) &&
    expSides (h/2^90 : Nat) v fun P Q => decide (Q + Exp.units 1615 < P)

theorem logOkF_eq (x : W) (a : Nat) : logOkF x a = Lam.logOk x a := by
  simp only [logOkF, forceNat_eq, forceInt_eq, expSides_eq, Lam.logOk, Lam.expBelow, Lam.expAbove, Bool.and_assoc]

noncomputable def logF (m : W) (k : W → Bool) : Bool :=
  cond (m == 0x3f800000#32) (k 0#32) (Nat.blt m.toNat 0x7f800000 && forceWord (logNear m) fun a => logOkF m a.toNat && k a)

theorem logF_sound (lib : Logs) {m : W} {k : W → Bool} (h : logF m k = true) : k (as_if_logf_cr m) = true := by
  unfold logF at h
  cases c : m == 0x3f800000#32 with
  | true =>
    rw [c, Bool.cond_true] at h
    rw [eq_of_beq c, Logf.of_one]; exact h
  | false =>
    rw [c, Bool.cond_false, forceWord_eq, logOkF_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h
    rw [lib m _ (by unfold finite; rw [F_sign, F_inf]; omega) h.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h.2.2

/-! ### The first value -/

noncomputable def foldF (u : W) : List W → W → (W → Bool) → Bool
  | [], p, k => k p
  | c::l, p, k => fmaF p u c fun p => foldF u l p k

theorem foldF_eq (u : W) (l : List W) (p : W) (k : W → Bool) : foldF u l p k = k (fold u l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons c l ih => simp only [foldF, fmaF_eq, ih, fold]

noncomputable def rootF (l e : W) (k : W → Bool) : Bool :=
  forceWord (Exp.storeFast (e.toInt*2^149) false) fun n => mulF n 0x3f317218#32 fun p => negF l fun a => subF a p fun w => sqrtF w k

theorem rootF_eq (l e : W) (k : W → Bool) : rootF l e k = k (rootOf l e) := by
  simp only [rootF, forceWord_eq, Exp.storeFast_eq, mulF_eq, negF_eq, subF_eq, sqrtF_eq]; rfl

/-- The constants, evaluated once. -/
noncomputable def forceWords : List W → (List W → Bool) → Bool
  | [], f => f []
  | a::l, f => forceWord a fun a => forceWords l fun l => f (a::l)

theorem forceWords_eq (l : List W) (f : List W → Bool) : forceWords l f = f l := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => simp only [forceWords, forceWord_eq, ih]

noncomputable def startF (s : W) (k : W → Bool) : Bool :=
  cond (fle s 0x40400000#32) (subF s 0x400570a4#32 fun u => forceWords nearT fun l => negF 0x3862fe33#32 fun p => foldF u l p k)
    (divF 0x3f800000#32 s fun i => subF i 0x3e5eb852#32 fun u => forceWords farT fun l => foldF u l 0x43084d13#32 fun p => mulF p s k)

theorem startF_eq (s : W) (k : W → Bool) : startF s k = k (startOf s) := by
  unfold startF startOf
  simp only [subF_eq, forceWords_eq, negF_eq, foldF_eq, divF_eq, mulF_eq]
  cases fle s 0x40400000#32 <;> rfl

noncomputable def midStartF (a : W) (k : W → Bool) : Bool :=
  mulF a a fun s => subF s 0x3e900000#32 fun u => foldF u midT 0x3f3e1c68#32 fun p => mulF a p k

theorem midStartF_eq (a : W) (k : W → Bool) : midStartF a k = k (midStart a) := by
  simp only [midStartF, mulF_eq, subF_eq, foldF_eq, midStart]

/-! ### The branches -/

/-- The tail at the input `q`. -/
def tailAt (q : W) : DF := tail (splitOf q).1 (splitOf q).2

/-- The tail for the input `m*2^e`. The result is passed in numbers. -/
noncomputable def tailF (m e : W) (k : Nat → Nat → Bool) : Bool :=
  logF m fun l => rootF l e fun s => startF s fun y => tailK y m e k

theorem tailF_sound (lib : Logs) {m e : W} {k : Nat → Nat → Bool} (h : tailF m e k = true) :
    ∃ a b, Lam.Two a b (tail m e) ∧ k a b = true := by
  have h := logF_sound lib h
  rw [rootF_eq, startF_eq] at h
  exact tailK_sound h

noncomputable def centerF (X : DF) (k : Nat → Nat → Bool) : Bool := midStartF X.hi fun y => centerK X y k

theorem centerF_sound {X : DF} {k : Nat → Nat → Bool} (h : centerF X k = true) : ∃ a b, Lam.Two a b (center X) ∧ k a b = true := by
  unfold centerF at h
  rw [midStartF_eq] at h
  exact centerK_sound h

noncomputable def cubicF (v : DF) (a : W) (k : DF → Bool) : Bool :=
  cond (BitVec.ule 0x33000000#32 a) (mulF a a fun s => mulF s 0x3e860a92#32 fun t => dfMulWordF v t fun t => dfAddF v t k) (k v)

theorem cubicF_eq (v : DF) (a : W) (k : DF → Bool) : cubicF v a k = k (cubic v a) := by
  unfold cubicF cubic
  simp only [mulF_eq, dfMulWordF_eq, dfAddF_eq]
  cases BitVec.ule 0x33000000#32 a <;> rfl

noncomputable def centerAnyF (X : DF) (k : Nat → Nat → Bool) : Bool :=
  cond (BitVec.ult X.hi 0x39800000#32) (dfMulF halfSpi X fun v => cubicF v X.hi fun r => pairK r k) (centerF X k)

theorem centerAnyF_sound {X : DF} {k : Nat → Nat → Bool} (h : centerAnyF X k = true) :
    ∃ a b, Lam.Two a b (centerAny X) ∧ k a b = true := by
  unfold centerAnyF at h
  unfold centerAny
  revert h
  cases BitVec.ult X.hi 0x39800000#32 with
  | true => intro h; rw [Bool.cond_true] at h ⊢; rw [dfMulF_eq, cubicF_eq] at h; exact pairK_sound h
  | false => intro h; rw [Bool.cond_false] at h ⊢; exact centerF_sound h

/-! ### The inputs of a strip -/

/-- Pass the word `z/2^H` to `f`, if there is one. -/
noncomputable def onWord (H z : Nat) (f : W → Bool) : Bool :=
  forceInt ((z*2^(149-H) : Nat) : Int) fun v => forceWord (Exp.storeFast v false) fun q => !decide (val q = v) || f q

theorem onWord_sound {H z : Nat} {f : W → Bool} (h : onWord H z f = true) {q : W} (hq : q.toNat < 0x7f800000)
    (e : val q = ((z*2^(149-H) : Nat) : Int)) : f q = true := by
  simp only [onWord, forceInt_eq, forceWord_eq, Exp.storeFast_eq, ← e] at h
  have w : store (val q) false = q :=
    word_of_store (by unfold finite; rw [F_sign, F_inf]; omega) fun _ => by rw [Eq.comm, decide_eq_false_iff_not]; omega
  rw [w] at h
  simpa using h

/-- The result for the input `z/2^H` of the tail, if it is not in the table. -/
noncomputable def tailCode (hard : List W) (H z : Nat) (k : W → Bool) : Bool :=
  onWord H z fun q => hard.any (· == q) || forceWord (splitOf q).1 fun m => forceWord (splitOf q).2 fun e => tailF m e fun h l => outK h l k

theorem tailCode_sound (lib : Logs) {hard : List W} {H z : Nat} {k : W → Bool} (h : tailCode hard H z k = true) {q : W}
    (hq : q.toNat < 0x7f800000) (e : val q = ((z*2^(149-H) : Nat) : Int)) (tab : ∀ w ∈ hard, w ≠ q) :
    k (fadd (tailAt q).hi (tailAt q).lo) = true := by
  have h := onWord_sound h hq e
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨w, hw, e⟩ := List.any_eq_true.mp h
    exact absurd (eq_of_beq e) (tab w hw)
  · rw [forceWord_eq, forceWord_eq] at h
    obtain ⟨_, _, t, h⟩ := tailF_sound lib h
    exact outK_sound t h

/-- The result for the inputs `z/2^H` and `2 - z/2^H` near 1. -/
noncomputable def midCode (H z : Nat) (k : W → Bool) : Bool :=
  onWord H z (fun x => negF x fun n => twoSumF 0x3f800000#32 n fun X => centerAnyF X fun h l => outK h l k) &&
  onWord H (2^(H+1)-z) (fun x => negF 0x3f800000#32 fun n => twoSumF x n fun X => centerAnyF X fun h l => outK h l k)

theorem midCode_low {H z : Nat} {k : W → Bool} (h : midCode H z k = true) {x : W} (hx : x.toNat < 0x7f800000)
    (e : val x = ((z*2^(149-H) : Nat) : Int)) :
    k (fadd (centerAny (asif_df_2sum 0x3f800000#32 (fneg x))).hi (centerAny (asif_df_2sum 0x3f800000#32 (fneg x))).lo) = true := by
  have h := onWord_sound (Bool.and_eq_true _ _ ▸ h).1 hx e
  rw [negF_eq, twoSumF_eq] at h
  obtain ⟨_, _, t, h⟩ := centerAnyF_sound h
  exact outK_sound t h

theorem midCode_high {H z : Nat} {k : W → Bool} (h : midCode H z k = true) {x : W} (hx : x.toNat < 0x7f800000)
    (e : val x = (((2^(H+1)-z)*2^(149-H) : Nat) : Int)) :
    k (fadd (centerAny (asif_df_2sum x (fneg 0x3f800000#32))).hi (centerAny (asif_df_2sum x (fneg 0x3f800000#32))).lo) = true := by
  have h := onWord_sound (Bool.and_eq_true _ _ ▸ h).2 hx e
  rw [negF_eq, twoSumF_eq] at h
  obtain ⟨_, _, t, h⟩ := centerAnyF_sound h
  exact outK_sound t h

end AsIf.ErfInv
