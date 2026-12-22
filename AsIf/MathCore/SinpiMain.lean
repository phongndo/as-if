import AsIf.MathCore.SinpiReduce
import AsIf.MathCore.SinpiTiny

/-! `as_if_sinpif_cr` from `2^-25` to `2^23`, and its branches for large, zero and special
inputs. -/

namespace AsIf.Sincos
open MathCore Stage Program EFT EFT.Lane Real32 Model Poly Grid Fused

/-! ### Words with a sign -/

def signWord (b : Bool) : W := cond b 0x80000000#32 0#32

theorem flip_toNat (w : W) (b : Bool) : (w ^^^ signWord b).toNat =
    w.toNat % 2^31 + if xor (decide (2^31 ≤ w.toNat)) b then 2^31 else 0 := by
  have hw := w.isLt
  cases b with
  | false =>
    rw [show signWord false = 0#32 from rfl, BitVec.xor_zero, Bool.xor_false]
    by_cases h : 2^31 ≤ w.toNat <;> simp [h] <;> omega
  | true =>
    have hr := (w ^^^ signWord true).isLt
    have e : (w ^^^ signWord true).toNat = w.toNat ^^^ 2^31 := by rw [BitVec.toNat_xor]; rfl
    have low : (w ^^^ signWord true).toNat % 2^31 = w.toNat % 2^31 := by
      rw [e]
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : i < 31
      · simp [hi, show 31 ≠ i by omega]
      · simp [hi]
    have top : (w ^^^ signWord true).toNat.testBit 31 = !(w.toNat.testBit 31) := by
      rw [e, Nat.testBit_xor, Nat.testBit_two_pow]; simp
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at top
    generalize (w ^^^ signWord true).toNat = r at *
    rw [Bool.xor_true]
    by_cases h : 2^31 ≤ w.toNat
    · have : w.toNat/2^31 % 2 = 1 := by omega
      simp only [this, decide_true, Bool.not_true, decide_eq_false_iff_not] at top
      simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega
    · have : w.toNat/2^31 % 2 ≠ 1 := by omega
      simp only [this, decide_false, Bool.not_false, decide_eq_true_eq] at top
      simp only [h, decide_false, Bool.not_false, ↓reduceIte]
      omega

theorem flip_flip (w : W) (a b : Bool) :
    (w ^^^ signWord a) ^^^ signWord b = w ^^^ signWord (xor a b) := by
  rw [BitVec.xor_assoc]
  congr 1
  cases a <;> cases b <;> decide

/-- The sign bit. -/
def neg? (x : W) : Bool := decide (2^31 ≤ x.toNat)

theorem sign_word (x : W) : x &&& 0x80000000#32 = signWord (neg? x) := by
  apply BitVec.eq_of_toNat_eq
  rw [sign_eq]
  have := x.isLt
  unfold signWord neg?
  by_cases h : 2^31 ≤ x.toNat
  · rw [decide_eq_true h, cond_t, show x.toNat/2^31 = 1 by omega]; rfl
  · rw [decide_eq_false h, cond_f, show x.toNat/2^31 = 0 by omega]; rfl

/-- `|x|`. -/
def mag (x : W) : W := x &&& 0x7fffffff#32

theorem mag_toNat (x : W) : (mag x).toNat = x.toNat % 2^31 := mag_eq x

theorem mag_fin {x : W} (fx : finite x) : finite (mag x) := by
  unfold finite at *
  rw [F_sign, F_inf] at *
  rw [mag_toNat, Nat.mod_mod]; exact fx

theorem mag_val (x : W) : val (mag x) = (val x).natAbs := by
  rw [val_signed, mag_toNat, Nat.mod_mod, ite_eq_right (by omega), (val_code x).1]

/-! ### The main branch -/

/-- The low two bits of the quadrant. -/
theorem quadrant (n : Nat) : BitVec.ofInt 32 (n : Int) &&& 3#32 = BitVec.ofNat 32 (n%4) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_low _ (k := 2) rfl, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The body of the C function for `2^-25 ≤ |x| < 2^23` without the table. -/
def sinpiBody (x : W) : W :=
  let q := toInt (halves (mag x)) &&& 3#32
  let t := restOf (mag x)
  let sign := x &&& 0x80000000#32
  cond (feq t 0#32) (cond ((q &&& 1#32) == 0#32) sign
      ((sign ^^^ (cond ((q &&& 2#32) != 0) 0x80000000#32 0#32)) ^^^ 0x3f800000#32)) <|
    let p := asif_mc_sincos_reduced (argOf true t)
    let res : DF := cond ((q &&& 1#32) != 0) p.2 p.1
    let v := fadd res.hi res.lo
    cond ((q &&& 2#32) != 0) (fneg v) v ^^^ sign

def tableOf (l : List (List W)) : List Nat := l.map fun e => (at1 e 0#32).toNat

theorem fields {x : W} (fx : finite x) : x.toNat % 2^31 < 0x7f800000 := by
  have := fx; unfold finite at this; rwa [F_sign, F_inf] at this

/-- Bounds of the value as bounds of the code. -/
theorem code_ge {x : W} {c : Nat} (h : value F.n c ≤ (val x).natAbs) : c ≤ x.toNat % 2^31 :=
  value_le.mp (by rw [← (val_code x).1]; exact h)

theorem code_lt {x : W} {c : Nat} (h : (val x).natAbs < value F.n c) : x.toNat % 2^31 < c := by
  apply Nat.lt_of_not_le
  intro le
  have := value_le.mpr le
  rw [← (val_code x).1] at this
  omega

theorem sinpi_ordinary {x : W} (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) (soft : (hardOf false).contains (x.toNat % 2^31) = false) :
    as_if_sinpif_cr x = sinpiBody x := by
  have m := mag_eq x
  have a := code_ge (x := x) (c := 0x33000000)
    (by rw [show value F.n 0x33000000 = 2^124 by decide +kernel]; exact lo)
  have b := code_lt (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact hi)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, m]; simp; omega
  have none : search (fun k => cond (x &&& 0x7fffffff#32 == at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 k)) 0#32)
      (some (x &&& 0x80000000#32 ||| at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 k)) 1#32)) none) 6 = none := by
    apply search_none
    intro i hi
    have ne : x &&& 0x7fffffff#32 ≠ at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      have all : ((List.range 6).all fun i =>
          (hardOf false).contains (at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 i)) 0#32).toNat) = true := by
        decide +kernel
      have := List.all_eq_true.mp all i (List.mem_range.mpr hi)
      rw [← h, m, soft] at this
      exact absurd this (by decide)
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  unfold as_if_sinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_f, none]
  exact Bool.cond_self _ (sinpiBody x)

/-- The sign of `sin (π*(n/2+t))`, where `|t| ≤ 1/4`. -/
def quadrantSign (n : Nat) (t : W) : Bool :=
  xor (decide (2 ≤ n%4)) (decide (n%2 = 0) && decide (val t < 0))

/-- What the C function returns for `|x| = n/2 + t`: the rounded sine or cosine of `π*|t|`. -/
def Quarter (x t : W) (cos sgn : Bool) (r : W) : Prop :=
  ∃ g m y, Rounded cos t y g m ∧ y.toNat < 2^31 ∧ r = y ^^^ signWord (xor (neg? x) sgn)

/-- `==` on finite words compares their values. -/
theorem feq_iff {a b : W} (ha : finite a) (hb : finite b) : feq a b = true ↔ val a = val b := by
  have la := a.isLt
  have lb := b.isLt
  have fa := fields ha
  have fb := fields hb
  have wa := Ordered.word_of_nonnan F (d := a.toNat) (by rw [F_sign]; omega)
    (by rw [F_sign, F_inf]; omega)
  have wb := Ordered.word_of_nonnan F (d := b.toNat) (by rw [F_sign]; omega)
    (by rw [F_sign, F_inf]; omega)
  unfold feq Ordered.ordEq
  rw [decide_eq_true_eq, wa, wb, val_signed, val_signed]
  unfold Ordered.signed Ordered.zero
  rw [F_sign, F_inf]
  generalize a.toNat % 2^31 = m at *
  generalize b.toNat % 2^31 = n at *
  have mn := value_le (i := m) (j := n)
  have nm := value_le (i := n) (j := m)
  have m0 := value_le (i := m) (j := 0)
  have n0 := value_le (i := n) (j := 0)
  rw [show value F.n 0 = 0 by decide +kernel] at m0 n0
  by_cases ga : 2^31 ≤ a.toNat <;> by_cases gb : 2^31 ≤ b.toNat <;>
    simp only [ga, gb, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> omega

theorem bit0 (n : Nat) : (BitVec.ofNat 32 (n%4) &&& 1#32 != 0) = decide (n%2 = 1) := by
  have h : n%4 < 4 := Nat.mod_lt _ (by decide)
  rw [show n%2 = n%4%2 by omega]
  generalize n%4 = k at *
  match k, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

theorem bit1 (n : Nat) : (BitVec.ofNat 32 (n%4) &&& 2#32 != 0) = decide (2 ≤ n%4) := by
  have h : n%4 < 4 := Nat.mod_lt _ (by decide)
  generalize n%4 = k at *
  match k, h with
  | 0, _ | 1, _ | 2, _ | 3, _ => decide

/-- The hard inputs, their results, and the same numbers as `m/2^g`. -/
def hardSine : List (Nat × Nat × Nat × Nat) := [
  (0x364d79e0, 0x3721616b, 42, 13466080), (0x375d7857, 0x382df133, 40, 14514263),
  (0x386acaf6, 0x393867e5, 38, 15387382), (0x3cc90961, 0x3d9dbcc9, 29, 13175137),
  (0x3d273e15, 0x3e02fdf7, 28, 10960405), (0x3d80c8a4, 0x3e48fad5, 27, 8439972)]

def hardOk (cos : Bool) (f : W → W) (e : Nat × Nat × Nat × Nat) : Bool :=
  let (w, r, g, m) := e
  let P := eval (line cos g) (m:Nat)
  Nat.beq (value F.n w) (m*2^(149-g)) && Nat.ble (4*m) (2^g) && Nat.ble g 48 &&
  Nat.blt 0 r && Nat.ble r 0x7f800000 && Nat.blt w 0x7f800000 &&
  decide (((mid (r-1)*2^(0+50+8*(3*g)) : Nat) : Int) + ((2^(120+8*(3*g)+0) : Nat) : Int) <
    P*((2^0 : Nat) : Int)) &&
  decide (P*((2^0 : Nat) : Int) + ((2^(120+8*(3*g)+0) : Nat) : Int) <
    ((mid r*2^(0+50+8*(3*g)) : Nat) : Int)) &&
  f (BitVec.ofNat 32 w) == BitVec.ofNat 32 r

theorem hard_sine : hardSine.all (hardOk false as_if_sinpif_cr) = true := by decide +kernel

theorem hard_negative : (hardSine.all fun e => as_if_sinpif_cr (BitVec.ofNat 32 (e.1+2^31)) ==
    BitVec.ofNat 32 (e.2.1+2^31)) = true := by decide +kernel

theorem hard_rounded {cos : Bool} {f : W → W} {e : Nat × Nat × Nat × Nat} (h : hardOk cos f e = true)
    {t : W} (ht : t.toNat % 2^31 = e.1) : Rounded cos t (BitVec.ofNat 32 e.2.1) e.2.2.1 e.2.2.2 ∧
      e.2.1 ≤ 0x7f800000 ∧ f (BitVec.ofNat 32 e.1) = BitVec.ofNat 32 e.2.1 := by
  obtain ⟨w, r, g, m⟩ := e
  unfold hardOk at h
  dsimp only at h ht ⊢
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨v, q⟩, g48⟩, pos⟩, top⟩, -⟩, low⟩, high⟩, call⟩ := h
  have r' : (BitVec.ofNat 32 r).toNat = r := toNat_small (by omega)
  exact ⟨⟨g48, q, by rw [(val_code t).1, ht, v], right_of_check (by omega) (by omega)
    (by rw [r']; exact low) (by rw [r']; exact high)⟩, top, call⟩

theorem soft_cosine : ((hardOf true).all fun w => Nat.blt 0 (value F.n w % 2^124)) = true := by
  decide +kernel
theorem soft_sine : ((hardOf false).all fun w => Nat.blt 0 (value F.n w % 2^125)) = true := by
  decide +kernel

theorem soft_of_grid {cos : Bool} {k : Nat} {t : W}
    (all : ((hardOf cos).all fun w => Nat.blt 0 (value F.n w % 2^k)) = true)
    (d : 2^k ∣ (val t).natAbs) : Soft cos t := by
  unfold Soft
  rw [Bool.eq_false_iff]
  intro h
  have := List.all_eq_true.mp all _ (List.contains_iff_mem.mp h)
  rw [Nat.blt_eq, ← (val_code t).1, Nat.mod_eq_zero_of_dvd d] at this
  omega

/-- The value of the C function between `2^-25` and `2^23`. -/
def SinpiOutcome (x : W) (n : Nat) : Prop :=
  (val (restOf (mag x)) = 0 ∧ as_if_sinpif_cr x =
    if n%2 = 0 then signWord (neg? x)
      else 0x3f800000#32 ^^^ signWord (xor (neg? x) (decide (2 ≤ n%4)))) ∨
  (val (restOf (mag x)) ≠ 0 ∧ Quarter x (restOf (mag x)) (decide (n%2 = 1))
    (quadrantSign n (restOf (mag x))) (as_if_sinpif_cr x))

/-- **The main branch of `sinpif`.** -/
theorem sinpi_main {x : W} (fx : finite x) (lo : 2^124 ≤ (val x).natAbs)
    (hi : (val x).natAbs < 2^172) : ∃ n, Halved (mag x) n ∧ SinpiOutcome x n := by
  have ma := mag_val x
  obtain ⟨n, H⟩ := halved (mag_fin fx) (by omega) (by omega)
  refine ⟨n, H, ?_⟩
  have rest := H.rest
  have small := H.small
  rw [ma] at rest
  by_cases soft : (hardOf false).contains (x.toNat % 2^31) = false
  · have body := sinpi_ordinary lo hi soft
    unfold sinpiBody at body
    rw [H.int, quadrant] at body
    dsimp only at body
    have ft := H.fin
    have h1 : (BitVec.ofNat 32 (n%4) &&& 1#32 == 0#32) = decide (n%2 = 0) := by
      have := bit0 n
      rw [bne, Bool.not_eq_eq_eq_not] at this
      rw [show (0 : W) = 0#32 from rfl] at this
      rw [this]
      by_cases h : n%2 = 0
      · simp [h]
      · simp [show n%2 = 1 by omega]
    rw [bit0, bit1, h1, sign_word] at body
    have G1 := H.grid
    have G2 := H.grid2
    unfold SinpiOutcome
    generalize restOf (mag x) = t at *
    have z : finite 0#32 := by unfold finite; decide
    have v0 : val 0#32 = 0 := by decide +kernel
    by_cases t0 : val t = 0
    · left
      refine ⟨t0, ?_⟩
      rw [(feq_iff ft z).mpr (by rw [t0, v0]), cond_t] at body
      rw [body]
      by_cases e : n%2 = 0
      · rw [decide_eq_true e, cond_t, ite_eq_left e]
      · rw [decide_eq_false e, cond_f, ite_eq_right e]
        rw [show (cond (decide (2 ≤ n%4)) 0x80000000#32 0#32 : W) = signWord (decide (2 ≤ n%4)) from rfl,
          BitVec.xor_comm _ 0x3f800000#32, ← BitVec.xor_assoc, flip_flip]
    · right
      refine ⟨t0, ?_⟩
      have ne : feq t 0#32 = false := by
        rw [Bool.eq_false_iff]
        intro h
        exact t0 (((feq_iff ft z).mp h).trans v0)
      rw [ne, cond_f] at body
      -- The sign of `t`.
      obtain ⟨s, hs, e, neg⟩ : ∃ s : Int, (s = 1 ∨ s = -1) ∧ val t = s*(val t).natAbs ∧
          decide (val t < 0) = decide (s = -1) := by
        by_cases h : val t < 0
        · exact ⟨-1, .inr rfl, by omega, by simp [h]⟩
        · exact ⟨1, .inl rfl, by omega, by simp [h]⟩
      have lo' : 2^124 ≤ (val t).natAbs := by
        by_cases n0 : n = 0
        · subst n0; omega
        · exact Nat.le_of_dvd (by omega) (G1 n0)
      have key : ∃ g m y, Rounded (decide (n%2 = 1)) t y g m ∧
          (fadd (result true (decide (n%2 = 1)) t).hi (result true (decide (n%2 = 1)) t).lo).toNat =
            y.toNat + (if sigma (decide (n%2 = 1)) s = 1 then 0 else 2^31) := by
        by_cases n0 : n = 0
        · subst n0
          refine rounded hs ft e lo' small (.inr ⟨?_, rfl, fun h => absurd h (by decide)⟩) ?_
          · rcases hs with h | h
            · exact h
            · subst h; omega
          · have code : t.toNat % 2^31 = x.toNat % 2^31 := by
              apply value_inj
              rw [← (val_code t).1, ← (val_code x).1]; omega
            unfold Soft
            rw [code]; exact soft
        · refine rounded hs ft e lo' small (.inl (G1 n0)) ?_
          by_cases odd : n%2 = 1
          · rw [decide_eq_true odd]; exact soft_of_grid soft_cosine (G1 n0)
          · rw [decide_eq_false odd]; exact soft_of_grid soft_sine (G2 (by omega))
      obtain ⟨g, m, y, R, w⟩ := key
      have y31 : y.toNat < 2^31 := by have := R.right.1; omega
      refine ⟨g, m, y, R, y31, ?_⟩
      have word : fadd (result true (decide (n%2 = 1)) t).hi (result true (decide (n%2 = 1)) t).lo =
          y ^^^ signWord (decide (n%2 = 0) && decide (val t < 0)) := by
        apply BitVec.eq_of_toNat_eq
        rw [w, flip_toNat, decide_eq_false (show ¬2^31 ≤ y.toNat by omega), Bool.false_xor, neg,
          Nat.mod_eq_of_lt y31]
        unfold sigma
        by_cases odd : n%2 = 1
        · simp [odd]
        · rcases hs with h | h <;> simp [h, show n%2 = 0 by omega]
      have body : as_if_sinpif_cr x = cond (decide (2 ≤ n%4))
          (fneg (fadd (result true (decide (n%2 = 1)) t).hi (result true (decide (n%2 = 1)) t).lo))
          (fadd (result true (decide (n%2 = 1)) t).hi (result true (decide (n%2 = 1)) t).lo) ^^^
            signWord (neg? x) := body
      rw [body, word]
      unfold quadrantSign
      generalize (decide (n%2 = 0) && decide (val t < 0)) = b
      cases decide (2 ≤ n%4) with
      | true =>
        rw [cond_t]
        change (y ^^^ signWord b ^^^ signWord true) ^^^ signWord (neg? x) = _
        rw [flip_flip, flip_flip]
        congr 2
        cases b <;> cases neg? x <;> rfl
      | false =>
        rw [cond_f, flip_flip]
        congr 2
        cases b <;> cases neg? x <;> rfl
  · -- The table.
    rw [Bool.not_eq_false] at soft
    have mem : x.toNat % 2^31 ∈ hardSine.map (·.1) := List.contains_iff_mem.mp soft
    obtain ⟨e, he, ex⟩ := List.mem_map.mp mem
    have ok := List.all_eq_true.mp hard_sine e he
    have less : ((hardSine.all fun e => Nat.blt (value F.n e.1) (2^146)) = true) := by decide +kernel
    have less := List.all_eq_true.mp less e he
    rw [Nat.blt_eq, ex, ← (val_code x).1] at less
    have n0 : n = 0 := by omega
    subst n0
    have code : (restOf (mag x)).toNat % 2^31 = e.1 := by
      rw [ex]
      apply value_inj
      rw [← (val_code _).1, ← (val_code x).1]; omega
    obtain ⟨R, top, call⟩ := hard_rounded ok code
    have call' := List.all_eq_true.mp hard_negative e he
    rw [beq_iff_eq] at call'
    refine .inr ⟨by omega, _, _, _, R, by rw [toNat_small (by omega)]; omega, ?_⟩
    unfold quadrantSign neg?
    rw [decide_eq_false (show ¬val (restOf (mag x)) < 0 by omega), Bool.and_false]
    have lt := x.isLt
    by_cases h : 2^31 ≤ x.toNat
    · have : x = BitVec.ofNat 32 (e.1+2^31) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_small (by omega)]; omega
      rw [this, call', ← this, decide_eq_true h]
      apply BitVec.eq_of_toNat_eq
      rw [flip_toNat, toNat_small (by omega), toNat_small (by omega),
        decide_eq_false (show ¬2^31 ≤ e.2.1 by omega)]
      simp; omega
    · have : x = BitVec.ofNat 32 e.1 := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_small (by omega)]; omega
      rw [this, call, ← this, decide_eq_false h]
      exact (BitVec.xor_zero).symm

/-! ### The other branches -/

theorem or_sign {y : W} (h : y.toNat < 2^31) (b : Bool) : signWord b ||| y = y ^^^ signWord b := by
  apply BitVec.eq_of_toNat_eq
  rw [flip_toNat, or_eq_add (k := 31) h (by cases b <;> decide),
    decide_eq_false (show ¬2^31 ≤ y.toNat by omega), Bool.false_xor, Nat.mod_eq_of_lt h]
  cases b
  · rw [show (signWord false).toNat = 0 from rfl]; simp
  · rw [show (signWord true).toNat = 2^31 by decide]; simp; omega

theorem sinpi_tiny {x : W} (pos : 0 < x.toNat % 2^31) (lt : x.toNat % 2^31 < 0x33000000)
    (y : (tinyOf (mag x)).toNat < 2^31) :
    as_if_sinpif_cr x = tinyOf (mag x) ^^^ signWord (neg? x) := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c4 : BitVec.ult (x &&& 0x7fffffff#32) 0x33000000#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, m]; simp; omega
  have none : search (fun k => cond (x &&& 0x7fffffff#32 == at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 k)) 0#32)
      (some (x &&& 0x80000000#32 ||| at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 k)) 1#32)) none) 6 = none := by
    apply search_none
    intro i hi
    have ne : x &&& 0x7fffffff#32 ≠ at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 i)) 0#32 := by
      intro h
      have all : ((List.range 6).all fun i =>
          Nat.ble 0x33000000 (at1 (at2 ASIF_HARD_SINPI (BitVec.ofNat 32 i)) 0#32).toNat) = true := by
        decide +kernel
      have := List.all_eq_true.mp all i (List.mem_range.mpr hi)
      rw [← h, m, Nat.ble_eq] at this
      omega
    rw [beq_eq_false_iff_ne.mpr ne]
    rfl
  rw [← or_sign y, ← sign_word]
  unfold as_if_sinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_f, c4, cond_t, none]
  exact Bool.cond_self _ (x &&& 0x80000000#32 ||| tinyOf (mag x))

theorem sinpi_nan {x : W} (h : 0x7f800000 ≤ x.toNat % 2^31) : as_if_sinpif_cr x = fsub x x := by
  have m := mag_eq x
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_sinpif_cr
  dsimp only
  rw [c1, cond_t]

theorem sinpi_zero {x : W} (h : x.toNat % 2^31 = 0) : as_if_sinpif_cr x = x := by
  have lt := x.isLt
  have : x = 0#32 ∨ x = 0x80000000#32 := by
    rcases Nat.lt_or_ge x.toNat (2^31) with l | l
    · left; apply BitVec.eq_of_toNat_eq; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; simp; omega
  rcases this with h | h <;> rw [h] <;> decide +kernel

theorem sinpi_large {x : W} (fx : finite x) (h : 2^172 ≤ (val x).natAbs) :
    as_if_sinpif_cr x = signWord (neg? x) := by
  have m := mag_eq x
  have f := fields fx
  have a := code_ge (x := x) (c := 0x4b000000)
    (by rw [show value F.n 0x4b000000 = 2^172 by decide +kernel]; exact h)
  have c1 : BitVec.ule 0x7f800000#32 (x &&& 0x7fffffff#32) = false := by
    rw [BitVec.ule, decide_eq_false_iff_not, m]; simp; omega
  have c2 : (x &&& 0x7fffffff#32 == 0#32) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at m; simp at m; omega
  have c3 : BitVec.ule 0x4b000000#32 (x &&& 0x7fffffff#32) = true := by
    rw [BitVec.ule, decide_eq_true_eq, m]; simp; omega
  unfold as_if_sinpif_cr
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t, sign_word]

end AsIf.Sincos
