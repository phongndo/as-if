import AsIf.Optimizations.BFOne.LLVM

/-!
Round two FP32 vectors at once, with one halfword per lane. The high
halves determine the threshold: after rebiasing the low halfword,
increment the high one iff the signed low halfword exceeds -1 or 0.
-/

namespace AsIf.BFOne.Packed
open X86 Fused

def upper (x : DWord) : Word := (x >>> 16).setWidth 16
def lower (x : DWord) : Word := x.setWidth 16

def far (h c : Word) : Bool :=
  let z := c &&& 0x7fff
  z != 0 && (2047 : Word).slt ((h &&& 0x7fff) - z)

def selector (h c : Word) : Word :=
  if far h c then ~~~(h ^^^ c) else h <<< 15

def adjust (h l c : Word) : Word :=
  let threshold := (selector h c).sshiftRight 15
  let carry := threshold.slt (l + 0x8000)
  h + (BitVec.ofBool carry).setWidth 16

def fast (h l : Word) : Word := h - l.sshiftRight 15

private theorem upper_eq (x : DWord) : (upper x).toNat = x.toNat / 65536 := by
  rw [upper, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

private theorem mask_eq (x : Word) : (x &&& 0x7fff).toNat = x.toNat % 32768 :=
  Nat.and_two_pow_sub_one_eq_mod _ 15

theorem far_eq (x : DWord) (c : Word) :
    far (upper x) c = true ↔ Far (x.toNat%0x80000000/65536) (c.toNat%32768) := by
  have pos (v : Word) : (2047 : Word).slt v = true ↔ 2048 ≤ v.toNat ∧ v.toNat < 32768 := by
    rw [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond v]
    have := v.isLt
    change (2047 : Int) < (if 2 * v.toNat < 65536 then (v.toNat : Int)
      else (v.toNat : Int) - 65536) ↔ _
    split <;> omega
  simp only [far, Bool.and_eq_true, bne_iff_ne, ne_eq, BitVec.toNat_eq, pos,
    BitVec.toNat_sub, mask_eq, upper_eq, Far, show (0 : Word).toNat = 0 by rfl]
  omega

private theorem asNat (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl

theorem selector_eq (x : DWord) (c : Word) :
    (selector (upper x) c).msb.toNat = (bit (Odd.shiftIn c) x).toNat := by
  have hx : x.toNat < 4294967296 := x.isLt
  simp only [selector, bit_eq, bump, far_eq]
  split
  · rw [BitVec.msb_not, BitVec.msb_xor, BitVec.msb_eq_decide, BitVec.msb_eq_decide, upper_eq]
    simp only [show 2^(16-1) ≤ x.toNat / 65536 ↔ 0x80000000 ≤ x.toNat by omega]
    change (true && !(decide (0x80000000 ≤ x.toNat) ^^ decide (32768 ≤ c.toNat))).toNat = _
    cases decide (0x80000000 ≤ x.toNat) <;> cases decide (32768 ≤ c.toNat) <;> rfl
  · rw [BitVec.msb_eq_decide, BitVec.toNat_shiftLeft, upper_eq, Nat.shiftLeft_eq]
    simp only [asNat, decide_eq_true_eq]
    split <;> omega

private theorem signFill (x : Word) :
    (x.sshiftRight 15).toNat = if x.msb then 65535 else 0 := by
  simp only [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide, decide_eq_true_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  split <;> omega

private theorem carry_eq (l q : Word) :
    ((q.sshiftRight 15).slt (l + 0x8000)).toNat =
      if 65536 ≤ l.toNat + 32767 + q.msb.toNat then 1 else 0 := by
  have := l.isLt
  rw [asNat]
  have h : (q.sshiftRight 15).slt (l + 0x8000) = true ↔ 65536 ≤ l.toNat + 32767 + q.msb.toNat := by
    simp only [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, signFill,
      BitVec.toNat_add, show (0x8000 : Word).toNat = 32768 by rfl,
      show ((2^16 : Nat) : Int) = 65536 by rfl]
    cases q.msb <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, ↓reduceIte] <;>
      split <;> split <;> omega
  simp only [h]

theorem adjust_eq (x : DWord) (c : Word) :
    adjust (upper x) (lower x) c = simple (Odd.shiftIn c) x := by
  have hx : x.toNat < 4294967296 := x.isLt
  have bound : (bit (Odd.shiftIn c) x).toNat ≤ 1 := by
    rw [bit_eq]; exact bump_bound ..
  simp only [adjust, simple, BitVec.toNat_eq, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofBool, upper_eq,
    carry_eq, selector_eq, lower, show (32767 : DWord).toNat = 32767 by rfl]
  split <;> omega

/-- A block without any halfway low word can use only sign extension
and subtraction. This holds for all bit patterns, including modular wrap. -/
theorem fast_eq (x : DWord) (c : Word) (h : lower x ≠ 0x8000) :
    fast (upper x) (lower x) = simple (Odd.shiftIn c) x := by
  have hx : x.toNat < 4294967296 := x.isLt
  have bound : (bit (Odd.shiftIn c) x).toNat ≤ 1 := by
    rw [bit_eq]; exact bump_bound ..
  simp only [fast, simple, ne_eq, BitVec.toNat_eq, BitVec.toNat_sub, signFill,
    BitVec.msb_eq_decide, decide_eq_true_eq, upper_eq, lower, BitVec.toNat_setWidth,
    show (0x8000 : Word).toNat = 32768 by rfl, show (32767 : DWord).toNat = 32767 by rfl,
    BitVec.toNat_add,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h ⊢
  split <;> omega

def lane (slow : Bool) (n : DWord) (a b c : Word) : Word :=
  let r := rn n a b c
  if slow then adjust (upper r) (lower r) c else fast (upper r) (lower r)

theorem correct {a b c : Word} {n : DWord} (hn : permitted a b c n) (slow : Bool)
    (test : lower (rn n a b c) = 0x8000 → slow = true) :
    allowed .bfloat16 a.toNat b.toNat c.toNat (n.toNat/65536) ∧
    (lane slow n a b c).toNat =
      fma .bfloat16 .nearest (n.toNat/65536) (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) := by
  rw [lane]
  split
  · rw [adjust_eq]; exact ir_correct hn
  · rename_i h
    rw [fast_eq _ c (fun eq => h (test eq))]
    exact ir_correct hn

/-! Each input dword contains two adjacent BF16 elements in little-endian
order. Split by parity for the two FMAs, then gather the upper and lower
halfwords for a common comparison and block decision. -/

def get (odd : Bool) (x : DWord) : Word := if odd then upper x else lower x

def expand (odd : Bool) (x : DWord) : DWord :=
  if odd then x &&& 0xffff0000 else x <<< 16

def highs (e o : DWord) : DWord := (e >>> 16) ||| (o &&& 0xffff0000)
def lows (e o : DWord) : DWord := (e &&& (BitVec.allOnes 16).setWidth 32) ||| (o <<< 16)

private theorem maskBit (i : Nat) (hi : i < 32) :
    (0xffff0000 : DWord).getLsbD i = !decide (i < 16) := by
  rw [show (0xffff0000 : DWord) = ~~~((BitVec.allOnes 16).setWidth 32) by rfl,
    BitVec.getLsbD_not, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    decide_eq_true hi, Bool.true_and, Bool.true_and]

theorem expand_eq (t : Bool) (x : DWord) : expand t x = Odd.shiftIn (get t x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : i-16 < 16 := by omega
  cases t <;>
    simp only [expand, get, upper, lower, Odd.shiftIn, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, maskBit _ hi, decide_eq_true hi, decide_eq_true h,
      decide_eq_true (show i-16 < 32 by omega), Bool.true_and]
  by_cases l : i < 16
  · simp [l]
  · rw [Nat.add_sub_of_le (Nat.le_of_not_lt l), Bool.and_comm]

theorem gather_eq (t : Bool) (x : Bool → DWord) :
    get t (highs (x false) (x true)) = upper (x t) ∧
    get t (lows (x false) (x true)) = lower (x t) := by
  cases t <;> constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [get, highs, lows, upper, lower, Bool.false_eq_true, ↓reduceIte,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_allOnes,
      maskBit _ (show i < 32 by omega), maskBit _ (show 16+i < 32 by omega),
      BitVec.getLsbD_of_ge (x false) (16+(16+i)) (by omega), decide_eq_true hi,
      decide_eq_true (show i < 32 by omega), decide_eq_true (show 16+i < 32 by omega),
      decide_eq_false (show ¬16+i < 16 by omega), Nat.add_sub_cancel_left,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_false,
      Bool.false_and, Bool.or_false, Bool.false_or]

def widePair (n : Bool → DWord) (a b c : DWord) (t : Bool) : DWord :=
  let ext x := read .binary32 (expand t x).toNat
  BitVec.ofNat 32 (fma .binary32 .nearest (n t).toNat (ext a) (ext b) (ext c))

theorem widePair_eq (n : Bool → DWord) (a b c : DWord) (t : Bool) :
    widePair n a b c t = rn (n t) (get t a) (get t b) (get t c) := by
  simp only [widePair, expand_eq, rn]

/-- Pair expression for a direct LLVM substitution. Both the original
16-bit lanes and the final result are interpreted in little-endian order. -/
def interleaved (n : Bool → DWord) (a b c : DWord) (t : Bool) : Word :=
  let r := widePair n a b c
  let h := get t (highs (r false) (r true))
  let l := get t (lows (r false) (r true))
  let z := get t c
  let delta := (h &&& 0x7fff) - (z &&& 0x7fff)
  let distant := (z &&& 0x7fff) != 0 && (2047 : Word).slt delta
  let sel := if distant then (h ^^^ z) ^^^ 65535 else h <<< 15
  let carry := (sel.sshiftRight 15).slt (l + 0x8000)
  h + (BitVec.ofBool carry).setWidth 16

theorem pair_correct (n : Bool → DWord) (a b c : DWord) (t : Bool)
    (hn : permitted (get t a) (get t b) (get t c) (n t)) :
    allowed .bfloat16 (get t a).toNat (get t b).toNat (get t c).toNat ((n t).toNat/65536) ∧
    (interleaved n a b c t).toNat = fma .bfloat16 .nearest ((n t).toNat/65536)
      (read .bfloat16 (get t a).toNat) (read .bfloat16 (get t b).toNat)
      (read .bfloat16 (get t c).toNat) := by
  have ⟨hh,hl⟩ := gather_eq t (widePair n a b c)
  have complement (x : Word) : x ^^^ 65535 = ~~~x := BitVec.xor_allOnes
  simp only [interleaved, hh, hl, complement]
  rw [widePair_eq]
  exact correct hn true (fun _ => rfl)

theorem disjoint (e o : DWord) :
    (e >>> 16) &&& (o &&& 0xffff0000) = 0 ∧
      (e &&& (0xffff : DWord)) &&& (o <<< 16) = 0 := by
  have zero (i : Nat) : (0 : DWord).getLsbD i = false := BitVec.getLsbD_zero
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and,
      maskBit i hi, zero]
    by_cases h : i < 16
    · simp [h]
    · rw [BitVec.getLsbD_of_ge e _ (by omega), Bool.false_and]
  · have lo : (0xffff : DWord).getLsbD i = decide (i < 16) := by
      rw [show (0xffff : DWord) = ~~~(0xffff0000 : DWord) by rfl, BitVec.getLsbD_not,
        maskBit i hi, decide_eq_true hi, Bool.true_and, Bool.not_not]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, lo, BitVec.getLsbD_shiftLeft,
      zero]
    cases decide (i < 16) <;> simp

theorem delta_safe (h z : Word) : ¬(h &&& 0x7fff).ssubOverflow (z &&& 0x7fff) := by
  have low (x : Word) : (x &&& 0x7fff).msb = false := by
    rw [BitVec.msb_and, show (0x7fff : Word).msb = false by rfl, Bool.and_false]
  rw [BitVec.ssubOverflow_eq, low, low]
  simp

theorem flip (x : Word) : x ^^^ 0x8000 = x + 0x8000 := by
  have a : (x.toNat ^^^ 32768) / 2^15 = (x.toNat / 32768 ^^^ 1) := Nat.xor_div_two_pow ..
  have b : (x.toNat ^^^ 32768) % 2^15 = x.toNat % 32768 := by
    rw [Nat.xor_mod_two_pow, show 32768%2^15 = 0 by rfl, Nat.xor_zero]
  rw [BitVec.toNat_eq, BitVec.toNat_xor, BitVec.toNat_add,
    show (0x8000 : Word).toNat = 32768 by rfl]
  have hx := x.isLt
  rcases show x.toNat/32768 = 0 ∨ x.toNat/32768 = 1 by omega with l|l <;>
    rw [l] at a <;> simp only [Nat.zero_xor, Nat.xor_self] at a <;> omega

/-- Additional obligations and arithmetic after InstCombine. -/
theorem combined_correct (n : Bool → DWord) (a b c : DWord) (t : Bool)
    (hn : permitted (get t a) (get t b) (get t c) (n t)) :
    allowed .bfloat16 (get t a).toNat (get t b).toNat (get t c).toNat ((n t).toNat/65536) ∧
    (let r := widePair n a b c
     let e := r false
     let o := r true
     let h := get t (highs e o)
     let l := get t (lows e o)
     let z := get t c
     let delta := (h &&& 0x7fff) - (z &&& 0x7fff)
     let distant := (z &&& 0x7fff) != 0 && (2047 : Word).slt delta
     let sel := if distant then (z ^^^ h) ^^^ 65535 else h <<< 15
     let carry := (sel.sshiftRight 15).slt (l ^^^ 0x8000)
     (e >>> 16) &&& (o &&& 0xffff0000) = 0 ∧
     (e &&& (0xffff : DWord)) &&& (o <<< 16) = 0 ∧
     ¬(h &&& 0x7fff).ssubOverflow (z &&& 0x7fff) ∧
     (h + (BitVec.ofBool carry).setWidth 16).toNat =
       fma .bfloat16 .nearest ((n t).toNat/65536)
         (read .bfloat16 (get t a).toNat) (read .bfloat16 (get t b).toNat)
         (read .bfloat16 (get t c).toNat)) := by
  have ⟨ok, eq⟩ := pair_correct n a b c t hn
  have ⟨d₀,d₁⟩ := disjoint (widePair n a b c false) (widePair n a b c true)
  refine ⟨ok, d₀, d₁, delta_safe _ _, ?_⟩
  simp only [flip, BitVec.xor_comm (get t c)]
  exact eq

variable {k : Nat}

def screen (l : Fin k → DWord) : Bool :=
  (List.finRange k).any fun i => get false (l i) == 0x8000 || get true (l i) == 0x8000

theorem screen_hit (l : Fin k → DWord) (i : Fin k) (t : Bool)
    (h : get t (l i) = 0x8000) : screen l = true := by
  apply List.any_eq_true.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  cases t <;> simp [h]

def block (always : Bool) (n : Fin k → Bool → DWord) (a b c : Fin k → DWord)
    (i : Fin k) (t : Bool) : Word :=
  let r j := widePair (n j) (a j) (b j) (c j)
  let h := highs (r i false) (r i true)
  let l j := lows (r j false) (r j true)
  if always || screen l then adjust (get t h) (get t (l i)) (get t (c i))
  else fast (get t h) (get t (l i))

/-- All lanes of either block strategy. Each of the two expanded vectors
can choose its own permitted NaN per lane, independently of every other
choice. The screen can inspect any padding lanes. -/
theorem block_correct (always : Bool) (n : Fin k → Bool → DWord) (a b c : Fin k → DWord)
    (i : Fin k) (t : Bool)
    (hn : permitted (get t (a i)) (get t (b i)) (get t (c i)) (n i t)) :
    allowed .bfloat16 (get t (a i)).toNat (get t (b i)).toNat (get t (c i)).toNat
      ((n i t).toNat/65536) ∧
    (block always n a b c i t).toNat = fma .bfloat16 .nearest ((n i t).toNat/65536)
      (read .bfloat16 (get t (a i)).toNat) (read .bfloat16 (get t (b i)).toNat)
      (read .bfloat16 (get t (c i)).toNat) := by
  let r (j : Fin k) := widePair (n j) (a j) (b j) (c j)
  let l (j : Fin k) := lows (r j false) (r j true)
  have ⟨hh,hl⟩ := gather_eq t (r i)
  rw [show r i t = _ from widePair_eq (n i) (a i) (b i) (c i) t] at hh hl
  have eq := correct hn (always || screen l) (fun h => by
    rw [screen_hit l i t (hl.trans h), Bool.or_true])
  have result : block always n a b c i t =
      lane (always || screen l) (n i t) (get t (a i)) (get t (b i)) (get t (c i)) := by
    let h := highs (r i false) (r i true)
    change (if always || screen l then adjust (get t h) (get t (l i)) (get t (c i))
            else fast (get t h) (get t (l i))) = _
    have high : get t h = _ := hh
    have low : get t (l i) = _ := hl
    rw [high, low]
    rfl
  rw [result]
  exact eq

end AsIf.BFOne.Packed
