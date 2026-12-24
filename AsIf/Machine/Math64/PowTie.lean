import AsIf.Machine.Math64.HeapCalls
import AsIf.Machine.Math64.Limb
import AsIf.Machine.Math64.LimbBlocks
import AsIf.Machine.Math64.PowNear
import AsIf.Machine.Math64.PowCore
import AsIf.Machine.Loop

/-!
What the proofs of `powf_tie` and `pow_tie` on both machines share.

Both functions decide whether `x^y = z` for numbers with few digits. After some tests, which use no
memory, they compute `a^n` and `z^(2^r)` in two arrays of 8 or 32 limbs and compare them. `Inv` is
the invariant of the three loops. The rules `start_wp`, `mul_u`, `mul_w` and `free_wp` are for the
calls, and the lemmas after them for the steps of the loops.
-/

namespace AsIf.Machine.Math64.PowTie

open AsIf.Math64 AsIf.Machine.Sym AsIf.Machine.HeapCalls
open AsIf.Math64.PowfNear (ctzll_spec)

/-! ### The number of zeros at the end of a word -/

theorem ctz_find {x : W64} (h : x ≠ 0#64) :
    (List.range 64).find? x.toNat.testBit = some (ctzll x).toNat := by
  have pos : x.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  rcases c : (List.range 64).find? x.toNat.testBit with _ | i
  · rw [List.find?_range_eq_none] at c
    refine absurd (Nat.eq_of_testBit_eq fun i => ?_) pos
    rw [Nat.zero_testBit]
    by_cases l : i < 64
    · simpa using c i l
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · have m := (List.find?_range_eq_some.mp c).2.1
    rw [List.mem_range] at m
    unfold ctzll
    rw [c, Option.getD_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- `tzcnt` of a word that is not zero. -/
theorem ctz64_eq {x : W64} (h : x ≠ 0#64) : ctz64 x = up (ctzll x) := by
  have l := (ctzll_spec h).1
  show BitVec.ofNat 64 (((List.range 64).find? (x.toNat % 2^64).testBit).getD 64) = _
  rw [Nat.mod_eq_of_lt x.isLt, ctz_find h, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [Machine.toNat_up, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem reverse_zero (m i : Nat) : ∀ k, k ≤ i → reverse (m * 2^i) k = 0
  | 0, _ => rfl
  | k+1, h => by
    have e : m * 2^i / 2^k % 2 = 0 := by
      rw [show i = k + 1 + (i - k - 1) by omega, Nat.pow_add, Nat.pow_succ,
        show m * (2^k * 2 * 2^(i - k - 1)) = 2^k * (2 * (m * 2^(i - k - 1))) by ac_rfl,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
      omega
    unfold reverse
    rw [reverse_zero m i k (by omega), e]

theorem reverse_range {m i : Nat} (o : m % 2 = 1) : ∀ k, i < k →
    2^(k-1-i) ≤ reverse (m * 2^i) k ∧ reverse (m * 2^i) k < 2^(k-i)
  | k+1, h => by
    unfold reverse
    by_cases e : i = k
    · subst e
      rw [reverse_zero m i i (Nat.le_refl i), Nat.mul_div_cancel _ (Nat.two_pow_pos i), o,
        show i + 1 - 1 - i = 0 by omega, show i + 1 - i = 1 by omega]
      decide
    · have ⟨a, b⟩ := reverse_range (i := i) o k (by omega)
      have s : 2^(k+1-1-i) = 2 * 2^(k-1-i) := by
        rw [show k + 1 - 1 - i = k - 1 - i + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have t : 2^(k+1-i) = 2 * 2^(k-i) := by
        rw [show k + 1 - i = k - i + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      rw [s, t]
      omega

/-- `rbit` and `clz` of a word that is not zero. -/
theorem clz_rbit {x : W64} (h : x ≠ 0#64) : clz64 ((Un.rbit 64).eval x) = up (ctzll x) := by
  obtain ⟨l, s, o⟩ := ctzll_spec h
  have ⟨a, b⟩ := reverse_range (i := (ctzll x).toNat) o 64 l
  rw [← s] at a b
  have lt : reverse x.toNat 64 < 2^64 :=
    Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have e : ((Un.rbit 64).eval x).toNat = reverse x.toNat 64 := by
    show (BitVec.ofNat 64 (reverse (x.toNat % 2^64) 64)).toNat = _
    rw [Nat.mod_eq_of_lt x.isLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt]
  have n : reverse x.toNat 64 ≠ 0 := by
    have := Nat.two_pow_pos (64 - 1 - (ctzll x).toNat)
    omega
  have g : (reverse x.toNat 64).log2 = 63 - (ctzll x).toNat := by
    have p := (Nat.log2_lt n).mpr b
    have q := (Nat.le_log2 n).mpr a
    omega
  rw [clz64_eq (fun z => n (by rw [← e, z]; rfl)), e, g]
  apply BitVec.eq_of_toNat_eq
  rw [Machine.toNat_up, BitVec.toNat_ofNat]
  omega

/-! ### The two functions -/

/-- `a^k` in `L` limbs. -/
def power (L : Nat) (a : W64) (k : Nat) : List W64 :=
  loop (fun _ u => let (_, u) := asif_m64_mul_limb u L a; u) k (set (limbs L) 0#32 1#64)

theorem power_succ (L : Nat) (a : W64) (k : Nat) :
    (asif_m64_mul_limb (power L a k) L a).2 = power L a (k+1) := rfl

/-- The bits in which the first `k` limbs differ. -/
def differ (u w : List W64) (k : Nat) : W64 :=
  loop (fun i r => r ||| (nth u i ^^^ nth w i)) k 0#64

def same (L : Nat) (u w : List W64) : W := bit (differ u w L == 0#64)

/-- Whether `a^n = z^(2^s)` in `L` limbs. -/
def equal (L : Nat) (a z n : W64) (s : Nat) : W :=
  same L (power L a n.toNat) (power L z (1#64 <<< s).toNat)

/-- The functions after the tests of `y`, which is `n * 2^(-r)`. -/
def rest (L : Nat) (most : W64) (deep : W) (x : Sbinary) (i : W) (z : Sbinary) (n : W64) (r : W) :
    W :=
  cond ((cond (i != 0#32) (-(BitVec.signExtend 64 (x.e + ctzll x.m) * n))
      (BitVec.signExtend 64 (x.e + ctzll x.m) * n)) !=
        BitVec.signExtend 64 z.e * (1#64 <<< r.toNat)) 0#32
    (cond (x.m >>> (ctzll x.m).toNat == 1#64) (bit (z.m == 1#64))
      (cond ((i != 0#32 || BitVec.ult most n) || BitVec.slt deep r) 0#32
        (equal L (x.m >>> (ctzll x.m).toNat) z.m n r.toNat)))

/-- The odd part of `y`, with a positive exponent moved in. -/
def odd (y : Sbinary) : W64 := cond (BitVec.slt 0#32 (y.e + ctzll y.m))
  (y.m >>> (ctzll y.m).toNat <<< (y.e + ctzll y.m).toNat) (y.m >>> (ctzll y.m).toNat)

def roots (y : Sbinary) : W :=
  cond (BitVec.slt 0#32 (y.e + ctzll y.m)) 0#32 (-(y.e + ctzll y.m))

theorem pow_tie_eq (x y z : Sbinary) (i : W) : asif_m64_pow_tie x i y z =
    cond (BitVec.slt 10#32 (y.e + ctzll y.m) || BitVec.slt (y.e + ctzll y.m) (-10#32)) 0#32
      (cond (BitVec.ult 0x433#64 (odd y)) 0#32
        (rest 32 34#64 5#32 x i z (odd y) (roots y))) := by
  unfold asif_m64_pow_tie rest equal same differ power odd roots
  rfl

theorem powf_tie_eq (x y z : Sbinary) (i : W) : asif_m64_powf_tie x i y z =
    cond (BitVec.slt 8#32 (y.e + ctzll y.m) || BitVec.slt (y.e + ctzll y.m) (-7#32)) 0#32
      (rest 8 16#64 3#32 x i z (odd y) (roots y)) := by
  unfold asif_m64_powf_tie rest equal same differ power odd roots
  rfl

theorem power_length (L : Nat) (a : W64) : ∀ k, (power L a k).length = L
  | 0 => List.length_set.trans List.length_replicate
  | k+1 => by
    rw [← power_succ, Defined.mul_limb_length]
    exact power_length L a k

/-! ### The tests -/

section
variable {y : Sbinary}

/-- The test of the exponent, for a range from `-m` to `k`. -/
theorem out_iff {e k m : W} (hk : k.toInt = k.toNat) (hm : m.toInt = -(-m).toNat) :
    (BitVec.slt k e || BitVec.slt e m) = false ↔ m.toInt ≤ e.toInt ∧ e.toInt ≤ k.toInt := by
  rw [Bool.or_eq_false_iff, BitVec.slt_eq_decide, BitVec.slt_eq_decide, decide_eq_false_iff_not,
    decide_eq_false_iff_not]
  omega

/-- `add` and `cmp` on x86-64. -/
theorem out_x86 (e : W) : BitVec.ult (e + 10#32) 21#32 =
      !(BitVec.slt 10#32 e || BitVec.slt e (-10#32)) ∧
    BitVec.ult (e + 7#32) 16#32 = !(BitVec.slt 8#32 e || BitVec.slt e (-7#32)) := by
  have t := BitVec.toInt_eq_toNat_cond e
  have := e.isLt
  constructor
  all_goals
    rw [BitVec.slt_eq_decide, BitVec.slt_eq_decide, BitVec.ult, BitVec.toNat_add, Bool.eq_iff_iff,
      Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_iff, decide_eq_false_iff_not,
      decide_eq_false_iff_not]
  · rw [show (10#32).toInt = 10 from rfl, show (-10#32 : W).toInt = -10 from by decide,
      show (10#32).toNat = 10 from rfl, show (21#32).toNat = 21 from rfl]
    split at t <;> omega
  · rw [show (8#32).toInt = 8 from rfl, show (-7#32 : W).toInt = -7 from by decide,
      show (7#32).toNat = 7 from rfl, show (16#32).toNat = 16 from rfl]
    split at t <;> omega

/-- `sub` and `cmn` on AArch64. -/
theorem out_arm (e : W) : BitVec.ult (up (e - 11#32) + 21#64) 0x100000000#64 =
      (BitVec.slt 10#32 e || BitVec.slt e (-10#32)) ∧
    BitVec.ult (up (e - 9#32) + 16#64) 0x100000000#64 =
      (BitVec.slt 8#32 e || BitVec.slt e (-7#32)) := by
  have t := BitVec.toInt_eq_toNat_cond e
  have := e.isLt
  constructor
  all_goals
    rw [BitVec.slt_eq_decide, BitVec.slt_eq_decide, BitVec.ult, BitVec.toNat_add, Machine.toNat_up,
      BitVec.toNat_sub, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff,
      decide_eq_true_iff]
  · rw [show (10#32).toInt = 10 from rfl, show (-10#32 : W).toInt = -10 from by decide,
      show (11#32).toNat = 11 from rfl, show (21#64).toNat = 21 from rfl,
      show (0x100000000#64).toNat = 2^32 from rfl]
    split at t <;> omega
  · rw [show (8#32).toInt = 8 from rfl, show (-7#32 : W).toInt = -7 from by decide,
      show (9#32).toNat = 9 from rfl, show (16#64).toNat = 16 from rfl,
      show (0x100000000#64).toNat = 2^32 from rfl]
    split at t <;> omega

theorem deep_arm (e : W) (n : Nat) (h : 0 < n) (h' : n < 2147483648) :
    (BitVec.slt (e + BitVec.ofNat 32 n) 0#32 ==
      BitVec.slt ((e ^^^ e + BitVec.ofNat 32 n) &&& (e + BitVec.ofNat 32 n ^^^ BitVec.ofNat 32 n))
        0#32) = !BitVec.slt e (BitVec.ofNat 32 (4294967296 - n)) := by
  rw [← slt_arm_cmn32 e _ n h h' rfl]
  congr 1
  rw [← msb_slt32, BitVec.msb_and, BitVec.xor_comm (e + _) (BitVec.ofNat 32 n), BitVec.msb_xor,
    BitVec.msb_xor]
  rfl

/-- What the tests need of the exponent. -/
theorem roots_range (h0 : -10 ≤ (y.e + ctzll y.m).toInt) (h1 : (y.e + ctzll y.m).toInt ≤ 10) :
    ((roots y).toNat : Int) = max 0 (-(y.e + ctzll y.m).toInt) := by
  unfold roots
  rw [zero_slt]
  generalize y.e + ctzll y.m = e at *
  have t := BitVec.toInt_eq_toNat_cond e
  have := e.isLt
  by_cases p : 0 < e.toInt
  · rw [decide_eq_true p, Bool.cond_true]
    show (0 : Int) = _
    omega
  · rw [decide_eq_false p, Bool.cond_false, BitVec.toNat_neg]
    split at t <;> omega

theorem deep_eq (h0 : -10 ≤ (y.e + ctzll y.m).toInt) (h1 : (y.e + ctzll y.m).toInt ≤ 10) (k : Nat)
    (hk : k < 32) : BitVec.slt (BitVec.ofNat 32 k) (roots y) =
      BitVec.slt (y.e + ctzll y.m) (-BitVec.ofNat 32 k) := by
  have r := roots_range h0 h1
  have t := BitVec.toInt_eq_toNat_cond (roots y)
  have a : (BitVec.ofNat 32 k).toInt = k := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
  have b : (-BitVec.ofNat 32 k).toInt = -k := by
    rw [BitVec.toInt_neg, a]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [BitVec.slt_eq_decide, BitVec.slt_eq_decide, a, b, decide_eq_decide]
  split at t <;> omega

/-- `y.m` as the machines shift it. -/
theorem odd_eq (h1 : (y.e + ctzll y.m).toInt ≤ 10) : y.m >>> (ctzll y.m).toNat <<<
    ((cond (BitVec.slt (y.e + ctzll y.m) 0#32) 0#32 (y.e + ctzll y.m)).toNat % 64) = odd y :=
  (shift_eq (by omega)).symm

theorem roots_eq (y : Sbinary) :
    cond (BitVec.slt (y.e + ctzll y.m) 0#32) (0#32 - (y.e + ctzll y.m)) 0#32 = roots y :=
  (rest_eq _).symm

end

/-- The end of a way that gives the result `v`. -/
theorem word {v r : W} (h : r = v) : v = r ∧ r.toNat < 4294967296 := ⟨h.symm, r.isLt⟩

theorem ult_succ (n : W64) {m : Nat} (h : m < 2^32) :
    BitVec.ult n (BitVec.ofNat 64 (m + 1)) = !BitVec.ult (BitVec.ofNat 64 m) n := by
  rw [BitVec.ult, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Bool.eq_iff_iff,
    Bool.not_eq_true', decide_eq_true_iff, decide_eq_false_iff_not]
  omega

/-- The third test bounds the number of roots. -/
theorem few_roots {y : Sbinary} (h0 : -10 ≤ (y.e + ctzll y.m).toInt)
    (h1 : (y.e + ctzll y.m).toInt ≤ 10) {k : Nat} (hk : k ≤ 5) : (roots y).toNat < 64 ∧
      (BitVec.slt (BitVec.ofNat 32 k) (roots y) = false → (roots y).toNat ≤ 5) := by
  have r := roots_range h0 h1
  have t := BitVec.toInt_eq_toNat_cond (roots y)
  refine ⟨by omega, fun h => ?_⟩
  have a : (BitVec.ofNat 32 k).toInt = k := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> rw [BitVec.toNat_ofNat] <;> omega
  rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, a] at h
  split at t <;> omega

/-- The tests after those of `y`, on both machines. If all fail, the function goes on with `J`. -/
theorem rest_goal {L most : Nat} {deep : W} {x z : Sbinary} {i r R : W} {n a l : W64} {t s : Bool}
    {J : Prop} (hr : r.toNat < 64) (hm : most < 2^32)
    (hR : R = rest L (BitVec.ofNat 64 most) deep x i z n r)
    (hl : l = BitVec.signExtend 64 (x.e + ctzll x.m) * n)
    (ha : a = x.m >>> (ctzll x.m).toNat) (hs : s = BitVec.slt deep r)
    (ht : t = (cond (i == 0#32) l (0#64 - l) == BitVec.signExtend 64 z.e <<< (r.toNat % 64)))
    (hJ : R = equal L a z.m n r.toNat → s = false → n.toNat ≤ most → J) :
    if* t then
      if* a == 1#64 then bit (z.m == 1#64) = R ∧ R.toNat < 4294967296 else
      if* i == 0#32 then
        if* s then 0#32 = R ∧ R.toNat < 4294967296 else
        if* BitVec.ult n (BitVec.ofNat 64 (most + 1)) then J else
          0#32 = R ∧ R.toNat < 4294967296 else
      0#32 = R ∧ R.toNat < 4294967296 else
    0#32 = R ∧ R.toNat < 4294967296 := by
  subst hl ha hs
  have e1 : (cond (i != 0#32) (-(BitVec.signExtend 64 (x.e + ctzll x.m) * n))
      (BitVec.signExtend 64 (x.e + ctzll x.m) * n) !=
        BitVec.signExtend 64 z.e * (1#64 <<< r.toNat)) = !t := by
    rw [ht, bne, bne, Nat.mod_eq_of_lt hr, BitVec.zero_sub,
      BitVec.shiftLeft_eq_mul_twoPow (BitVec.signExtend 64 z.e),
      show BitVec.twoPow 64 r.toNat = 1#64 <<< r.toNat from rfl]
    cases i == 0#32 <;> rfl
  have e2 : (n.toNat ≤ most) ↔ BitVec.ult (BitVec.ofNat 64 most) n = false := by
    rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have e3 := ult_succ n hm
  clear ht
  rw [e3]
  rw [e2] at hJ
  unfold rest at hR
  rw [e1] at hR
  have e4 : (i != 0#32) = !(i == 0#32) := rfl
  rw [e4] at hR
  refine ⟨fun h1 => ⟨fun h2 => word ?_, fun h2 => ⟨fun h3 => ⟨fun h4 => word ?_, fun h4 =>
    ⟨fun h5 => ?_, fun h5 => word ?_⟩⟩, fun h3 => word ?_⟩⟩, fun h1 => word ?_⟩
  · rw [hR, h1, h2]; rfl
  · rw [hR, h1, h2, h3, h4, Bool.or_true]; rfl
  · rw [Bool.not_eq_true'] at h5
    refine hJ ?_ h4 h5
    rw [hR, h1, h2, h3, h4, h5]; rfl
  · rw [Bool.not_eq_false'] at h5
    rw [hR, h1, h2, h3, h5]; rfl
  · rw [hR, h1, h2, h3]; rfl
  · rw [hR, h1]; rfl

/-! ### The two arrays -/

section
variable {h K K' : Heap} {u w c n v : W64} {us ws : List W64} {L : Nat}

/-- The heap of the caller with the arrays `us` at `u` and `ws` at `w`. -/
structure Two (h : Heap) (u w : W64) (us ws : List W64) (K : Heap) : Prop where
  u0 : u ≠ 0#64
  w0 : w ≠ 0#64
  on : Blocks h [⟨u.toNat, us, true⟩, ⟨w.toNat, ws, true⟩] K

theorem Two.make {K1 : Heap} (e : n.toNat = L) (L0 : 0 < L) (p : Limbs.post [n] h [u] K1)
    (q : Limbs.post [n] K1 [w] K) : Two h u w (limbs L) (limbs L) K := by
  have ⟨u0, a⟩ := (Limbs.on (Blocks.start h) e L0).2 u K1 p
  have ⟨w0, b⟩ := (Limbs.on a e L0).2 w K q
  exact ⟨u0, w0, b⟩

theorem Two.one_u (t : Two h u w (limbs L) ws K) (L0 : 0 < L) (a : W64) :
    allowed K.wr u.toNat 8 = true ∧
      Two h u w (power L a 0) ws (K.store u.toNat 8 (1#64).toNat) := by
  have ⟨p, q⟩ := t.on.store 0 rfl (j := 0) (by rw [Blocks.limbs_len]; exact L0) 1#64
  exact ⟨p, t.u0, t.w0, q⟩

theorem Two.one_w (t : Two h u w us (limbs L) K) (L0 : 0 < L) (a : W64) :
    allowed K.wr w.toNat 8 = true ∧
      Two h u w us (power L a 0) (K.store w.toNat 8 (1#64).toNat) := by
  have ⟨p, q⟩ := t.on.store 1 rfl (j := 0) (by rw [Blocks.limbs_len]; exact L0) 1#64
  exact ⟨p, t.u0, t.w0, q⟩

theorem Two.mul_u {a : W64} {k : Nat} (t : Two h u w (power L a k) ws K) (e : n.toNat = L) :
    MulLimb.pre [u, n, a] K ∧
      ∀ v K', MulLimb.post [u, n, a] K [v] K' → Two h u w (power L a (k+1)) ws K' := by
  subst e
  have ⟨p, q⟩ := MulLimb.on (c := a) t.on 0 rfl (power_length ..)
  exact ⟨p, fun v K' m => ⟨t.u0, t.w0, (q v K' m).2⟩⟩

theorem Two.mul_w {a : W64} {k : Nat} (t : Two h u w us (power L a k) K) (e : n.toNat = L) :
    MulLimb.pre [w, n, a] K ∧
      ∀ v K', MulLimb.post [w, n, a] K [v] K' → Two h u w us (power L a (k+1)) K' := by
  subst e
  have ⟨p, q⟩ := MulLimb.on (c := a) t.on 1 rfl (power_length ..)
  exact ⟨p, fun v K' m => ⟨t.u0, t.w0, (q v K' m).2⟩⟩

theorem Two.free (t : Two h u w us ws K) : Free.pre [u] K ∧ ∀ K1, Free.post [u] K [] K1 →
    Free.pre [w] K1 ∧ ∀ K2, Free.post [w] K1 [] K2 → K2 = h := by
  have ⟨p, q⟩ := Free.on t.on 0 rfl t.u0
  refine ⟨p, fun K1 m => ?_⟩
  have ⟨p, q⟩ := Free.on (q K1 m) 0 rfl t.w0
  exact ⟨p, fun K2 m => (q K2 m).nil⟩

/-! ### The invariant

`D` is the result of the source function and `z` the base of the second power. -/

/-- Before the arrays: `n`, `a` and `r`. -/
def InvA (L : Nat) (D : W) (z : W64) (h : Heap) : List W64 → Heap → Prop
  | [n, a, r], K => D = equal L a z n r.toNat ∧ r.toNat ≤ 5 ∧ n.toNat ≤ 34 ∧ K = h
  | _, _ => False

/-- The first loop has `m` steps to do. -/
def InvB (L : Nat) (D : W) (z : W64) (h : Heap) : List W64 → Heap → Prop
  | [m, a, r, u, w], K => ∃ n : W64, D = equal L a z n r.toNat ∧ r.toNat ≤ 5 ∧ n.toNat ≤ 34 ∧
      0 < m.toNat ∧ m.toNat ≤ n.toNat ∧
      Two h u w (power L a (n.toNat - m.toNat)) (power L z 0) K
  | _, _ => False

/-- The second loop is in step `k`, and the first step has the number 1. -/
def InvC (L : Nat) (D : W) (z : W64) (h : Heap) : List W64 → Heap → Prop
  | [k, r, u, w], K => ∃ us, us.length = L ∧ D = same L us (power L z (1#64 <<< r.toNat).toNat) ∧
      r.toNat ≤ 5 ∧ 0 < k.toNat ∧ k.toNat ≤ 2^r.toNat ∧ Two h u w us (power L z (k.toNat - 1)) K
  | _, _ => False

/-- The third loop has compared `j` limbs. The register has `s*j`. -/
def InvD (L s : Nat) (D : W) (h : Heap) : List W64 → Heap → Prop
  | [i, d, u, w], K => ∃ us ws j, us.length = L ∧ ws.length = L ∧ D = same L us ws ∧
      i.toNat = s*j ∧ j < L ∧ d = differ us ws j ∧ Two h u w us ws K
  | _, _ => False

/-- The invariant at the offsets `a`, `b`, `c`, and at the last loop. -/
def Inv (L s a b c : Nat) (D : W) (z : W64) (h : Heap) (off : Nat) (vs : List W64) (K : Heap) :
    Prop :=
  cond (Nat.beq off a) (InvA L D z h vs K) <| cond (Nat.beq off b) (InvB L D z h vs K) <|
    cond (Nat.beq off c) (InvC L D z h vs K) (InvD L s D h vs K)

def left (a b c : Nat) (_ : List W64) (_ : Heap) (off : Nat) (vs : List W64) (_ : Heap) : Nat :=
  cond (Nat.beq off a) 2000 <| cond (Nat.beq off b) (1000 + (vs.headD 0#64).toNat) <|
    cond (Nat.beq off c) (564 - (vs.headD 0#64).toNat) (300 - (vs.headD 0#64).toNat)

section
variable {D : W} {z a r m k i d : W64}

theorem InvC.few (p : InvC L D z h [k, r, u, w] K) : r.toNat ≤ 5 ∧ k.toNat ≤ 32 := by
  obtain ⟨_, _, _, l, _, le, _⟩ := p
  exact ⟨l, Nat.le_trans le (Nat.pow_le_pow_right (n := 2) (by decide) l)⟩

theorem one_shl (h : r.toNat ≤ 5) : (1#64 <<< r.toNat).toNat = 2^r.toNat := by
  rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem InvA.none (p : InvA L D z h [n, a, r] K') (e : n = 0#64)
    (t : Two h u w (power L a 0) (power L z 0) K) : InvC L D z h [1#64, r, u, w] K := by
  obtain ⟨d, l, -, -⟩ := p
  subst e
  exact ⟨_, power_length .., d, l, by decide, Nat.two_pow_pos _, t⟩

theorem InvA.some (p : InvA L D z h [n, a, r] K') (e : 0 < n.toNat)
    (t : Two h u w (power L a 0) (power L z 0) K) : InvB L D z h [n, a, r, u, w] K :=
  ⟨n, p.1, p.2.1, p.2.2.1, e, Nat.le_refl _, by rw [Nat.sub_self]; exact t⟩

/-- A step of the first loop: the call, and then the way back or on. -/
theorem InvB.step (p : InvB L D z h [m, a, r, u, w] K) (e : n.toNat = L) :
    MulLimb.pre [u, n, a] K ∧ ∀ v K', MulLimb.post [u, n, a] K [v] K' →
      (m = 1#64 → InvC L D z h [1#64, r, u, w] K') ∧
      (m ≠ 1#64 → InvB L D z h [m - 1#64, a, r, u, w] K' ∧ (m - 1#64).toNat < m.toNat) := by
  obtain ⟨N, d, l, l', m0, le, t⟩ := p
  have ⟨p, q⟩ := t.mul_u e
  refine ⟨p, fun v K' po => ⟨fun o => ?_, fun o => ?_⟩⟩
  · subst o
    have t := q v K' po
    rw [show N.toNat - (1#64).toNat + 1 = N.toNat from Nat.sub_add_cancel le] at t
    exact ⟨_, power_length .., d, l, by decide, Nat.two_pow_pos _, t⟩
  · have ne : m.toNat ≠ 1 := fun e => o (BitVec.eq_of_toNat_eq e)
    have s : (m - 1#64).toNat = m.toNat - 1 := by
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]
      omega
    refine ⟨⟨N, d, l, l', by omega, by omega, ?_⟩, by omega⟩
    rw [s, show N.toNat - (m.toNat - 1) = N.toNat - m.toNat + 1 by omega]
    exact q v K' po

/-- A step of the second loop. -/
theorem InvC.step (p : InvC L D z h [k, r, u, w] K) (e : n.toNat = L) (L0 : 0 < L) :
    MulLimb.pre [w, n, z] K ∧ ∀ v K', MulLimb.post [w, n, z] K [v] K' →
      (k.toNat < 2^r.toNat → InvC L D z h [k + 1#64, r, u, w] K' ∧
        564 - (k + 1#64).toNat < 564 - k.toNat) ∧
      (∀ s, 2^r.toNat ≤ k.toNat → InvD L s D h [0#64, 0#64, u, w] K') := by
  obtain ⟨us, lu, d, l, k0, le, t⟩ := p
  have ⟨p, q⟩ := t.mul_w e
  have b : 2^r.toNat ≤ 2^5 := Nat.pow_le_pow_right (by decide) l
  refine ⟨p, fun v K' po => ?_⟩
  have t := q v K' po
  rw [Nat.sub_add_cancel k0] at t
  refine ⟨fun lt => ?_, fun s ge => ?_⟩
  · have s : (k + 1#64).toNat = k.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]
      omega
    refine ⟨⟨us, lu, d, l, by omega, by omega, ?_⟩, by omega⟩
    rw [s]
    exact t
  · rw [Nat.le_antisymm le ge, ← one_shl l] at t
    exact ⟨us, _, 0, lu, power_length .., d, rfl, L0, rfl, t⟩

/-- A step of the third loop: the two loads, and then the way back or to the end. -/
theorem InvD.step {s : Nat} (p : InvD L s D h [i, d, u, w] K) : ∃ j, i.toNat = s*j ∧ j < L ∧
    u.toNat + 8*j < 2^64 ∧ w.toNat + 8*j < 2^64 ∧
    allowed K.rd (u.toNat + 8*j) 8 = true ∧ allowed K.rd (w.toNat + 8*j) 8 = true ∧
    (∀ i' : W64, i'.toNat = s*(j+1) → j + 1 < L →
      InvD L s D h [i', d ||| (BitVec.ofNat 64 (K.mem.read (u.toNat + 8*j) 8) ^^^
        BitVec.ofNat 64 (K.mem.read (w.toNat + 8*j) 8)), u, w] K) ∧
    (j + 1 = L → D = bit (d ||| (BitVec.ofNat 64 (K.mem.read (u.toNat + 8*j) 8) ^^^
      BitVec.ofNat 64 (K.mem.read (w.toNat + 8*j) 8)) == 0#64)) ∧
    Free.pre [u] K ∧ ∀ K1, Free.post [u] K [] K1 →
      Free.pre [w] K1 ∧ ∀ K2, Free.post [w] K1 [] K2 → K2 = h := by
  obtain ⟨us, ws, j, lu, lw, e, hi, lt, rfl, t⟩ := p
  have a := t.on.part 0 rfl (Nat.le_refl _) true
  have b := t.on.part 1 rfl (Nat.le_refl _) true
  dsimp only at a b
  rw [lu] at a
  rw [lw] at b
  have ⟨ru, eu⟩ := t.on.read 0 rfl (j := j) (by rw [lu]; exact lt)
  have ⟨rw, ew⟩ := t.on.read 1 rfl (j := j) (by rw [lw]; exact lt)
  dsimp only at ru eu rw ew
  refine ⟨j, ?_⟩
  rw [eu, ew]
  refine ⟨hi, lt, Limb.limit a lt, Limb.limit b lt, ru, rw, fun i' hi' lt' => ?_, fun z => ?_,
    t.free⟩
  · exact ⟨us, ws, j+1, lu, lw, e, hi', lt', rfl, t⟩
  · subst z
    exact e

end
end

/-! ### The tests at the ends of the loops -/

section
variable {a b k r : W64}

theorem eq_no : (Bi.eq.eval a b == 0#64) = !(a == b) := by
  show ((cond (a == b) 1#64 0#64 : W64) == 0#64) = _
  cases a == b <;> rfl

theorem eq_flip : (Bi.xor.eval (Bi.eq.eval a b) 1#64 == 0#64) = (a == b) := by
  show ((cond (a == b) 1#64 0#64 ^^^ 1#64 : W64) == 0#64) = _
  cases a == b <;> rfl

theorem eq_eq : (Bi.eq.eval (Bi.eq.eval a b) 0#64 == 0#64) = (a == b) := by
  show ((cond ((cond (a == b) 1#64 0#64 : W64) == 0#64) 1#64 0#64 : W64) == 0#64) = _
  cases a == b <;> rfl

theorem less_one (m : W64) : m + 18446744073709551615#64 = m - 1#64 := by
  rw [BitVec.sub_eq_add_neg]; rfl

theorem last_step {m : W64} : (m - 1#64 == 0#64) = (m == 1#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by rw [← BitVec.sub_add_cancel m 1#64, h]; rfl, fun h => by rw [h]; rfl⟩

/-- `k >> r` is zero below `2^r`. -/
theorem shifted_arm (l : r.toNat ≤ 5) :
    (Bi.eq.eval (Bi.shr.eval k r) 0#64 == 0#64) = decide (2^r.toNat ≤ k.toNat) := by
  rw [eq_no, show Bi.shr.eval k r = k >>> (r.toNat % 64) from rfl, Bool.eq_iff_iff,
    Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff, ne_eq, ← BitVec.toNat_inj,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), ← Nat.not_lt]
  exact not_congr (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _))

/-- x86-64 has the amount from 32 bits. -/
theorem shifted_x86 (l : r.toNat ≤ 5) :
    (Bi.eq.eval (Bi.shr.eval k (Bi.and.eval ((Un.zext 32).eval r) 63#64)) 0#64 == 0#64) =
      decide (2^r.toNat ≤ k.toNat) := by
  rw [← shifted_arm l]
  congr 3
  apply BitVec.eq_of_toNat_eq
  show (((r.setWidth 32).setWidth 64) &&& 63#64 : W64).toNat = _
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    show (63#64).toNat = 2^6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The third loop counts to `n` in steps of `t`. -/
theorem up_to {t n : Nat} (ht : t < 2^32) (hn : n < 2^32) (l : k.toNat < 2^32) :
    (k + BitVec.ofNat 64 t).toNat = k.toNat + t ∧
      (k + BitVec.ofNat 64 t = BitVec.ofNat 64 n ↔ k.toNat + t = n) := by
  have e : (k + BitVec.ofNat 64 t).toNat = k.toNat + t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨e, ?_⟩
  rw [← BitVec.toNat_inj, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega)]

theorem add_at {p i : W64} {t : Nat} (h : i.toNat = 8*t) (l : p.toNat + 8*t < 2^64) :
    (Bi.add.eval p i).toNat = p.toNat + 8*t := by
  show (p + i).toNat = _
  rw [BitVec.toNat_add, h, Nat.mod_eq_of_lt l]

end

theorem branch_not {b : Bool} {G H : Prop} : (if* !b then G else H) = (if* b then H else G) := by
  cases b
  · exact propext ⟨fun h => ⟨nofun, fun _ => h.1 rfl⟩, fun h => ⟨fun _ => h.2 rfl, nofun⟩⟩
  · exact propext ⟨fun h => ⟨fun _ => h.2 rfl, nofun⟩, fun h => ⟨nofun, fun _ => h.1 rfl⟩⟩

/-! ### The result -/

/-- `sete` writes the low byte of a register, and the caller reads 32 bits after `movzx`. -/
theorem byte (b : Bool) (g : W64) :
    (Un.zext 8).eval (Bi.or.eval (Bi.and.eval g 18446744073709551360#64) (bit64 b)) =
      up (bit b) := by
  show ((((g &&& 18446744073709551360#64) ||| bit64 b : W64).setWidth 8).setWidth 64) = _
  have z : (18446744073709551360#64 : W64).setWidth 8 = 0#8 := by decide
  rw [BitVec.setWidth_or, BitVec.setWidth_and, z, BitVec.and_zero, BitVec.zero_or]
  cases b <;> rfl

/-- `cset` on AArch64. -/
theorem chosen (b : Bool) : Tr.sel.eval (Bi.eq.eval (bit64 b) 0#64) 0#64 1#64 = up (bit b) := by
  cases b <;> rfl

/-! ### From the pieces to the theorem -/

/-- The result of the source function for the words that the machine code gets. -/
def result (f : Sbinary → W → Sbinary → Sbinary → W) : List W64 → W
  | [xm, xe, i, ym, ye, zm, ze] => f ⟨xm, lo xe⟩ (lo i) ⟨ym, lo ye⟩ ⟨zm, lo ze⟩
  | _ => 0#32

section
variable {C : Cfg} {fuel : Nat} {c : Call} {H : Heads} {p : Prog} {S : List Piece}

theorem lifted_fit (l : Lifted C fuel c H p S) :
    (C.shape c && p.all (Exit.goes C H c)) = true :=
  Bool.and_eq_true_iff.2 ⟨(Bool.and_eq_true_iff.1 l.fine).1, l.goes⟩

theorem lifted_run (l : Lifted C fuel c H p S) : ∀ d ∈ H, run C fuel d.1 (d.2.state C) =
    progAt S d.1 ∧ (progAt S d.1).all (Exit.goes C H c) = true := by
  intro d m
  rw [← l.heads] at m
  obtain ⟨s, ms, rfl⟩ := List.mem_map.1 m
  dsimp only
  rw [progAt_mem l.once ms]
  exact l.steps.of_mem ms

/-- A piece that uses no heap, as one of a function with a heap. -/
theorem no_heap {B : W64} {X : HCtx} {f : Nat → List W64 → W64} {args : List W64}
    {J : Nat → List W64 → Prop} {I : Nat → List W64 → Heap → Prop} {h : Heap} {ρ : Defs}
    (m : ∀ off vs, J off vs → I off vs h) (g : p.wp X.toCtx (Meets C H B c f args J) ρ) :
    p.wpH X (MeetsH C H B c (fun vs h' => vs = outcomes c f args ∧ h' = h) I) h ρ :=
  Prog.wpH_mono (fun K _ _ q => (Meets.heap (K := h) (K' := K) q.2 q.1).imp fun off vs K' g => by
    obtain ⟨g, rfl⟩ := g
    exact m off vs g) (Prog.wp_heap g)

end

/-! ### The pieces

The programs of the four functions differ in names and in the form of the tests only. `tie_start`,
`tie_first` and `tie_second` prove the pieces before the third loop. `n` is the number of limbs,
`hs` says what the calls do, and `p` is the invariant. -/

/-- The values at a head. -/
macro "tie_head" w:ident : tactic => `(tactic| (
  unfold Prog.wpH
  refine MeetsH.head rfl rfl ?_
  unfold $w
  wp_ends
  wp_prune
  wp_inline))

macro "tie_start" n:num hs:ident p:ident a:ident z:ident w:ident : tactic => `(tactic| (
  refine Prog.heap1 $hs rfl [BitVec.ofNat 64 $n] rfl trivial fun u K1 p1 => ?_
  refine Prog.heap1 $hs rfl [BitVec.ofNat 64 $n] rfl trivial fun w K2 p2 => ?_
  rw [($p).2.2.2] at p1
  have t := Two.make (L := $n) rfl (by decide) p1 p2
  have ⟨a1, t⟩ := t.one_u (by decide) $a
  refine Prog.put_at _ 1#64 rfl rfl a1 ?_
  have ⟨a2, t⟩ := t.one_w (by decide) $z
  refine Prog.put_at _ 1#64 rfl rfl a2 ?_
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    tie_head $w
  · exact ⟨($p).none (Limb.zero_iff.1 b) t, (by decide : 564 - 1 < 2000)⟩
  · exact ⟨($p).some (Limb.zero_not.1 b) t,
      Nat.add_lt_add_left (Nat.lt_of_le_of_lt ($p).2.2.1 (by decide : 34 < 1000)) 1000⟩))

macro "tie_first" n:num hs:ident p:ident u:ident a:ident w:ident : tactic => `(tactic| (
  have ⟨p1, p⟩ := ($p).step (n := BitVec.ofNat 64 $n) rfl
  refine Prog.heap1 $hs rfl [$u, BitVec.ofNat 64 $n, $a] rfl p1 fun v K1 q1 => ?_
  have ⟨p2, p3⟩ := p v K1 q1
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    tie_head $w
    simp only [eq_flip, eq_eq, less_one, last_step, beq_eq_false_iff_ne, beq_iff_eq] at b
  · rw [less_one]
    exact ⟨(p3 b).1, Nat.add_lt_add_left (p3 b).2 1000⟩
  · exact ⟨p2 b, Nat.lt_of_lt_of_le (by decide : 564 - 1 < 1000) (Nat.le_add_right ..)⟩))

macro "tie_second" n:num s:num hs:ident p:ident u:ident z:ident w:ident : tactic => `(tactic| (
  have ⟨few, small⟩ := ($p).few
  have ⟨p1, p⟩ := ($p).step (n := BitVec.ofNat 64 $n) rfl (by decide)
  refine Prog.heap1 $hs rfl [$u, BitVec.ofNat 64 $n, $z] rfl p1 fun v K1 q1 => ?_
  have ⟨p2, p3⟩ := p v K1 q1
  repeat wp_step
  wp_branch
  all_goals
    rename_i b
    tie_head $w
    simp only [shifted_x86 few, shifted_arm few, decide_eq_true_iff, decide_eq_false_iff_not,
      Nat.not_le] at b
  · exact p2 b
  · exact ⟨p3 $s b, Nat.lt_sub_of_add_lt
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left small 300) (by decide : 300 + 32 < 564))⟩))

end AsIf.Machine.Math64.PowTie
