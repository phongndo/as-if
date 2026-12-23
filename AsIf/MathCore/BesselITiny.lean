import AsIf.MathCore.Scale
import AsIf.MathCore.Coshm1Low
import AsIf.MathCore.BesselITable

/-!
`asif_mc_scale_df_pow2` for a high word below the range of `scale_spec` and a low word that does not matter: the
exponent moves, and nothing is rounded.
-/

namespace AsIf.BesselI
open MathCore EFT EFT.Lane Alg Grid
open Coshm1 (absorb round_absorb)

set_option exponentiation.threshold 500
set_option maxRecDepth 10000

/-- The last steps for a normal result: the exponent `e-d` and the fraction of `h`. -/
theorem finish_normal {h l e : W} {d : Nat} (pos : h.toNat < 2^31) (d1 : d < 2) (e1 : d < e.toNat) (e2 : e.toNat < 151) :
    (finish h l e (-(BitVec.ofNat 32 d))).toNat = (e.toNat-d)*2^23 + h.toNat % 2^23 := by
  have t : ∀ n < 151, ∀ d < 2, d < n → BitVec.sle (255#32 - BitVec.ofNat 32 n) (-(BitVec.ofNat 32 d)) = false ∧
      BitVec.sle (-(BitVec.ofNat 32 d)) ((-24#32) - BitVec.ofNat 32 n) = false ∧
      BitVec.slt 0#32 (BitVec.ofNat 32 n + -(BitVec.ofNat 32 d)) = true ∧
      ((BitVec.ofNat 32 n + -(BitVec.ofNat 32 d)) <<< 23).toNat = (n-d)*2^23 := by decide +kernel
  have en : BitVec.ofNat 32 e.toNat = e := by apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt e.isLt]
  obtain ⟨c1, c2, c3, c4⟩ := t e.toNat e2 d d1 e1
  rw [en] at c1 c2 c3 c4
  have s0 : h &&& 0x80000000#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [sign_eq, Nat.div_eq_of_lt pos]; rfl
  unfold finish
  dsimp only
  rw [c1, cond_f, c2, cond_f, c3, cond_t, s0, BitVec.zero_or, or_eq_add (k := 23) (by rw [frac_eq]; omega) (by rw [c4]; omega),
    c4, frac_eq]

theorem val_scaled {a b : W} (s : a.toNat/2^31 = b.toNat/2^31)
    (m : value F.n (b.toNat % 2^31) = 2^64*value F.n (a.toNat % 2^31)) : val b = 2^64*val a := by
  have ca := val_code a
  have cb := val_code b
  rw [← ca.1, ← cb.1] at m
  rcases Nat.lt_or_ge a.toNat (2^31) with h | h
  · have := ca.2.1 h; have := cb.2.1 (by omega); omega
  · have := ca.2.2 h; have := cb.2.2 (by omega); omega

theorem up64_normal {w : W} (lo : 2^23 ≤ w.toNat % 2^31) (hi : w.toNat % 2^31 < 150*2^23) :
    (asif_mc_up64 w).toNat = w.toNat + 64*2^23 ∧ val (asif_mc_up64 w) = 2^64*val w := by
  have m := mag_eq w
  have lt := w.isLt
  have e : asif_mc_up64 w = w + (64#32 <<< 23) := by
    unfold asif_mc_up64
    dsimp only
    rw [show ((w &&& 0x7fffffff#32) == 0#32) = false by
        rw [beq_eq_false_iff_ne]; intro z; rw [z] at m; have : (0#32 : W).toNat = 0 := rfl; omega, cond_f,
      show BitVec.ule 0x800000#32 (w &&& 0x7fffffff#32) = true by
        rw [BitVec.ule, decide_eq_true_eq, m]; exact lo, cond_t]
  have n : (asif_mc_up64 w).toNat = w.toNat + 64*2^23 := by
    rw [e, BitVec.toNat_add, show (64#32 <<< 23 : W).toNat = 64*2^23 by decide, Nat.mod_eq_of_lt (by omega)]
  refine ⟨n, val_scaled (by omega) ?_⟩
  rw [n, show (w.toNat + 64*2^23) % 2^31 = w.toNat % 2^31 + 64*2^23 by omega]
  generalize w.toNat % 2^31 = c at *
  rw [value_fields (by omega), value_fields lo, show (c + 64*2^23) % 2^23 = c % 2^23 by omega,
    show (c + 64*2^23)/2^23 - 1 = 64 + (c/2^23 - 1) by omega, Nat.pow_add]
  exact Nat.mul_left_comm _ _ _

/-- The factor `2^64` is exact, also for subnormal numbers. -/
theorem up64_spec {w : W} (hi : w.toNat % 2^31 < 150*2^23) : finite (asif_mc_up64 w) ∧ val (asif_mc_up64 w) = 2^64*val w := by
  have m := mag_eq w
  have lt := w.isLt
  have small {b : W} (h : b.toNat % 2^31 < 214*2^23) : finite b := by
    unfold finite; rw [F_sign, F_inf]; omega
  rcases Nat.lt_or_ge (w.toNat % 2^31) (2^23) with c | c
  rotate_left
  · obtain ⟨n, v⟩ := up64_normal c hi
    exact ⟨small (by rw [n]; omega), v⟩
  by_cases z : w.toNat % 2^31 = 0
  · have e : asif_mc_up64 w = w := by
      unfold asif_mc_up64
      dsimp only
      rw [show w &&& 0x7fffffff#32 = 0#32 from BitVec.eq_of_toNat_eq (by rw [m, z]; rfl)]
      rfl
    have v := (val_code w).1
    rw [z, value_low (by decide)] at v
    exact ⟨by rw [e]; exact small (by omega), by rw [e]; omega⟩
  -- A subnormal number is shifted.
  have L := Nat.log2_self_le z
  have U := Nat.lt_log2_self (n := w.toNat % 2^31)
  have L22 : (w.toNat % 2^31).log2 ≤ 22 := Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (by omega))
  have lz : (clz (w &&& 0x7fffffff#32) - 8#32).toNat = 23 - (w.toNat % 2^31).log2 := by
    rw [BitVec.toNat_sub, clz_eq, m, show (8#32 : W).toNat = 8 from rfl]; omega
  have lw : clz (w &&& 0x7fffffff#32) - 8#32 = BitVec.ofNat 32 (23 - (w.toNat % 2^31).log2) := by
    apply BitVec.eq_of_toNat_eq; rw [lz, toNat_small (by omega)]
  have t : ∀ l < 23, ((65#32 - BitVec.ofNat 32 (23-l)) <<< 23 : W).toNat = (42+l)*2^23 := by decide +kernel
  have t := t (w.toNat % 2^31).log2 (by omega)
  have f : (((w &&& 0x7fffffff#32) <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat) &&& 0x7fffff#32).toNat =
      (w.toNat % 2^31)*2^(23 - (w.toNat % 2^31).log2) % 2^23 := by
    rw [frac_eq, BitVec.toNat_shiftLeft, lz, Nat.shiftLeft_eq, m]; omega
  have e : asif_mc_up64 w = ((w &&& 0x80000000#32) ||| ((65#32 - (clz (w &&& 0x7fffffff#32) - 8#32)) <<< 23)) |||
      (((w &&& 0x7fffffff#32) <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat) &&& 0x7fffff#32) := by
    unfold asif_mc_up64
    dsimp only
    rw [show ((w &&& 0x7fffffff#32) == 0#32) = false by
        rw [beq_eq_false_iff_ne]; intro y; rw [y] at m; exact z m.symm, cond_f,
      show BitVec.ule 0x800000#32 (w &&& 0x7fffffff#32) = false by
        rw [BitVec.ule, decide_eq_false_iff_not, m]; change ¬ 2^23 ≤ _; omega, cond_f]
  have s := sign_eq w
  have n : (asif_mc_up64 w).toNat = w.toNat/2^31*2^31 + (42 + (w.toNat % 2^31).log2)*2^23 +
      (w.toNat % 2^31)*2^(23 - (w.toNat % 2^31).log2) % 2^23 := by
    have r : ((w &&& 0x80000000#32) ||| ((65#32 - (clz (w &&& 0x7fffffff#32) - 8#32)) <<< 23)).toNat =
        w.toNat/2^31*2^31 + (42 + (w.toNat % 2^31).log2)*2^23 := by
      rw [or_eq_add (k := 31) (by rw [lw, t]; omega) (by rw [s]; omega), s, lw, t]
    rw [e, or_eq_add (k := 23) (by rw [f]; omega) (by rw [r]; omega), r, f]
  clear f lz lw t e s
  have value_w := value_low (c := w.toNat % 2^31) (by omega)
  have sign0 : w.toNat/2^31 < 2 := by omega
  generalize hq : w.toNat/2^31 = q at *
  generalize hr : w.toNat % 2^31 = r at *
  generalize r.log2 = l at *
  have p : 2^l*2^(23-l) = 2^23 := by rw [← Nat.pow_add]; congr 1; omega
  have p' : 2^(l+1)*2^(23-l) = 2^24 := by rw [← Nat.pow_add]; congr 1; omega
  have a := Nat.mul_le_mul_right (2^(23-l)) L
  have b := Nat.mul_lt_mul_of_pos_right U (Nat.pow_pos (n := 23-l) (show 0 < 2 by decide))
  rw [p] at a
  rw [p'] at b
  have pw : 2^(23-l)*2^(41+l) = 2^64 := by rw [← Nat.pow_add]; congr 1; omega
  generalize hy : r*2^(23-l) = y at *
  have lo : (asif_mc_up64 w).toNat % 2^31 = (42+l)*2^23 + (y - 2^23) := by omega
  refine ⟨small (by omega), val_scaled (by omega) ?_⟩
  rw [lo, hr, value_w, value_fields (by omega), show ((42+l)*2^23 + (y-2^23)) % 2^23 = y - 2^23 by omega,
    show ((42+l)*2^23 + (y-2^23))/2^23 - 1 = 41+l by omega, show 2^23 + (y-2^23) = y by omega, ← hy, Nat.mul_assoc, pw, Nat.mul_comm]

attribute [local irreducible] asif_mc_up64

theorem shift_sub {d e f c N : Nat} (x : d < e) (y : e*N + f = c) : (e-d)*N + f = c - d*N := by
  have := Nat.mul_le_mul_right N (Nat.le_of_lt x)
  rw [Nat.sub_mul]; omega

/-- **The scaling by 1 or 1/2 is exact** for a positive normal `h` with a normal result, if `l` is below `2^-26` of `h`. -/
theorem scale_near {h l : W} {d : Nat} (fh : finite h) (fl : finite l) (d1 : d < 2) (lo : (d+1)*2^23 ≤ h.toNat)
    (hi : h.toNat < 150*2^23) (small : 2^26*(val l).natAbs < (val h).natAbs) :
    (asif_mc_scale_df_pow2 ⟨h, l⟩ (-(BitVec.ofNat 32 d))).toNat = h.toNat - d*2^23 := by
  have pos : h.toNat < 2^31 := by omega
  have hm : h.toNat % 2^31 = h.toNat := Nat.mod_eq_of_lt pos
  have n := fast2sum_id fh fl (absorb fh fl small)
  have ll : l.toNat % 2^31 ≤ h.toNat := by
    have : (val l).natAbs ≤ (val h).natAbs := by omega
    rwa [(val_code l).1, (val_code h).1, value_le, hm] at this
  have he : ((h &&& 0x7fffffff#32) >>> 23).toNat = h.toNat/2^23 := by
    rw [BitVec.toNat_ushiftRight, mag_eq, Nat.shiftRight_eq_div_pow, hm]
  have ne {a : Nat} (ha : a < 2^32) (c : h.toNat/2^23 ≠ a) : ((h &&& 0x7fffffff#32) >>> 23 == BitVec.ofNat 32 a) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    rw [e, toNat_small ha] at he
    exact c he.symm
  have order : BitVec.ult (h &&& 0x7fffffff#32) (l &&& 0x7fffffff#32) = false := by
    unfold BitVec.ult; rw [mag_eq, mag_eq, hm]; exact decide_eq_false (by omega)
  have hz {b : W} (c : b.toNat % 2^31 ≠ 0) : ((b &&& 0x7fffffff#32) == 0#32) = false := by
    rw [beq_eq_false_iff_ne]
    intro z
    have := congrArg BitVec.toNat z
    rw [mag_eq, show (0#32 : W).toNat = 0 from rfl] at this
    exact c this
  have slt : BitVec.slt ((h &&& 0x7fffffff#32) >>> 23) 50#32 = decide (h.toNat/2^23 < 50) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_of_lt (by omega), he,
      show (50#32 : W).toInt = 50 by decide, decide_eq_true_eq]
    omega
  have last {e : Nat} (x : d < e) (y : e*2^23 + h.toNat % 2^23 = h.toNat) : (e-d)*2^23 + h.toNat % 2^23 = h.toNat - d*2^23 := shift_sub x y
  rcases Nat.lt_or_ge h.toNat (50*2^23) with c | c
  · obtain ⟨un, uv⟩ := up64_normal (w := h) (by omega) (by omega)
    obtain ⟨uf, -⟩ := up64_spec (w := h) (by omega)
    obtain ⟨vf, vv⟩ := up64_spec (w := l) (by omega)
    have n' := fast2sum_id uf vf (absorb uf vf (by rw [uv, vv]; omega))
    have z' := hz (b := asif_mc_up64 h) (by omega)
    have e : asif_mc_scale_df_pow2 ⟨h, l⟩ (-(BitVec.ofNat 32 d)) = finish (asif_mc_up64 h) (asif_mc_up64 l)
        (((asif_mc_up64 h &&& 0x7fffffff#32) >>> 23) - 64#32) (-(BitVec.ofNat 32 d)) := by
      unfold asif_mc_scale_df_pow2
      simp only [order, cond_f, ne (a := 255) (by decide) (by omega), hz (b := h) (by omega), slt, decide_eq_true (show h.toNat/2^23 < 50 by omega),
        Bool.true_or, cond_t, n', z']
      unfold finish
      rfl
    have ue : (((asif_mc_up64 h &&& 0x7fffffff#32) >>> 23) - 64#32).toNat = h.toNat/2^23 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, mag_eq, Nat.shiftRight_eq_div_pow, un, show (64#32 : W).toNat = 64 from rfl]
      omega
    have low : d < h.toNat/2^23 := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> omega
    rw [e, finish_normal (by omega) d1 (by rw [ue]; exact low) (by omega), ue, un,
      show (h.toNat + 64*2^23) % 2^23 = h.toNat % 2^23 by omega]
    exact last low (by omega)
  · have low : d < h.toNat/2^23 := by omega
    rw [scale_eq n order (hz (by omega)) (ne (by decide) (by omega)) (ne (by decide) (by omega))
      (by rw [slt]; exact decide_eq_false (by omega)), finish_normal pos d1 (by rw [he]; exact low) (by omega), he]
    exact last low (by omega)

/-! ### Words that are known exactly -/

theorem word_inj {a b : W} (h : val a = val b) (n : val b ≠ 0) : a = b := by
  have ca := val_code a
  have cb := val_code b
  have m : a.toNat % 2^31 = b.toNat % 2^31 := value_inj (by rw [← ca.1, ← cb.1, h])
  have := a.isLt
  have := b.isLt
  apply BitVec.eq_of_toNat_eq
  rcases Nat.lt_or_ge a.toNat (2^31) with p | p <;> rcases Nat.lt_or_ge b.toNat (2^31) with q | q
  · omega
  · have := ca.2.1 p; have := cb.2.2 q; omega
  · have := ca.2.2 p; have := cb.2.1 q; omega
  · omega

/-- A normalized pair whose sum is very close to a word has this word on top. -/
theorem hi_eq {z : Int} {r : DF} {c : W} (p : Alg.Pair z r) (fc : finite c)
    (small : 2^26*(z - val c).natAbs < (val c).natAbs) : r.hi = c := by
  obtain ⟨m, s, e, m1, m2, -⟩ := mantissa fc
  have r1 := round_absorb (V := z.natAbs) (B := (z - val c).natAbs) ⟨m, s, e, m1, m2⟩ small (by omega)
  have b : c.toNat % 2^31 < F.inf := by have := fc; unfold finite at this; rwa [F_sign] at this
  have q : round F 1 (val c).natAbs = c.toNat % 2^31 := by
    rw [(val_code c).1]
    simpa using round_exact F (d := 1) (by decide) (Nat.le_of_lt b)
  have mag := p.near.mag
  rw [r1, q, ← (val_code c).1] at mag
  have s1 := p.near.pos
  have s2 := p.near.neg
  exact word_inj (by omega) (by omega)

theorem value_double {c : Nat} (h : 2^23 ≤ c) : value F.n (c+2^23) = 2*value F.n c := by
  rw [value_fields (by omega), value_fields h, show (c+2^23) % 2^23 = c % 2^23 by omega,
    show (c+2^23)/2^23 - 1 = (c/2^23 - 1) + 1 by omega, Nat.pow_add 2 (c/2^23 - 1) 1, Nat.pow_one,
    Nat.mul_comm (2^(c/2^23 - 1)) 2, Nat.mul_left_comm]

/-- Half of a normal number that stays normal. -/
theorem half_word {a : W} (lo : 2*2^23 ≤ a.toNat) (hi : a.toNat < 2^31) :
    (BitVec.ofNat 32 (a.toNat - 2^23)).toNat = a.toNat - 2^23 ∧ val a = 2*val (BitVec.ofNat 32 (a.toNat - 2^23)) := by
  have n : (BitVec.ofNat 32 (a.toNat - 2^23)).toNat = a.toNat - 2^23 := toNat_small (by omega)
  refine ⟨n, ?_⟩
  have ca := val_code a
  have ch := val_code (BitVec.ofNat 32 (a.toNat - 2^23))
  have v := value_double (c := a.toNat - 2^23) (by omega)
  rw [n] at ch
  rw [Nat.mod_eq_of_lt (by omega)] at ca ch
  rw [show a.toNat - 2^23 + 2^23 = a.toNat by omega] at v
  have := ca.2.1 hi
  have := ch.2.1 (by omega)
  omega

/-- A sum of a product and a word that is less than half of the smallest number gives a zero. -/
theorem fused_tiny {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c)
    (h : 2*(val a*val b + val c*(Product.scale F : Int)).natAbs < Product.scale F) :
    finite (fmaf a b c) ∧ val (fmaf a b c) = 0 := by
  have r := fused_result fa fb fc
  have z : round F (Product.scale F) (val a*val b + val c*(Product.scale F : Int)).natAbs = 0 := by
    refine round_eq_of_bracket F (Product.positive F) (by decide) (.inl rfl) ?_
    unfold Above
    rw [value_low (c := 0) (by decide), value_low (c := 0+1) (by decide), Nat.mul_zero, Nat.zero_add, Nat.mul_one]
    omega
  have fin := r.iff.mpr (by rw [z]; decide)
  have m := (r.spec fin).mag
  rw [z, value_low (by decide)] at m
  exact ⟨fin, by change val (fused a b c) = 0; omega⟩

/-- The table of `I_1 x/x` without its first entry. -/
theorem head_ok : ∃ c d l, U04 = c::d::l ∧ Erf.wordsOk c = true ∧ (val c.hi).natAbs ≤ 2^150 ∧ reachOk (d::l) 2 40 = true :=
  ⟨_, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

end AsIf.BesselI
