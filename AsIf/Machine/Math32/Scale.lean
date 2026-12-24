import AsIf.Machine.Math32.Contracts
import AsIf.Machine.Math32.Word

/-!
`asif_mc_scale_df_pow2` is called with floats that may be a NaN. The proof about its code needs the
bits of its arguments. All NaNs give the same result, so the function keeps its contract if an
argument is only known to be a NaN (`scale_of_half`).
-/

namespace AsIf.Machine

open AsIf.MathCore Sym

/-- Two lists of arguments that the tags do not distinguish. -/
def Likes : List (Nat × Tag) → List W64 → List W64 → Prop
  | [], [], [] => True
  | (_, t)::ts, a::l, b::m => t.Same a b ∧ Likes ts l m
  | _, _, _ => False

theorem args_self (s : State) : ∀ ts : List (Nat × Tag), Args s ts (ts.map fun q => s.reg q.1)
  | [] => trivial
  | (r, t)::ts => ⟨by cases t <;> first | exact rfl | exact .inl rfl, args_self s ts⟩

theorem Args.likes {s : State} : ∀ {ts us : List (Nat × Tag)} {l : List W64},
    us.map (·.1) = ts.map (·.1) → Args s us l → Likes us (ts.map fun q => s.reg q.1) l
  | [], [], [], _, _ => trivial
  | (r, t)::ts, (r', t')::us, a::l, e, h => by
    injection e with e1 e2
    have e1 : r' = r := e1
    subst e1
    exact ⟨h.1, Args.likes e2 h.2⟩
  | [], [], _::_, _, h => h.elim
  | [], _::_, _, e, _ => nomatch e
  | _::_, [], _, e, _ => nomatch e
  | _::_, _::_, [], _, h => h.elim

/-- A function that gives the same results for arguments that the tags `us` do not distinguish keeps
its contract with these tags. -/
theorem Implements.weaken {A : Abi} {P : List Chunk} {E : Env} {Ab : State → Prop} {entry : Nat}
    {c : Call} {pre : List W64 → Prop} {f : Nat → List W64 → W64} (us : List (Nat × Tag))
    (e : us.map (·.1) = c.args.map (·.1))
    (hf : ∀ l m, Likes us l m → pre m → pre l ∧ ∀ j, f j l = f j m)
    (h : Implements A P E Ab entry c pre f) :
    Implements A P E Ab entry { c with args := us } pre f := by
  intro s args pc r a p
  obtain ⟨p', q⟩ := hf _ _ (a.likes e) p
  refine (h s _ pc r (args_self s c.args) p').mono fun t g => ?_
  rcases g with g | ⟨g, v⟩
  · exact .inl g
  · have q : (fun j => f j (c.args.map fun q => s.reg q.1)) = fun j => f j args := funext q
    exact .inr ⟨⟨g.back, g.pc, g.sp, g.keep, g.mem, g.rd, g.wr, g.live, g.ctl⟩, q ▸ v⟩

namespace Math32

theorem fadd_nan {a b : W} (h : isNaN32 a = true ∨ isNaN32 b = true) :
    fadd a b = 0x7fc00000#32 := by
  have e : fadd a b = BitVec.ofNat 32 (Fused.write EFT.Lane.F .nearest 0x7fc00000 .nan) := by
    rw [fadd_eq]
    rcases h with h | h
    · rw [see32_nan h, nan_add]; rfl
    · rw [see32_nan h, add_nan]; rfl
  exact e.trans (by decide +kernel)

theorem scale_nan {v : DF} {k : W} (h : isNaN32 v.hi = true ∨ isNaN32 v.lo = true) :
    asif_mc_scale_df_pow2 v k = 0x7fc00000#32 := by
  have big (a : W) : isNaN32 a = true ↔ 0x7f800000 < (a &&& 0x7fffffff#32).toNat := by
    rw [BitVec.toNat_and]
    change decide (0x7f800000 < a.toNat % 2^31) = true ↔ _ < a.toNat &&& (2^31 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod, decide_eq_true_eq]
  have top (a : W) (h : 0x7f800000 < (a &&& 0x7fffffff#32).toNat) :
      ((a &&& 0x7fffffff#32) >>> 23 == 255#32) = true := by
    have : (a &&& 0x7fffffff#32).toNat < 2^31 := by
      rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change _ = 255
    omega
  have s := fadd_nan h
  rw [big, big] at h
  unfold asif_mc_scale_df_pow2
  dsimp only
  cases c : BitVec.ult (v.hi &&& 0x7fffffff#32) (v.lo &&& 0x7fffffff#32) with
  | true =>
    have c : (v.hi &&& 0x7fffffff#32).toNat < (v.lo &&& 0x7fffffff#32).toNat := of_decide_eq_true c
    rw [Bool.cond_true]
    dsimp only
    rw [top _ (by omega), Bool.cond_true, s]
  | false =>
    have c : ¬ (v.hi &&& 0x7fffffff#32).toNat < (v.lo &&& 0x7fffffff#32).toNat :=
      of_decide_eq_false c
    rw [Bool.cond_false]
    dsimp only
    rw [top _ (by omega), Bool.cond_true, s]

/-- `asif_mc_up64 w`, which is `w * 2^64`, for `w` below the normal numbers. -/
def small64 (w : W) : W :=
  (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23 ||| w &&& 0x80000000#32) |||
    w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32

theorem small64_def (w : W) : (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23 |||
    w &&& 0x80000000#32) ||| w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32 =
      small64 w := rfl

theorem small64_parts (w : W) : ∃ t c f : Nat, t ≤ 1 ∧ c ≤ 31 ∧ f < 2^23 ∧
    (w &&& 0x80000000#32).toNat = 2^31 * t ∧ (clz (w &&& 0x7fffffff#32)).toNat = c ∧
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32).toNat = f ∧
    (small64 w).toNat = 2^31 * t + 2^23 * (73 - c) + f := by
  have hc := Word32.clz_31 (w &&& 0x7fffffff#32)
  rw [Word32.within_iff] at hc
  have hs : (w &&& 0x80000000#32).toNat = 2^31 * (w.toNat / 2^31) := by
    rw [← Word32.sign_top, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    have := w.isLt
    omega
  have hf : (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32).toNat < 2^23 := by
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have ht : w.toNat / 2^31 ≤ 1 := by have := w.isLt; omega
  refine ⟨w.toNat / 2^31, _, _, ht, hc.2, hf, hs, rfl, rfl, ?_⟩
  unfold small64
  generalize (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) = f at *
  generalize clz (w &&& 0x7fffffff#32) = c at *
  have e : (0x24800000#32 - c <<< 23).toNat = 2^23 * (73 - c.toNat) := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (0x24800000#32).toNat =
      73 * 2^23 from rfl]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_or, hs, e, Nat.or_comm (2^23 * _),
    ← Nat.two_pow_add_eq_or_of_lt (by omega),
    show 2^31 * (w.toNat / 2^31) + 2^23 * (73 - c.toNat) =
      2^23 * (2^8 * (w.toNat / 2^31) + (73 - c.toNat)) by omega,
    ← Nat.two_pow_add_eq_or_of_lt hf]

theorem or_orders (a b c : W) : a ||| c ||| b = a ||| b ||| c ∧ b ||| a ||| c = a ||| b ||| c ∧
    b ||| c ||| a = a ||| b ||| c ∧ c ||| a ||| b = a ||| b ||| c ∧
    c ||| b ||| a = a ||| b ||| c := by
  have r (x y z : W) : x ||| y ||| z = x ||| z ||| y := by
    rw [BitVec.or_assoc, BitVec.or_comm y z, ← BitVec.or_assoc]
  refine ⟨r .., by rw [BitVec.or_comm b a], ?_, ?_, ?_⟩
  · rw [r, BitVec.or_comm b a]
  · rw [BitVec.or_comm c a, r]
  · rw [r, BitVec.or_comm c a, r]

/-- `small64 w` as the definition has it, in each order of the three parts. -/
theorem small64_ors (w : W) :
    (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) ||| (w &&& 0x80000000#32) |||
      (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) = small64 w ∧
    (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) |||
      (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) |||
      (w &&& 0x80000000#32) = small64 w ∧
    (w &&& 0x80000000#32) ||| (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) |||
      (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) = small64 w ∧
    (w &&& 0x80000000#32) ||| (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) |||
      (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) = small64 w ∧
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) |||
      (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) |||
      (w &&& 0x80000000#32) = small64 w ∧
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) ||| (w &&& 0x80000000#32) |||
      (0x24800000#32 - clz (w &&& 0x7fffffff#32) <<< 23) = small64 w :=
  ⟨rfl, or_orders ..⟩

/-- The sum that both compilers use. -/
theorem small64_sum (w : W) : (w &&& 0x80000000#32) - clz (w &&& 0x7fffffff#32) <<< 23 +
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) + 0x24800000#32 =
    small64 w := by
  obtain ⟨t, c, f, ht, hc, hf, e1, e2, e3, e⟩ := small64_parts w
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, e1, e2, e3, show (0x24800000#32).toNat = 73 * 2^23 from rfl]
  omega

/-- A multiple of `2^23` has no low bits. -/
theorem high_only {x : W} {y : Nat} (h : x.toNat = 2^23 * y) : x &&& 0xff800000#32 = x := by
  have e : x = BitVec.ofNat 32 y <<< 23 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, h]
    have := x.isLt
    omega
  rw [e, show 0xff800000#32 = BitVec.allOnes 32 <<< 23 by decide, ← BitVec.shiftLeft_and_distrib,
    BitVec.and_allOnes]

theorem high_sum {s c : W} {t : Nat} (hc : c.toNat ≤ 31) (hs : s.toNat = 2^31 * t) :
    (s - c <<< 23) &&& 0xff800000#32 = s - c <<< 23 := by
  refine high_only (y := (512 - c.toNat + 256 * t) % 512) ?_
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hs]
  omega

/-- `small64 w` as the code has it, in both orders, also with a mask on the high part. -/
theorem small64_sums (w : W) :
    ((w &&& 0x80000000#32) - clz (w &&& 0x7fffffff#32) <<< 23) +
      (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) + 0x24800000#32 =
        small64 w ∧
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) +
      ((w &&& 0x80000000#32) - clz (w &&& 0x7fffffff#32) <<< 23) + 0x24800000#32 =
        small64 w ∧
    ((w &&& 0x80000000#32) - clz (w &&& 0x7fffffff#32) <<< 23 &&& 0xff800000#32) +
      (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) + 0x24800000#32 =
        small64 w ∧
    (w <<< (clz (w &&& 0x7fffffff#32) - 8#32).toNat &&& 0x7fffff#32) +
      ((w &&& 0x80000000#32) - clz (w &&& 0x7fffffff#32) <<< 23 &&& 0xff800000#32) +
        0x24800000#32 = small64 w := by
  have a := small64_sum w
  have b := a
  rw [BitVec.add_comm (_ - _)] at b
  obtain ⟨t, c, f, ht, hc, hf, e1, e2, e3, e⟩ := small64_parts w
  rw [high_sum (e2 ▸ hc) e1]
  exact ⟨a, b, a, b⟩

theorem small64_is (w : W) :
    Span.Is (small64 w) [(0x15000000, 0x24ffffff), (0x95000000, 0xa4ffffff)] := by
  obtain ⟨t, c, f, ht, hc, hf, _, _, _, e⟩ := small64_parts w
  unfold Span.Is Span.mem Span.mem Span.mem
  rw [Bool.or_false, Bool.or_eq_true, Span.within_iff, Span.within_iff, e]
  omega

/-- The floats with the largest exponent, and all other words. -/
theorem near_top (x : W) : Span.Is x [(2130706432, 2139095039), (4278190080, 4286578687)] ∨
    Span.Is x [(0, 2130706431), (2139095040, 4278190079), (4286578688, 4294967295)] := by
  unfold Span.Is Span.mem Span.mem Span.mem Span.mem
  simp only [Bool.or_false, Bool.or_eq_true, Span.within_iff]
  have := x.isLt
  omega

theorem sub_minus (x : W) : x - 0xffffffff#32 = x + 1#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  change (4294967296 - 4294967295 + x.toNat) % 4294967296 = (x.toNat + 1) % 4294967296
  omega

/-- The three orders of two words. -/
theorem two_words (a b : W) :
    (BitVec.ult a b = true ∧ BitVec.ult b a = false ∧ (a == b) = false ∧ (b == a) = false) ∨
    (BitVec.ult a b = false ∧ BitVec.ult b a = false ∧ (a == b) = true ∧ (b == a) = true) ∨
    (BitVec.ult a b = false ∧ BitVec.ult b a = true ∧ (a == b) = false ∧ (b == a) = false) := by
  have q (a b : W) : (a == b) = decide (a.toNat = b.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]; exact BitVec.toNat_inj.symm
  simp only [q, BitVec.ult, decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- The result for floats that are equal or both a NaN. -/
theorem scale_same {a b k a' b' k' : W64} (ha : Tag.s.Same a a') (hb : Tag.s.Same b b')
    (hk : Tag.half.Same k k') : asif_mc_scale_df_pow2 ⟨lo a, lo b⟩ (lo k) =
      asif_mc_scale_df_pow2 ⟨lo a', lo b'⟩ (lo k') := by
  have hk : lo k = lo k' := hk
  rcases ha with ha | ⟨n, n'⟩
  · rcases hb with hb | ⟨n, n'⟩
    · rw [ha, hb, hk]
    · rw [scale_nan (.inr n), scale_nan (.inr n')]
  · rw [scale_nan (.inl n), scale_nan (.inl n')]

theorem scale_value (c : Call) (a b k : W64) : (C.asif_mc_scale_df_pow2 c).f 0 [a, b, k] =
    up (asif_mc_scale_df_pow2 ⟨lo a, lo b⟩ (lo k)) := by
  unfold C.asif_mc_scale_df_pow2; rfl

theorem scale_rest (c : Call) (l : List W64) (n : Nat) :
    (C.asif_mc_scale_df_pow2 c).f (n+1) l = 0#64 := by
  unfold C.asif_mc_scale_df_pow2
  dsimp only
  split
  · next h => cases h
  · rfl

theorem scale_likes {c : Call} {r0 r1 r2 : Nat} (l m : List W64)
    (h : Likes [(r0, .s), (r1, .s), (r2, .half)] l m) (p : (C.asif_mc_scale_df_pow2 c).pre m) :
    (C.asif_mc_scale_df_pow2 c).pre l ∧
      ∀ j, (C.asif_mc_scale_df_pow2 c).f j l = (C.asif_mc_scale_df_pow2 c).f j m := by
  obtain ⟨a, b, k, a', b', k', rfl, rfl, ha, hb, hk⟩ : ∃ a b k a' b' k', l = [a, b, k] ∧
      m = [a', b', k'] ∧ Tag.s.Same a a' ∧ Tag.s.Same b b' ∧ Tag.half.Same k k' := by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨k, _ | ⟨_, _⟩⟩⟩⟩ <;>
      rcases m with _ | ⟨a', _ | ⟨b', _ | ⟨k', _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [Likes, and_false, and_true] at h
    exact ⟨a, b, k, a', b', k', rfl, rfl, h⟩
  refine ⟨p, fun j => ?_⟩
  match j with
  | 0 => rw [scale_value, scale_value, scale_same ha hb hk]
  | _+1 => rw [scale_rest, scale_rest]

theorem scale_x64 {E : Env} {Ab : State → Prop}
    (h : X64.Fn32 E Ab (C.asif_mc_scale_df_pow2 X86.Calls32.asif_mc_scale_df_pow2)) :
    X64.Fn32 E Ab (C.asif_mc_scale_df_pow2 scaleCallX64) :=
  h.weaken [(16, .s), (20, .s), (7, .half)] rfl scale_likes

theorem scale_a64 {E : Env} {Ab : State → Prop}
    (h : A64.Fn32 E Ab (C.asif_mc_scale_df_pow2 AArch64.Calls32.asif_mc_scale_df_pow2)) :
    A64.Fn32 E Ab (C.asif_mc_scale_df_pow2 scaleCallA64) :=
  h.weaken [(32, .s), (34, .s), (0, .half)] rfl scale_likes

end Math32

end AsIf.Machine
