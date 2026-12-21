import AsIf.Optimizations.MeanRank

/-!
How many adjacent results can a consecutive interval of input words
produce after narrowing? Positive encodings, including the least
subnormal and the overflow neighbor, live on exact integer grids.
The ratio of significand widths is 2h and the ratio of subnormal
units is 2h times a power of two.
-/

namespace AsIf.Optimizations.CastWindow
open Grid Format IEEE754

variable {f g : Format} {i j h e d k a b : Nat}

private theorem spacing_limit (prec : f.n = 2*h*g.n) (unit : d = 2*h*2^e)
    (lt : value f.n i < d * value g.n (j+1)) :
    spacing f.n i ≤ 2^e * spacing g.n j := by
  rcases Nat.lt_or_ge i f.n with small | norm
  · rw [spacing, Nat.div_eq_of_lt small, Nat.zero_sub, Nat.pow_zero]
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (spacing_pos ..)
  have lo : f.n * spacing f.n i ≤ value f.n i :=
    Nat.mul_le_mul_right _ (Division.normal f.nt norm)
  have hi := Nat.mul_le_mul_right (spacing g.n j) (Division.mant_lt g.nt j)
  rw [Nat.succ_mul] at hi
  change value g.n j + spacing g.n j ≤ _ at hi
  rw [← step g.nt] at hi
  have cmp := Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le lt (Nat.mul_le_mul_left d hi))
  have scale : d * (2*g.n * spacing g.n j) = f.n * (2 * (2^e * spacing g.n j)) := by
    rw [unit,prec]
    simp only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm]
  rw [scale] at cmp
  have gap := Nat.lt_of_mul_lt_mul_left cmp
  unfold spacing at gap ⊢
  rw [← Nat.pow_add, ← Nat.pow_succ'] at gap
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_of_not_gt
  intro bad
  exact Nat.not_le.mpr gap (Nat.pow_le_pow_right (by decide) bad)

/-- Up to the next coarse grid point each fine step uses at most
1/(2h) of that coarse spacing. Includes the transition at a binade. -/
private theorem traverse (prec : f.n = 2*h*g.n) (unit : d = 2*h*2^e)
    (stop : value f.n i + k * (2^e * spacing g.n j) ≤ d * value g.n (j+1)) :
    value f.n (i+k) ≤ value f.n i + k * (2^e * spacing g.n j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at stop
    have hp := Nat.mul_pos (Nat.pow_pos (n := e) (by decide : 0 < 2)) (spacing_pos g.n j)
    have ih' := ih (by omega)
    have hs := spacing_limit (i := i+k) (j := j) prec unit (by omega)
    rw [← Nat.add_assoc, step f.nt, Nat.succ_mul]
    omega

private theorem half (unit : d = 2*h*2^e) (g : Format) (j : Nat) :
    d * value g.n (j+1) = d * value g.n j + 2 * (h * (2^e * spacing g.n j)) := by
  rw [step g.nt, Nat.mul_add, unit]
  simp only [Nat.mul_assoc]

/-- Over fewer than 2h rank steps the image contains at most two
consecutive words. No assumption that either input is normal. -/
theorem two (prec : f.n = 2*h*g.n) (unit : d = 2*h*2^e)
    (span : b < a+2*h) :
    round g d (value f.n b) ≤ round g d (value f.n a) + 1 := by
  have hn : 0 < h := by
    have ht := f.nt
    by_cases zero : h = 0
    · simp [zero] at prec
      omega
    omega
  have hd : 0 < d := by rw [unit]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  let j := round g d (value f.n a)
  apply Nat.le_of_not_gt
  intro bad
  have lt : j+1 < g.inf := Nat.lt_of_lt_of_le bad (round_correct g hd _).1
  have lo := ((round_correct g hd (value f.n b)).2 (j+1) lt).mp bad
  have hi := mt ((round_correct g hd (value f.n a)).2 j (by omega)).mpr
    (show ¬ j < round g d (value f.n a) by omega)
  unfold Above at lo hi
  have eq := half unit g j
  have eq' := half unit g (j+1)
  have first := traverse (i := a) (k := h) (j := j) prec unit (by omega)
  have end₁ : value f.n (a+h) ≤ d * value g.n (j+1) := by omega
  have pos := Nat.mul_pos (Nat.pow_pos (n := e) (by decide : 0 < 2)) (spacing_pos g.n (j+1))
  have delta := Nat.mul_lt_mul_of_pos_right (show h - 1 < h by omega) pos
  have second := traverse (i := a+h) (k := h-1) (j := j+1) prec unit (by omega)
  have bound : value f.n b ≤ value f.n (a+h+(h-1)) := monotone f.nt (by omega)
  omega

set_option exponentiation.threshold 2048 in
/-- Positive magnitude narrowing, including +∞. For infinity the
virtual successor of the last finite binary64 number exceeds the
corresponding binary32 successor after conversion to common units. -/
theorem cast_eq (ha : a ≤ binary64.inf) :
    f64ToF32Mode .rn a = round binary32 (2^925) (value binary64.n a) := by
  have hd : 0 < 2^925 := Nat.pow_pos (by decide)
  rcases Nat.eq_or_lt_of_le ha with rfl | ha
  · have he : 2^925 * value binary32.n binary32.inf ≤ value binary64.n binary64.inf := by
      decide +kernel
    have hl := round_mono binary32 hd hd (Nat.mul_le_mul_left _ he)
    rw [round_exact binary32 hd (Nat.le_refl _)] at hl
    have eq := Nat.le_antisymm (round_correct binary32 hd _).1 hl
    rw [eq]
    simp [f64ToF32Mode, Nat.mod_eq_of_lt binary64.room, Nat.not_le.mpr binary64.room,
      Format.pack]
  rcases Nat.eq_zero_or_pos a with rfl | pos
  · have hz := round_exact binary32 hd (Nat.zero_le binary32.inf)
    rw [show value binary32.n 0 = 0 by simp [value], Nat.mul_zero] at hz
    simp [f64ToF32Mode, Nat.ne_of_lt binary64.pos, Nat.not_le.mpr
      (Nat.lt_trans binary64.pos binary64.room), Format.pack, value, hz]
  have hs := Nat.lt_trans ha binary64.room
  simp only [f64ToF32Mode, Nat.mod_eq_of_lt hs, Nat.not_le.mpr hs,
    Nat.not_lt.mpr (Nat.le_of_lt ha), Nat.ne_of_lt ha, Nat.ne_of_gt pos,
    Format.pack, decide_false, Bool.false_eq_true, ↓reduceIte, roundMag]
  rfl

theorem toFloat (ha : a ≤ b) (hb : b ≤ binary64.inf) (short : b < a + 2^29) :
    f64ToF32Mode .rn b ≤ f64ToF32Mode .rn a + 1 := by
  rw [cast_eq hb, cast_eq (Nat.le_trans ha hb)]
  exact two (h := 2^28) (e := 896) (by decide +kernel) (by decide +kernel) short

theorem toHalf (short : b < a + 8192) :
    round binary16 (2^125) (value binary32.n b) ≤
    round binary16 (2^125) (value binary32.n a) + 1 :=
  two (h := 4096) (e := 112) (by decide) (by decide) short

theorem toBfloat (short : b < a + 65536) :
    round bfloat16 (2^16) (value binary32.n b) ≤
    round bfloat16 (2^16) (value binary32.n a) + 1 :=
  two (h := 32768) (e := 0) (by decide) (by decide) short

/-- Exactly 2^29 steps can contain three answers. A predicate testing
the low bit would agree at both endpoints and fail at the middle. -/
theorem sharp :
    f64ToF32Mode .rn 0x3ff0000010000000 = 0x3f800000 ∧
    f64ToF32Mode .rn 0x3ff0000020000000 = 0x3f800001 ∧
    f64ToF32Mode .rn 0x3ff0000030000000 = 0x3f800002 := by
  decide +kernel

open OrderedMean

variable {α : Type} {x : Nat}

/-- Even a nonmonotone operation on the narrowed word is determined
on the whole interval exactly when it agrees at the endpoints. -/
theorem constant_iff (post : Nat → α) (ab : a ≤ b) (hb : b ≤ binary64.inf)
    (short : b < a+2^29) :
    (∀ i, a ≤ i → i ≤ b → post (f64ToF32Mode .rn i) = post (f64ToF32Mode .rn a)) ↔
    post (f64ToF32Mode .rn a) = post (f64ToF32Mode .rn b) := by
  constructor
  · exact fun h => (h b ab (Nat.le_refl _)).symm
  intro eq i left right
  have lo := (narrow_order left (Nat.le_trans right hb)).1
  have hi := (narrow_order right hb).1
  have adj := toFloat ab hb short
  rcases show f64ToF32Mode .rn i = f64ToF32Mode .rn a ∨
      f64ToF32Mode .rn i = f64ToF32Mode .rn b by omega with e | e
  · rw [e]
  · rw [e,eq]

/-- The fast path can compare e.g. two scales after epsilon, square
root and reciprocal, or two integer results after quantization. No
intermediate up to the comparison must be otherwise observable. -/
def observe [DecidableEq α] (post : Nat → α) (xs : List Nat) (t : Nat) : α :=
  let n := xs.length
  let r := 2*(n-1)+1
  let p := MeanRank.multiply n t
  let lo := post (f64ToF32Mode .rn (p-r))
  let hi := post (f64ToF32Mode .rn (min (p+r) binary64.inf))
  if n ≤ 2^27 ∧ t + (n-1) < binary64.inf ∧ lo = hi then lo
  else post (SquareMean.reference xs)

theorem observe_correct [DecidableEq α] (post : Nat → α)
    {xs ys : List Nat} {t : Nat} (input : ∀ x ∈ xs, x % binary32.sign ≤ binary32.inf)
    (hn : 0 < xs.length)
    (perm : (xs.map SquareMean.term).Perm ys) (tree : OrderDistance.Sum binary64 ys t) :
    observe post xs t = post (SquareMean.reference xs) := by
  unfold observe
  dsimp only
  split
  · rename_i pass
    obtain ⟨limit,finite,eq⟩ := pass
    have serial := OrderDistance.serial (f := binary64) (xs := xs.map SquareMean.term) (by
      intro w hw
      obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hw
      exact SquareMean.term_bound (input x mem))
    obtain ⟨le,ge⟩ := OrderDistance.distance serial tree perm
    rw [List.length_map] at le ge
    have hf := Nat.lt_of_le_of_lt le finite
    have bound : xs.length ≤ 2^53 := by omega
    obtain ⟨low,high⟩ := MeanRank.words hf (Nat.lt_of_le_of_lt (Nat.le_add_right ..) finite)
      hn bound le ge
    have hq : fdiv binary64 .rn 0 ((xs.map SquareMean.term).foldl
        (fadd binary64 .rn 0) 0) (count xs.length) ≤ binary64.inf := by
      rw [MeanRank.by_count hf hn bound]
      exact (round_correct _ hn _).1
    have left := Nat.sub_le_iff_le_add.mpr low
    have right := Nat.le_min.mpr ⟨high,hq⟩
    exact ((constant_iff post (Nat.le_trans left right) (Nat.min_le_right ..)
      (by omega)).mpr eq _ left right).symm
  · rfl

end AsIf.Optimizations.CastWindow
