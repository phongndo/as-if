import AsIf.Optimizations.HeadWord

/-!
Size obligations for the integer readout, including all summation prefixes
and the widened vector dot. These are bounds on mathematical intermediates.
They do not establish compiler lowering, object identity or buffer safety.
-/

namespace AsIf.Head

def Fits (v : Vec) (n b : Nat) : Prop := ∀ j < n, (v j).natAbs ≤ b

theorem dot_bound {a b n : Nat} {x y : Vec} (hx : Fits x n a) (hy : Fits y n b) :
    (dot x y n).natAbs ≤ n * (a*b) := by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    rw [dot, Nat.succ_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (ih (fun i h => hx i (by omega)) (fun i h => hy i (by omega)))
      (Nat.mul_le_mul (hx n (by omega)) (hy n (by omega)))

theorem norm_bound {a n : Nat} {x : Vec} (hn : n ≤ 4096) (hx : Fits x n a) :
    (norm x n).natAbs ≤ 64 * a := by
  unfold norm
  rw [Int.natAbs_natCast]
  apply least
  apply Nat.le_trans (dot_bound hx hx)
  rw [show 64 * a * (64 * a) = 4096 * (a*a) by grind]
  exact Nat.mul_le_mul_right _ hn

structure Limits (w x : Approx) (n : Nat) : Prop where
  width : n ≤ 4096
  weights : Fits w.exact n (2^48)
  input : Fits x.exact n (2^55)
  i8 : Fits w.code n 128
  i16 : Fits x.code n 32767
  rowScale : w.scale.natAbs ≤ 2^41
  actScale : x.scale.natAbs ≤ 2^40

private theorem restored_bound {w : Approx} {s a n : Nat}
    (hs : w.scale.natAbs ≤ s) (ha : Fits w.code n a) : Fits w.restored n (s*a) := by
  intro i hi
  unfold Approx.restored
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hs (ha i hi)

private theorem residual_bound {w : Approx} {a b n : Nat}
    (hx : Fits w.exact n a) (hr : Fits w.restored n b) : Fits w.residual n (a+b) :=
  fun i hi => Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add (hx i hi) (hr i hi))

variable {w x : Approx} {n : Nat}

theorem Limits.recon (h : Limits w x n) : Fits w.restored n (2^48) ∧
    Fits x.restored n (2^55) := by
  refine ⟨restored_bound (s := 2^41) (a := 128) h.rowScale h.i8,fun i hi => ?_⟩
  exact Nat.le_trans (restored_bound h.actScale h.i16 i hi) (by decide)

theorem Limits.errors (h : Limits w x n) :
    Fits w.residual n (2^49) ∧ Fits x.residual n (2^56) :=
  ⟨residual_bound h.weights h.recon.1, residual_bound h.input h.recon.2⟩

theorem Limits.prefix (h : Limits w x n) (j : Nat) (hj : j ≤ n) :
    Limits w x j where
  width := Nat.le_trans hj h.width
  weights := fun i hi => h.weights i (by omega)
  input := fun i hi => h.input i (by omega)
  i8 := fun i hi => h.i8 i (by omega)
  i16 := fun i hi => h.i16 i (by omega)
  rowScale := h.rowScale
  actScale := h.actScale

/-- At most 128 vectors of 32 products, two products assigned to each of
16 lanes per vector. This bound holds for any selected subset or order
respecting the same occupancy and operand limits. -/
theorem lane {n : Nat} {u v : Vec} (hn : n ≤ 256)
    (hu : Fits u n 128) (hv : Fits v n 32767) : (dot u v n).natAbs < 2^30 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (dot_bound hu hv)
    (Nat.mul_le_mul_right _ hn)) (by decide)

theorem Limits.codes (h : Limits w x n) : (dot w.code x.code n).natAbs < 2^34 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (dot_bound h.i8 h.i16)
    (Nat.mul_le_mul_right _ h.width)) (by decide)

theorem Limits.centered (h : Limits w x n) :
    (center w x n).natAbs ≤ 2^115 := by
  unfold center
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have b := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt h.codes) h.rowScale) h.actScale
  exact b

theorem Limits.score (h : Limits w x n) :
    (dot w.exact x.exact n).natAbs ≤ 2^115 :=
  Nat.le_trans (dot_bound h.weights h.input) (Nat.mul_le_mul_right _ h.width)

theorem Limits.error (h : Limits w x n) : (radius w x n).natAbs ≤ 2^117 := by
  unfold radius
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul]
  have b := Nat.add_le_add
    (Nat.mul_le_mul (norm_bound h.width h.errors.1) (norm_bound h.width h.input))
    (Nat.mul_le_mul (norm_bound h.width h.recon.1) (norm_bound h.width h.errors.2))
  exact b

theorem Limits.endpoints (h : Limits w x n) :
    (center w x n + radius w x n).natAbs < 2^118 ∧
    (center w x n - radius w x n).natAbs < 2^118 := by
  have u := Int.natAbs_add_le (center w x n) (radius w x n)
  have l := Int.natAbs_sub_le (center w x n) (radius w x n)
  have := h.centered
  have := h.error
  omega

/-- The interval of the root search covers every squared norm in this path. -/
theorem squared {u : Vec} (hn : n ≤ 4096) (hu : Fits u n (2^56)) :
    (dot u u n).natAbs ≤ 2^124 :=
  Nat.le_trans (dot_bound hu hu) (Nat.mul_le_mul_right _ hn)


theorem cut (a m : Nat) : ceilRoot a ≤ m ↔ a ≤ m*m :=
  ⟨fun h => Nat.le_trans (ceiling a) (Nat.mul_self_le_mul_self h),least⟩

/-- The search in head_ceil_root, with a decreasing iteration budget. -/
def search (a lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel+1 =>
    if lo < hi then
      let mid := lo + (hi-lo)/2
      if mid*mid < a then search a (mid+1) hi fuel else search a lo mid fuel
    else lo

theorem search_valid {k a lo hi : Nat}
    (hl : lo ≤ ceilRoot a) (hh : ceilRoot a ≤ hi) (width : hi-lo < 2^k) :
    search a lo hi k = ceilRoot a := by
  induction k generalizing lo hi with
  | zero =>
    rw [search]
    omega
  | succ k ih =>
    rw [Nat.pow_succ] at width
    rw [search]
    split
    · have hm := cut a (lo+(hi-lo)/2)
      dsimp only
      split <;> apply ih <;> omega
    · omega

theorem norm_search {u : Vec} (hn : n ≤ 4096) (hu : Fits u n (2^56)) :
    (search (dot u u n).natAbs 0 (2^62) 63 : Int) = norm u n :=
  congrArg Int.ofNat (search_valid (Nat.zero_le _) (least (squared hn hu)) (by decide))

theorem ceiling_div {peak k s : Nat} (hk : 0 < k) (hs : 0 < s) (hp : peak ≤ s*k) :
    (if peak = 0 then 1 else (peak+k-1)/k) ≤ s := by
  split
  · omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
    omega

/-- Power-of-two ceiling steps and legal signed codes suffice. No claim
of an optimal compressor or of closeness of an unguarded estimate. -/
theorem pack_limits {row input : Nat → Nat}
    (hw : loaded 0x3f80 n row w) (hx : loaded 0x4300 n input x) (hn : n ≤ 4096)
    (hu : Fits w.code n 128) (hv : Fits x.code n 32767)
    {p q : Nat} (hp : p ≤ 2^48) (hq : q ≤ 2^55)
    (hs : w.scale.natAbs = if p = 0 then 1 else (p+128-1)/128)
    (ht : x.scale.natAbs = if q = 0 then 1 else (q+32768-1)/32768) :
    Limits w x n := by
  refine ⟨hn,fun i hi => weight_range (hw i hi).2,fun i hi => query_range (hx i hi).2,hu,hv,?_,?_⟩
  · rw [hs]
    exact ceiling_div (by decide) (by decide) hp
  · rw [ht]
    exact ceiling_div (by decide) (by decide) hq

end AsIf.Head
