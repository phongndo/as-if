import AsIf.Machine.Math64.Series

/-!
The loop of `asif_m64_quarter`, for both machines.

The function has the array `t` of its caller and three own ones: half of pi in `h`, the remainder in
`r`, and `d` for the difference of a step. The code counts the doublings that are left in `c`, and
`At` is what holds at the head of the loop.
-/

namespace AsIf.Machine.Quarter

open AsIf.Math64 AsIf.Machine.Sym

/-- The arrays `d` and `r`, and the quarter turns so far. -/
abbrev Turns := List W64 × List W64 × W

/-- One doubling of the remainder. -/
def step (h : List W64) (l : Nat) : Turns → Turns := fun (d, r, q) =>
  let d := asif_m64_copy d r l
  let (_, r) := asif_m64_add r d l
  let d := asif_m64_copy d r l
  let (less, d) := asif_m64_sub d h l
  let q := 2#32 * q
  let (r, q) := cond (less == 0#64) (asif_m64_copy r d l, q + 1#32) (r, q)
  (d, r, q)

/-- The number of limbs that are cut off at the end. -/
def guard (up : W) : Nat := up.toNat/64 + 1

/-- Half of pi. -/
def half (l : Nat) : List W64 := asif_m64_shr (asif_m64_pi (limbs l) l) l 1#32

/-- The state after `i` doublings. -/
def turns (m : W64) (down : W) (l i : Nat) : Turns :=
  loop (fun _ => step (half l) l) i (limbs l, asif_m64_dyadic (limbs l) m (down + 53#32) l, 0#32)

theorem result (t : List W64) (m : W64) (up down : W) (n : Nat) :
    asif_m64_quarter t m up down n =
      ((turns m down (n + guard up) up.toNat).2.2 &&& 3#32,
        asif_m64_part t (turns m down (n + guard up) up.toNat).2.1 (guard up) n) := by
  have e : (udiv up 64#32).toNat + 1 = guard up := rfl
  unfold asif_m64_quarter
  rw [e]
  rfl

theorem step_sizes {h : List W64} {l : Nat} {s : Turns} (a : s.1.length = l)
    (b : s.2.1.length = l) : (step h l s).1.length = l ∧ (step h l s).2.1.length = l := by
  refine ⟨by simp [step, a], ?_⟩
  unfold step
  dsimp only
  cases (asif_m64_sub _ h l).1 == 0#64 <;> simp [b]

/-- The sizes of the arrays. -/
theorem sizes (m : W64) (down : W) (l i : Nat) :
    (turns m down l i).1.length = l ∧ (turns m down l i).2.1.length = l := by
  induction i with
  | zero => exact ⟨by simp [turns, loop], by simp [turns, loop, asif_m64_dyadic]⟩
  | succ i ih => exact step_sizes ih.1 ih.2

theorem half_length (l : Nat) : (half l).length = l := by simp [half]

/-- The arrays: `t` of the caller, and `h`, `r` and `d`. -/
def arrays (t h r d : W64) (T : List W64) (l : Nat) (s : Turns) : List Block :=
  [⟨t.toNat, T, false⟩, ⟨h.toNat, half l, true⟩, ⟨r.toNat, s.2.1, true⟩, ⟨d.toNat, s.1, true⟩]

/-- The state before a doubling: `c` of them are left. -/
structure At (K₀ : Heap) (t m u dn n h r d q c l g : W64) (K : Heap) : Prop where
  ne : h ≠ 0#64 ∧ r ≠ 0#64 ∧ d ≠ 0#64
  some : 0 < c.toNat
  le : c.toNat ≤ (lo u).toNat
  cut : g.toNat = guard (lo u)
  size : l.toNat = n.toNat + guard (lo u)
  turn : lo q = (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat)).2.2
  has : Blocks K₀ (arrays t h r d (K₀.words 8 t.toNat n.toNat) l.toNat
    (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat))) K

variable {K₀ K : Heap} {t m u dn n h r d q c l g : W64}

theorem guard_le (u : W) : guard u ≤ 2^26 := by
  have := u.isLt
  unfold guard
  omega

theorem At.lengths (s : At K₀ t m u dn n h r d q c l g K) (lt : n.toNat < 2^56) :
    0 < l.toNat ∧ l.toNat < 2^57 := by
  have := s.size
  have := guard_le (lo u)
  have : 0 < guard (lo u) := Nat.succ_pos _
  omega

theorem x86_guard (u : W64) :
    (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64).toNat = guard (lo u) := by
  show (up (lo u) >>> 6 + 1#64).toNat = _
  have := (lo u).isLt
  unfold guard
  simp only [up, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem x86_size {n u : W64} (lt : n.toNat < 2^56) :
    (Bi.add.eval n (Bi.shr.eval ((Un.zext 32).eval u) 6#64) + 1#64).toNat =
      n.toNat + guard (lo u) := by
  have e : Bi.add.eval n (Bi.shr.eval ((Un.zext 32).eval u) 6#64) + 1#64 =
      n + (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64) := BitVec.add_assoc ..
  have := guard_le (lo u)
  rw [e, BitVec.toNat_add, x86_guard]
  omega

theorem arm_guard (u : W64) :
    ((Un.zext 32).eval (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64)).toNat = guard (lo u) := by
  have e := x86_guard u
  have := guard_le (lo u)
  have w : (lo (Bi.shr.eval ((Un.zext 32).eval u) 6#64 + 1#64)).toNat = _ :=
    BitVec.toNat_setWidth ..
  rw [show ∀ x, (Un.zext 32).eval x = up (lo x) from fun _ => rfl, toNat_up, w]
  exact (Nat.mod_eq_of_lt (by omega)).trans e

theorem arm_size (lt : n.toNat < 2^56) (hg : g.toNat = guard (lo u)) :
    (n + g).toNat = n.toNat + guard (lo u) := by
  have := guard_le (lo u)
  rw [BitVec.toNat_add]
  omega

/-- The state after a doubling with more to do. -/
theorem At.more (s : At K₀ t m u dn n h r d q c l g K) {q' : W64} {K' : Heap}
    (hq : lo q' = (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2)
    (b : Blocks K₀ (arrays t h r d (K₀.words 8 t.toNat n.toNat) l.toNat
      (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1))) K')
    (ne : c + 0xffffffffffffffff#64 ≠ 0#64) :
    At K₀ t m u dn n h r d q' (c + 0xffffffffffffffff#64) l g K' := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := s
  have c' := below h2
  have : (c + 0xffffffffffffffff#64).toNat ≠ 0 := fun z => ne (BitVec.eq_of_toNat_eq z)
  have e : (lo u).toNat - (c + 0xffffffffffffffff#64).toNat = (lo u).toNat - c.toNat + 1 := by
    omega
  exact ⟨h1, by omega, by omega, h4, h5, by rw [e]; exact hq, by rw [e]; exact b⟩

/-- After the last doubling. -/
theorem At.last (s : At K₀ t m u dn n h r d q c l g K)
    (z : c + 0xffffffffffffffff#64 = 0#64) :
    (lo u).toNat - c.toNat + 1 = (lo u).toNat := by
  have z := congrArg BitVec.toNat z
  rw [below s.some] at z
  change _ = 0 at z
  have := s.some
  have := s.le
  omega

/-- The doubling in the words of the calls: `x` is the sum, and `y` the difference with its
borrow. -/
theorem next (m : W64) (down : W) (l i : Nat) {s : Turns} (e : turns m down l i = s)
    {x : List W64} (hx : x = (asif_m64_add s.2.1 (asif_m64_copy s.1 s.2.1 l) l).2)
    {y : W64 × List W64}
    (hy : y = asif_m64_sub (asif_m64_copy (asif_m64_copy s.1 s.2.1 l) x l) (half l) l) :
    turns m down l (i+1) = cond (y.1 == 0#64)
      (y.2, asif_m64_copy x y.2 l, 2#32 * s.2.2 + 1#32) (y.2, x, 2#32 * s.2.2) := by
  show step (half l) l (turns m down l i) = _
  rw [e, hy, hx]
  unfold step
  dsimp only
  cases (asif_m64_sub _ (half l) l).1 == 0#64 <;> rfl

/-! The quarter turns in a register, of which the lower half counts. -/

theorem x86_double (q : W64) : lo ((Un.zext 32).eval
    (Bi.add.eval ((Un.zext 32).eval q) ((Un.zext 32).eval q))) = 2#32 * lo q := by
  show BitVec.setWidth 32 (up (lo (up (lo q) + up (lo q)))) = _
  apply BitVec.eq_of_toNat_eq
  simp only [up, lo, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem x86_one (q : W64) : lo ((Un.zext 32).eval (q + 1#64)) = lo q + 1#32 := by
  show BitVec.setWidth 32 (up (lo (q + 1#64))) = _
  apply BitVec.eq_of_toNat_eq
  simp only [up, lo, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem arm_double (q : W64) :
    lo ((Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) = 2#32 * lo q := by
  show BitVec.setWidth 32 (up (lo (up (lo q) <<< 1))) = _
  apply BitVec.eq_of_toNat_eq
  simp only [up, lo, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem arm_one (q : W64) :
    lo (Bi.or.eval ((Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64)) 1#64) =
      2#32 * lo q + 1#32 := by
  rw [← arm_double]
  generalize hx : (Un.zext 32).eval (Bi.shl.eval ((Un.zext 32).eval q) 1#64) = x
  have even : x.toNat % 2 = 0 := by
    rw [← hx]
    show (up (lo (up (lo q) <<< 1))).toNat % 2 = 0
    simp only [up, lo, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    omega
  have e : Bi.or.eval x 1#64 = x + 1#64 := by
    show x ||| 1#64 = x + 1#64
    refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show x.toNat &&& 1 = 0
    rw [Nat.and_one_is_mod, even]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [lo, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem low_bits (q : W64) : Bi.and.eval q 3#64 = up (lo q &&& 3#32) := by
  show q &&& 3#64 = BitVec.setWidth 64 (BitVec.setWidth 32 q &&& 3#32)
  have a (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth]
  show q.toNat &&& 3 = (q.toNat % 2^32 &&& 3) % 2^64
  rw [a, a]
  omega

theorem down_add (dn : W64) : lo ((Un.zext 32).eval ((Un.zext 32).eval dn + 53#64)) =
    lo dn + 53#32 := by
  show BitVec.setWidth 32 (up (lo (up (lo dn) + 53#64))) = _
  apply BitVec.eq_of_toNat_eq
  simp only [up, lo, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The state before the first doubling. -/
theorem At.start (ne : h ≠ 0#64 ∧ r ≠ 0#64 ∧ d ≠ 0#64) (hu : lo u ≠ 0#32)
    (hl : l.toNat = n.toNat + guard (lo u)) (hg : g.toNat = guard (lo u))
    (b : Blocks K₀ (arrays t h r d (K₀.words 8 t.toNat n.toNat) l.toNat
      (turns m (lo dn) l.toNat 0)) K) :
    At K₀ t m u dn n h r d 0#64 ((Un.zext 32).eval u) l g K := by
  have c : ((Un.zext 32).eval u).toNat = (lo u).toNat := toNat_up _
  have : (lo u).toNat ≠ 0 := fun z => hu (BitVec.eq_of_toNat_eq z)
  have e : (lo u).toNat - ((Un.zext 32).eval u).toNat = 0 := by omega
  exact ⟨ne, by omega, by omega, hg, hl, by rw [e]; rfl, by rw [e]; exact b⟩

/-- The result without a doubling. -/
theorem none (z : lo u = 0#32) (hl : l.toNat = n.toNat + guard (lo u))
    (hg : g.toNat = guard (lo u))
    (b : Blocks K₀ [⟨t.toNat, asif_m64_part (K₀.words 8 t.toNat n.toNat)
      (turns m (lo dn) l.toNat 0).2.1 g.toNat n.toNat, false⟩] K) :
    Quarter.post [t, m, u, dn, n] K₀ [0#64] K := by
  rw [hl, hg] at b
  unfold Quarter.post
  dsimp only
  rw [result, b.back, z, show (0#32).toNat = 0 from rfl]
  refine ⟨?_, rfl⟩
  show [0#64] = [up ((0#32 : W) &&& 3#32)]
  decide

/-- `subs x25, x25, #1` and `b.eq`. -/
theorem arm_last (z : (Bi.eq.eval c 1#64 == 0#64) = false) : c + 0xffffffffffffffff#64 = 0#64 := by
  have z : c = 1#64 := by
    have e : (Bi.eq.eval c 1#64 == 0#64) = !(c == 1#64) := by
      show ((cond (c == 1#64) 1#64 0#64 : W64) == 0#64) = _
      cases c == 1#64 <;> rfl
    rw [e] at z
    simpa using z
  rw [z]
  decide

theorem arm_more (z : (Bi.eq.eval c 1#64 == 0#64) = true) : c + 0xffffffffffffffff#64 ≠ 0#64 := by
  intro w
  have w : c = 1#64 := by
    have := congrArg BitVec.toNat w
    rw [BitVec.toNat_add] at this
    apply BitVec.eq_of_toNat_eq
    change (c.toNat + 0xffffffffffffffff) % 2^64 = 0 at this
    show c.toNat = 1
    omega
  rw [w] at z
  exact absurd z (by decide)

/-- The result, from the state after the last doubling. -/
theorem At.done (s : At K₀ t m u dn n h r d q c l g K)
    (z : c + 0xffffffffffffffff#64 = 0#64) {q' : W64} {K' : Heap}
    (hq : lo q' = (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.2)
    (b : Blocks K₀ [⟨t.toNat, asif_m64_part (K₀.words 8 t.toNat n.toNat)
      (turns m (lo dn) l.toNat ((lo u).toNat - c.toNat + 1)).2.1 g.toNat n.toNat, false⟩] K') :
    Quarter.post [t, m, u, dn, n] K₀ [Bi.and.eval q' 3#64] K' := by
  rw [s.last z] at hq b
  rw [s.size] at hq b
  rw [s.cut] at b
  unfold Quarter.post
  dsimp only
  rw [result, ← hq, low_bits]
  exact ⟨rfl, b.back⟩

end AsIf.Machine.Quarter
