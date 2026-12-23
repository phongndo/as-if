import AsIfReal.BesselJPack

/-!
The test of the lanes of a block: every lane is far from the midpoints of binary32, or the check of single
inputs accepts it.
-/

namespace AsIfReal.BesselJ
open AsIf AsIf.Sweep AsIf.Trig AsIf.BesselJ AsIf.Packed

open AsIf.EFT.Lane (forceInt forceInt_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- The distance from the midpoints that the error of the C code needs, in units of `2^-111`. -/
noncomputable def room (v : ℝ) : ℝ := min (72*v/2^48 + 15*2^63) (57*2^63)

/-- `v`, in units of `2^-111`, is not tiny, and at least `room v` away from the midpoints of its binade. -/
structure Far (v : ℕ) : Prop where
  big : 2^92 ≤ v
  far : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → room v ≤ |(v:ℝ) - (2*q+1)*2^h|

/-! ### Single lanes -/

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := Bool.eq_false_iff.mpr fun c => h (Nat.le_of_ble_eq_true c)

theorem beq_false {a : ℕ} (h : a ≠ 0) : Nat.beq a 0 = false := Bool.eq_false_iff.mpr fun c => h (Nat.eq_of_beq_eq_true c)

theorem topBit_spec (v n : ℕ) (h0 : 0 < v) (hv : v < 2^n) : 2^(topBit v n) ≤ v ∧ v < 2^(topBit v n + 1) := by
  induction n with
  | zero => simp at hv; omega
  | succ n ih =>
    change 2^(cond (Nat.ble (2^n) v) n (topBit v n)) ≤ v ∧ v < 2^(cond (Nat.ble (2^n) v) n (topBit v n) + 1)
    by_cases c : 2^n ≤ v
    · rw [Nat.ble_eq_true_of_le c]; exact ⟨c, hv⟩
    · rw [ble_false c]; exact ih (by omega)

theorem apart_big {v : ℕ} (hv : v < 2^113) (h : AsIf.BesselJ.apart 72 (15*2^63) (57*2^63) v = true) : 2^92 ≤ v := by
  simp only [AsIf.BesselJ.apart, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
  have h1 : 68 ≤ topBit v 113 - 24 := h.1
  rcases Nat.eq_zero_or_pos v with z | p
  · subst z
    have : topBit 0 113 = 0 := by decide +kernel
    omega
  · exact (Nat.pow_le_pow_right (by decide) (by omega : 92 ≤ topBit v 113)).trans (topBit_spec v 113 p hv).1

theorem apart_split {r a b v : ℕ} (h : AsIf.BesselJ.apart r a b v = true) :
    v % (2*2^(topBit v 113 - 24)) + cond (Nat.ble (v*r/2^48 + a) b) (v*r/2^48 + a) b < 2^(topBit v 113 - 24) ∨
      2^(topBit v 113 - 24) + cond (Nat.ble (v*r/2^48 + a) b) (v*r/2^48 + a) b < v % (2*2^(topBit v 113 - 24)) := by
  unfold AsIf.BesselJ.apart at h
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.blt_eq,
    show Nat.shiftRight (Nat.mul v r) 48 = v*r/2^48 from Nat.shiftRight_eq_div_pow _ _] at h
  exact h.2

/-- The odd multiple of `P` next to a number is the one that its remainder names. -/
theorem odd_dist {P d : ℝ} (p : 0 < P) (d0 : 0 ≤ d) (d1 : d < 2*P) (r q : ℕ) : |d - P| ≤ |2*P*r + d - (2*q+1)*P| := by
  rw [show 2*P*(r:ℝ) + d - (2*q+1)*P = 2*P*((r:ℝ)-q) + (d-P) by ring]
  have a : |d - P| ≤ P := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy r q with c | c | c
  · have c : (r:ℝ) + 1 ≤ q := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left (show (r:ℝ)-q ≤ -1 by linarith) (show 0 ≤ 2*P by linarith)
    exact a.trans (le_trans (by linarith) (neg_le_abs _))
  · rw [c, sub_self, mul_zero, zero_add]
  · have c : (q:ℝ) + 1 ≤ r := by exact_mod_cast c
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (r:ℝ)-q by linarith) (show 0 ≤ 2*P by linarith)
    exact a.trans (le_trans (by linarith) (le_abs_self _))

theorem top_eq {v k : ℕ} (hv : v < 2^113) (lo : 2^(k+24) ≤ v) (hi : v < 2^(k+25)) : topBit v 113 = k+24 := by
  have t := topBit_spec v 113 (lt_of_lt_of_le (Nat.two_pow_pos _) lo) hv
  have a : topBit v 113 < k+25 := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt t.1 hi)
  have b : k+24 < topBit v 113 + 1 := (Nat.pow_lt_pow_iff_right (by decide)).mp (lt_of_le_of_lt lo t.2)
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp a) (Nat.lt_succ_iff.mp b)

theorem room_le (v : ℕ) :
    room v ≤ ((cond (Nat.ble (v*72/2^48 + 15*2^63) (57*2^63)) (v*72/2^48 + 15*2^63) (57*2^63) : ℕ) : ℝ) + 1 := by
  have h1 := Nat.lt_div_mul_add (a := v*72) (b := 2^48) (by positivity)
  generalize v*72/2^48 = w at *
  have h2 : ((v*72 : ℕ) : ℝ) < ((w*2^48 + 2^48 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
  push_cast at h2
  have s : 72*(v:ℝ)/2^48 ≤ (w:ℝ) + 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  unfold room
  by_cases c : w + 15*2^63 ≤ 57*2^63
  · rw [Nat.ble_eq_true_of_le c, Bool.cond_true]
    refine (min_le_left _ _).trans ?_
    push_cast; linarith
  · rw [ble_false c, Bool.cond_false]
    refine (min_le_right _ _).trans ?_
    push_cast; linarith

theorem apart_far {v : ℕ} (hv : v < 2^113) (h : AsIf.BesselJ.apart 72 (15*2^63) (57*2^63) v = true) : Far v := by
  refine ⟨apart_big hv h, ?_⟩
  intro k q lo hi
  have hs := apart_split h
  rw [top_eq hv lo hi, Nat.add_sub_cancel] at hs
  have fl := room_le v
  generalize cond (Nat.ble (v*72/2^48 + 15*2^63) (57*2^63)) (v*72/2^48 + 15*2^63) (57*2^63) = t at hs fl
  have dm := Nat.div_add_mod v (2*2^k)
  have md := Nat.mod_lt v (show 0 < 2*2^k by positivity)
  generalize v/(2*2^k) = r at dm
  generalize v%(2*2^k) = d at dm md hs
  have ev : (v:ℝ) = 2*2^k*r + d := by exact_mod_cast dm.symm
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have d1 : (d:ℝ) < 2*2^k := by exact_mod_cast md
  have p : (0:ℝ) < 2^k := by positivity
  have key : (t:ℝ) + 1 ≤ |(d:ℝ) - 2^k| := by
    rcases hs with h | h
    · have : (d:ℝ) + t + 1 ≤ 2^k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (2:ℝ)^k + t + 1 ≤ d := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
  have le : |(d:ℝ) - 2^k| ≤ |(v:ℝ) - (2*q+1)*2^k| := by rw [ev]; exact odd_dist p d0 d1 r q
  exact fl.trans (key.trans le)

/-! ### Slots -/

/-- Lane `i` of a number. -/
def slot (Y i : ℕ) : ℕ := Y/2^(118*i) % 2^118

theorem slot_fits {n : ℕ} {y : ℕ → ℕ} {Y : ℕ} (h : Fits 118 n y Y) {i : ℕ} (hi : i < n) : slot Y i = y i := by
  apply Nat.eq_of_testBit_eq
  intro b
  unfold slot
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases c : b < 118
  · rw [h.1, testBit_pack h.2 c]; simp [c, hi]
  · simp only [c, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (h.2 i hi) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem scan_succ (chk : ℕ → ℕ → Bool) (n Y F off : ℕ) : scan chk (n+1) Y F off = cond (Nat.beq F 0) true
    (forceNat (Nat.pow 2 n) fun k => forceNat (Nat.mul 118 k) fun b =>
      forceNat (Nat.shiftRight F b) fun hi => forceNat (Nat.sub F (Nat.shiftLeft hi b)) fun lo =>
      and (cond (Nat.beq lo 0) true (forceNat (Nat.sub Y (Nat.shiftLeft (Nat.shiftRight Y b) b)) fun y => scan chk n y lo off))
        (cond (Nat.beq hi 0) true (forceNat (Nat.shiftRight Y b) fun y => scan chk n y hi (Nat.add off k)))) := rfl

theorem scan_spec {chk : ℕ → ℕ → Bool} : ∀ (n Y F off : ℕ), Y < 2^(118*2^n) → scan chk n Y F off = true →
    ∀ i < 2^n, F.testBit (118*i+113) = true → chk (off+i) (slot Y i) = true
  | 0, Y, F, off, hY, h, i, hi, hb => by
    have : i = 0 := by simpa using hi
    subst this
    change cond (Nat.beq F 0) true (chk off Y) = true at h
    have f0 : F ≠ 0 := by rintro rfl; simp at hb
    rw [beq_false f0] at h
    have : slot Y 0 = Y := by
      unfold slot; rw [Nat.mul_zero, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt (by simpa using hY)
    rw [this]; exact h
  | n+1, Y, F, off, hY, h, i, hi, hb => by
    rw [scan_succ] at h
    have f0 : F ≠ 0 := by rintro rfl; simp at hb
    rw [beq_false f0] at h
    simp only [Bool.cond_false, forceNat_eq, Bool.and_eq_true] at h
    change cond (Nat.beq (F - (F >>> (118*2^n)) <<< (118*2^n)) 0) true
        (scan chk n (Y - (Y >>> (118*2^n)) <<< (118*2^n)) (F - (F >>> (118*2^n)) <<< (118*2^n)) off) = true ∧
      cond (Nat.beq (F >>> (118*2^n)) 0) true (scan chk n (Y >>> (118*2^n)) (F >>> (118*2^n)) (off + 2^n)) = true at h
    have lo (F : ℕ) : F - (F >>> (118*2^n)) <<< (118*2^n) = F % 2^(118*2^n) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have := Nat.div_add_mod F (2^(118*2^n)); omega
    rw [lo F, lo Y] at h
    have split : 2^(118*2^(n+1)) = 2^(118*2^n)*2^(118*2^n) := by rw [← pow_add]; congr 1; rw [pow_succ]; ring
    by_cases c : i < 2^n
    · have w : 118*i+118 ≤ 118*2^n := by omega
      have b : (F % 2^(118*2^n)).testBit (118*i+113) = true := by
        rw [Nat.testBit_mod_two_pow, hb]; simp; omega
      have nz : F % 2^(118*2^n) ≠ 0 := by intro z; rw [z] at b; simp at b
      have h1 := h.1
      rw [beq_false nz] at h1
      have := scan_spec n _ _ off (Nat.mod_lt _ (by positivity)) h1 i c b
      have e : slot (Y % 2^(118*2^n)) i = slot Y i := by
        apply Nat.eq_of_testBit_eq
        intro b
        unfold slot
        simp only [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
        by_cases hb : b < 118
        · simp [hb, show 118*i+b < 118*2^n by omega]
        · simp [hb]
      rwa [e] at this
    · have j : i - 2^n < 2^n := by rw [pow_succ] at hi; omega
      have ix : 118*2^n + (118*(i-2^n)+113) = 118*i+113 := by omega
      have b : (F >>> (118*2^n)).testBit (118*(i-2^n)+113) = true := by rw [Nat.testBit_shiftRight, ix, hb]
      have nz : F >>> (118*2^n) ≠ 0 := by intro z; rw [z] at b; simp at b
      have h2 := h.2
      rw [beq_false nz] at h2
      have := scan_spec n _ _ (off+2^n) (by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← split]; exact hY) h2 (i-2^n) j b
      have e : slot (Y >>> (118*2^n)) (i-2^n) = slot Y i := by
        unfold slot
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
        congr 3; omega
      rw [e, show off+2^n+(i-2^n) = off+i by omega] at this
      exact this

/-! ### The flags -/

/-- The constants of a level. -/
def lvl (n t g : ℕ) : Level := ⟨t*ones n, (2^g-1)*ones n, (2^113+2*t-1)*ones n⟩
def sml (n s : ℕ) : Small := ⟨2^s*ones n, (2^113-2^(s+1))*ones n⟩

theorem const_fits {n a : ℕ} (h : a < 2^118) : Fits 118 n (fun _ => a) (a*ones n) := ⟨(pack_const a).symm, fun _ _ => h⟩

theorem bit113 {z : ℕ} (lo : 2^113 ≤ z) (hi : z < 2^114) : z.testBit 113 = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : z/2^113 = 1 := by omega
  rw [this]; rfl

theorem bad_bit {n t g : ℕ} (ht : 2*t ≤ 2^112) (hg : g ≤ 112) {y : ℕ → ℕ} {Y : ℕ} (hy : Fits 118 n y Y) (lt : ∀ i < n, y i < 2^114)
    {i : ℕ} (hi : i < n) (h : (y i + t) % 2^g < 2*t) : (bad (lvl n t g) Y).testBit (118*i+113) = true := by
  have g1 : 2^g ≤ 2^112 := Nat.pow_le_pow_right (by decide) hg
  have g0 : 0 < 2^g := by positivity
  have a := (hy.add (const_fits (n := n) (a := t) (by omega)) (fun i hi => by have := lt i hi; omega)).and
    (const_fits (n := n) (a := 2^g-1) (by omega)) (by decide)
  have r (i : ℕ) : (y i + t) &&& (2^g-1) = (y i + t) % 2^g := Nat.and_two_pow_sub_one_eq_mod _ _
  have b := (const_fits (n := n) (a := 2^113+2*t-1) (by omega)).sub a (fun i hi => by
    rw [r]; have := Nat.mod_lt (y i + t) g0; omega)
  change (((2^113+2*t-1)*ones n) - ((Y + t*ones n) &&& ((2^g-1)*ones n))).testBit _ = true
  rw [b.1, testBit_pack b.2 (by decide)]
  rw [r]
  simp only [hi, decide_true, Bool.true_and]
  exact bit113 (by omega) (by omega)

theorem small_bit {n s : ℕ} (hs : s ≤ 111) {y : ℕ → ℕ} {Y : ℕ} (hy : Fits 118 n y Y) (lt : ∀ i < n, y i < 2^114)
    {i : ℕ} (hi : i < n) (h : 2^113 < y i + 2^s ∧ y i < 2^113 + 2^s) :
    (small (sml n s) (2^113*ones n) Y).testBit (118*i+113) = true := by
  have s1 : 2^(s+1) ≤ 2^112 := Nat.pow_le_pow_right (by decide) (by omega)
  have s2 : 2^(s+1) = 2^s+2^s := by rw [pow_succ]; omega
  have a := (hy.add (const_fits (n := n) (a := 2^s) (by omega)) (fun i hi => by have := lt i hi; omega)).and
    (const_fits (n := n) (a := 2^113-2^(s+1)) (by omega)) (by decide)
  have le (i : ℕ) : (y i + 2^s) &&& (2^113-2^(s+1)) ≤ 2^113-2^(s+1) := Nat.and_le_right
  have b := (const_fits (n := n) (a := 2^113) (by omega)).sub a (fun i _ => by have := le i; omega)
  change ((2^113*ones n) - ((Y + 2^s*ones n) &&& ((2^113-2^(s+1))*ones n))).testBit _ = true
  rw [b.1, testBit_pack b.2 (by decide)]
  have z : (y i + 2^s) &&& (2^113-2^(s+1)) = 0 := by
    have e : y i + 2^s = 2^113 + (y i + 2^s - 2^113) := by omega
    have rl : y i + 2^s - 2^113 < 2^(s+1) := by omega
    generalize y i + 2^s - 2^113 = r at *
    rw [e]
    have m : 2^113-2^(s+1) = 2^(s+1)*(2^(112-s)-1) := by
      rw [Nat.mul_sub, ← pow_add, show s+1+(112-s) = 113 by omega, mul_one]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit, Nat.testBit_and, m]
    by_cases c : b < s+1
    · rw [Nat.testBit_two_pow_mul]; simp; omega
    · rw [Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
      by_cases c2 : b < 113
      · have : (2^113 + r).testBit b = false := by
          rw [show (2:ℕ)^113 = 2^113*1 by norm_num, Nat.testBit_two_pow_mul_add 1 (lt_of_lt_of_le rl (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp only [c2, ↓reduceIte]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le rl (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [this, Bool.false_and]
      · simp; omega
  rw [z]
  simp only [hi, decide_true, Bool.true_and, Nat.sub_zero]
  exact bit113 le_rfl (by norm_num)

/-- A lane without a flag is far from the midpoints. -/
theorem flag_or_far {n : ℕ} {V : ℕ → ℤ} {Y : ℕ} (hy : Fits 118 n (fun i => (V i + 2^113).toNat) Y)
    {i : ℕ} (hi : i < n) (hV : ∀ i < n, |V i| < 2^112) :
    (flags (lvl n (57*2^63) 84) (lvl n (24*2^63) 79) (lvl n (31*2^62) 73) (sml n 108) (sml n 103) (sml n 97)
      (2^113*ones n) Y).testBit (118*i+113) = true ∨ Far (V i).natAbs := by
  have lt : ∀ i < n, (V i + 2^113).toNat < 2^114 := fun i hi => by have := abs_lt.mp (hV i hi); omega
  have vi := abs_lt.mp (hV i hi)
  have tb : (2^113*ones n).testBit (118*i+113) = true := by
    have := const_fits (n := n) (a := 2^113) (by norm_num)
    rw [this.1, testBit_pack this.2 (by decide)]
    simp only [hi, decide_true, Bool.true_and]
    exact bit113 le_rfl (by norm_num)
  have fl (b1 s3 s1 b2 s2 b3 : ℕ) (P : ℕ) (h : b1.testBit P = true ∨ s3.testBit P = true ∨ (s1.testBit P = true ∧ b2.testBit P = true) ∨
      (s2.testBit P = true ∧ b3.testBit P = true)) :
      (b1 ||| (s3 ||| ((s1 &&& b2) ||| (s2 &&& b3)))).testBit P = true := by
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]; exact h
  by_cases F : (flags (lvl n (57*2^63) 84) (lvl n (24*2^63) 79) (lvl n (31*2^62) 73) (sml n 108) (sml n 103) (sml n 97)
      (2^113*ones n) Y).testBit (118*i+113) = true
  · exact Or.inl F
  right
  have N : ¬ ((bad (lvl n (57*2^63) 84) Y).testBit (118*i+113) = true ∨ (small (sml n 97) (2^113*ones n) Y).testBit (118*i+113) = true ∨
      ((small (sml n 108) (2^113*ones n) Y).testBit (118*i+113) = true ∧ (bad (lvl n (24*2^63) 79) Y).testBit (118*i+113) = true) ∨
      ((small (sml n 103) (2^113*ones n) Y).testBit (118*i+113) = true ∧ (bad (lvl n (31*2^62) 73) Y).testBit (118*i+113) = true)) := by
    intro h
    refine F ?_
    change ((bad (lvl n (57*2^63) 84) Y ||| (small (sml n 97) (2^113*ones n) Y ||| ((small (sml n 108) (2^113*ones n) Y &&&
      bad (lvl n (24*2^63) 79) Y) ||| (small (sml n 103) (2^113*ones n) Y &&& bad (lvl n (31*2^62) 73) Y)))) &&& (2^113*ones n)).testBit _ = true
    rw [Nat.testBit_and, tb, Bool.and_true]
    exact fl _ _ _ _ _ _ _ h
  simp only [not_or, not_and] at N
  obtain ⟨n1, n2, n3, n4⟩ := N
  have big : 2^97 ≤ (V i).natAbs := by
    by_contra c
    exact n2 (small_bit (by decide) hy lt hi (by constructor <;> omega))
  -- a test of a level gives the distance from all multiples of its grid
  have lev (t g : ℕ) (hg : g ≤ 112) (ht : 2*t ≤ 2^112) (h : (bad (lvl n t g) Y).testBit (118*i+113) ≠ true) (h' q : ℕ) (hq : g ≤ h') :
      (t:ℝ) ≤ |((V i).natAbs:ℝ) - (2*q+1)*2^h'| := by
    have r : 2*t ≤ (((V i + 2^113).toNat) + t) % 2^g := by
      by_contra c; exact h (bad_bit ht hg hy lt hi (by omega))
    have key : ∀ m : ℤ, (t:ℤ) ≤ |V i - m*2^g| := by
      intro m
      have e : (((V i + 2^113).toNat + t : ℕ) : ℤ) = V i - m*2^g + t + (m + 2^(113-g))*2^g := by
        push_cast
        rw [Int.toNat_of_nonneg (by omega), add_mul, ← pow_add, show 113-g+g = 113 by omega]; ring
      have r' : (2*t:ℤ) ≤ (V i - m*2^g + t) % 2^g := by
        have : ((2*t:ℕ):ℤ) ≤ ((((V i + 2^113).toNat + t) % 2^g : ℕ) : ℤ) := by exact_mod_cast r
        rw [Int.natCast_emod, e] at this
        push_cast at this
        rwa [Int.add_mul_emod_self_right] at this
      by_contra c
      have c := abs_lt.mp (not_le.mp c)
      have b : (2*t:ℤ) < 2^g := lt_of_le_of_lt r' (Int.emod_lt_of_pos _ (by positivity))
      rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at r'
      linarith
    have m1 := key ((2*q+1)*2^(h'-g))
    have m2 := key (-((2*q+1)*2^(h'-g)))
    have p : ((2:ℤ)^(h'-g))*2^g = 2^h' := by rw [← pow_add]; congr 1; omega
    rw [mul_assoc, p] at m1
    rw [neg_mul, mul_assoc, p] at m2
    have goal : (t:ℤ) ≤ |((V i).natAbs:ℤ) - (2*q+1)*2^h'| := by
      rcases Int.natAbs_eq (V i) with c | c
      · rw [← c]; exact m1
      · rw [show ((V i).natAbs:ℤ) = -(V i) by omega, ← abs_neg]
        rwa [show -(-V i - (2*(q:ℤ)+1)*2^h') = V i - -((2*q+1)*2^h') by ring]
    have := (Int.cast_le (R := ℝ)).mpr goal
    push_cast at this
    simpa using this
  refine ⟨le_trans (by norm_num) big, ?_⟩
  intro h q lo hi'
  by_cases c1 : (V i).natAbs < 2^108
  · have s1 := small_bit (s := 108) (by decide) hy lt hi (by constructor <;> omega)
    by_cases c2 : (V i).natAbs < 2^103
    · have s2 := small_bit (s := 103) (by decide) hy lt hi (by constructor <;> omega)
      have hh : 73 ≤ h := by
        have : 2^97 < 2^(h+25) := lt_of_le_of_lt big hi'
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
      have := lev _ 73 (by decide) (by norm_num) (n4 s2) h q hh
      refine le_trans ?_ this
      have : (((V i).natAbs : ℕ) : ℝ) ≤ 2^103 := by exact_mod_cast c2.le
      push_cast
      refine (min_le_left _ _).trans ?_
      calc 72*(((V i).natAbs : ℕ) : ℝ)/2^48 + 15*2^63 ≤ 72*2^103/2^48 + 15*2^63 := by gcongr
        _ ≤ _ := by norm_num
    · have hh : 79 ≤ h := by
        have : 2^103 < 2^(h+25) := lt_of_le_of_lt (by omega) hi'
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
      have := lev _ 79 (by decide) (by norm_num) (n3 s1) h q hh
      refine le_trans ?_ this
      have : (((V i).natAbs : ℕ) : ℝ) ≤ 2^108 := by exact_mod_cast c1.le
      push_cast
      refine (min_le_left _ _).trans ?_
      calc 72*(((V i).natAbs : ℕ) : ℝ)/2^48 + 15*2^63 ≤ 72*2^108/2^48 + 15*2^63 := by gcongr
        _ ≤ _ := by norm_num
  · have hh : 84 ≤ h := by
      have : 2^108 < 2^(h+25) := lt_of_le_of_lt (by omega) hi'
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
    have := lev _ 84 (by decide) (by norm_num) n1 h q hh
    refine le_trans (min_le_right _ _) (le_trans ?_ this)
    push_cast; norm_num

theorem cond_dist {T w : ℕ} {v : ℤ} (hw : w = (v + T).toNat) (h1 : -(T:ℤ) < v) :
    cond (Nat.ble T w) (Nat.sub w T) (Nat.sub T w) = v.natAbs := by
  by_cases c : T ≤ w
  · rw [Nat.ble_eq_true_of_le c, Bool.cond_true, Nat.sub_eq]; omega
  · rw [ble_false c, Bool.cond_false, Nat.sub_eq]; omega

theorem lanes_any (k : ℕ) {V : ℕ → ℤ} {Y : ℕ} {deep : ℕ → Bool} {m : ℕ} (hy : Fits 118 (2^k) (fun i => (V i + 2^113).toNat) Y)
    (b : ∀ i < 2^k, |V i| < 2^112)
    (h : scan (leaf 72 (15*2^63) (57*2^63) deep m) k Y (flags (lvl (2^k) (57*2^63) 84) (lvl (2^k) (24*2^63) 79) (lvl (2^k) (31*2^62) 73)
      (sml (2^k) 108) (sml (2^k) 103) (sml (2^k) 97) (2^113*ones (2^k)) Y) 0 = true) :
    ∀ i < 2^k, Far (V i).natAbs ∨ deep (m+i) = true := by
  intro i hi
  rcases flag_or_far hy hi b with f | f
  · have Yl : Y < 2^(118*2^k) := by rw [hy.1]; exact pack_lt hy.2
    have := scan_spec k _ _ 0 Yl h i hi f
    rw [Nat.zero_add, slot_fits hy hi] at this
    have vi := abs_lt.mp (b i hi)
    unfold leaf at this
    rw [Bool.or_eq_true] at this
    rcases this with a | a
    · left
      have e := cond_dist (T := 2^113) (w := (V i + 2^113).toNat) (v := V i) (by simp) (by push_cast; linarith [vi.1])
      rw [e] at a
      exact apart_far (by omega) a
    · exact Or.inr a
  · exact Or.inl f

/-- The test of a block: every lane is far from the midpoints, or `deep` accepts its input. -/
theorem lanes_ok {V : ℕ → ℤ} {Y : ℕ} {deep : ℕ → Bool} {m : ℕ} (hy : Fits 118 (2^15) (fun i => (V i + 2^113).toNat) Y)
    (b : ∀ i < 2^15, |V i| < 2^112)
    (h : scan (leaf 72 (15*2^63) (57*2^63) deep m) 15 Y (flags (lvl (2^15) (57*2^63) 84) (lvl (2^15) (24*2^63) 79) (lvl (2^15) (31*2^62) 73)
      (sml (2^15) 108) (sml (2^15) 103) (sml (2^15) 97) (2^113*ones (2^15)) Y) 0 = true) :
    ∀ i < 2^15, Far (V i).natAbs ∨ deep (m+i) = true := lanes_any 15 hy b h

end AsIfReal.BesselJ
