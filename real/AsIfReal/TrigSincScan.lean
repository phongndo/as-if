import AsIfReal.BesselJScan
import AsIfReal.StirlingRound
import AsIf.MathCore.TrigSincPack

/-!
The test of the lanes of a `sincf` block, with the room `208*v/2^48 + 2^63` (units `2^-111`): every lane that the mask
selects is far from the midpoints, or `deep` accepts its input. Then a number within the room of a far lane rounds like
every other such number. The lemmas follow `BesselJScan` and `BesselJRound` with other constants.
-/

namespace AsIfReal.TrigSinc
open AsIf AsIf.Sweep AsIf.Trig AsIf.Packed
open AsIf.BesselJ (Level Small Tests flags bad small scan leaf topBit levelF smallF)
open AsIfReal.BesselJ (ble_false beq_false topBit_spec apart_split odd_dist top_eq slot slot_fits scan_spec lvl sml const_fits
  bit113 bad_bit small_bit cond_dist ones)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- A number on the same side of every midpoint rounds in the same way (`BesselJRound.same_side`). -/
theorem same_side {V v : ℝ} {y : BitVec 32} (h : Nearest V y) (same : ∀ i, (cut i < V ∧ cut i < v) ∨ (V < cut i ∧ v < cut i)) :
    Nearest v y := by
  refine ⟨h.1, fun i hi => (h.2 i hi).trans ?_⟩
  rcases same i with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨fun _ => .inl b, fun _ => .inl a⟩
  · constructor <;> rintro (c | c) <;> exfalso <;> linarith [c]

theorem side_of {V v ε c : ℝ} (near : |V - v| ≤ ε) (far : ε < |v - c|) : (c < V ∧ c < v) ∨ (V < c ∧ v < c) := by
  have n := abs_le.mp near
  rcases lt_abs.mp far with h | h
  · exact .inl ⟨by linarith [n.1], by linarith [(abs_nonneg _).trans near]⟩
  · exact .inr ⟨by linarith [n.2], by linarith [(abs_nonneg _).trans near]⟩

/-- The distance from the midpoints that the error of the C code and of the lanes needs, in units of `2^-111`. -/
noncomputable def room (v : ℝ) : ℝ := 208*v/2^48 + 2^63

/-- `v`, in units of `2^-111`, is not tiny, and at least `room v` away from the midpoints of its binade. -/
structure Far (v : ℕ) : Prop where
  big : 2^92 ≤ v
  far : ∀ h q : ℕ, 2^(h+24) ≤ v → v < 2^(h+25) → room v ≤ |(v:ℝ) - (2*q+1)*2^h|

theorem room_le {v : ℕ} (hv : v < 2^113) :
    room v ≤ ((cond (Nat.ble (v*208/2^48 + 2^63) (2^120)) (v*208/2^48 + 2^63) (2^120) : ℕ) : ℝ) + 1 := by
  have h1 := Nat.lt_div_mul_add (a := v*208) (b := 2^48) (by positivity)
  have d1 : v*208/2^48 < 2^73 := by
    apply Nat.div_lt_of_lt_mul
    calc v*208 < 2^113*208 := Nat.mul_lt_mul_of_pos_right hv (by norm_num)
      _ ≤ 2^48*2^73 := by norm_num
  generalize v*208/2^48 = w at *
  have h2 : ((v*208 : ℕ) : ℝ) < ((w*2^48 + 2^48 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
  push_cast at h2
  have s : 208*(v:ℝ)/2^48 ≤ (w:ℝ) + 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have c : w + 2^63 ≤ 2^120 := (Nat.add_le_add d1.le (le_refl _)).trans (by norm_num)
  rw [Nat.ble_eq_true_of_le c, Bool.cond_true]
  unfold room; push_cast; linarith

theorem apart_far {v : ℕ} (hv : v < 2^113) (h : AsIf.BesselJ.apart 208 (2^63) (2^120) v = true) : Far v := by
  have big : 2^92 ≤ v := by
    simp only [AsIf.BesselJ.apart, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at h
    have h1 : 68 ≤ topBit v 113 - 24 := h.1
    rcases Nat.eq_zero_or_pos v with z | p
    · subst z
      have : topBit 0 113 = 0 := by decide +kernel
      omega
    · exact (Nat.pow_le_pow_right (by decide) (by omega : 92 ≤ topBit v 113)).trans (topBit_spec v 113 p hv).1
  refine ⟨big, ?_⟩
  intro k q lo hi
  have hs := apart_split h
  rw [top_eq hv lo hi, Nat.add_sub_cancel] at hs
  have fl := room_le hv
  generalize cond (Nat.ble (v*208/2^48 + 2^63) (2^120)) (v*208/2^48 + 2^63) (2^120) = t at hs fl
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

/-! ### The flags -/

/-- A lane without a flag is far from the midpoints. -/
theorem flag_or_far {n : ℕ} {V : ℕ → ℤ} {Y : ℕ} (hy : Fits 118 n (fun i => (V i + 2^113).toNat) Y)
    {i : ℕ} (hi : i < n) (hV : ∀ i < n, |V i| < 2^112) :
    (flags (lvl n (209*2^65) 84) (lvl n (216*2^60) 79) (lvl n (2^64) 74) (sml n 108) (sml n 103) (sml n 98)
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
  by_cases F : (flags (lvl n (209*2^65) 84) (lvl n (216*2^60) 79) (lvl n (2^64) 74) (sml n 108) (sml n 103) (sml n 98)
      (2^113*ones n) Y).testBit (118*i+113) = true
  · exact Or.inl F
  right
  have N : ¬ ((bad (lvl n (209*2^65) 84) Y).testBit (118*i+113) = true ∨ (small (sml n 98) (2^113*ones n) Y).testBit (118*i+113) = true ∨
      ((small (sml n 108) (2^113*ones n) Y).testBit (118*i+113) = true ∧ (bad (lvl n (216*2^60) 79) Y).testBit (118*i+113) = true) ∨
      ((small (sml n 103) (2^113*ones n) Y).testBit (118*i+113) = true ∧ (bad (lvl n (2^64) 74) Y).testBit (118*i+113) = true)) := by
    intro h
    refine F ?_
    change ((bad (lvl n (209*2^65) 84) Y ||| (small (sml n 98) (2^113*ones n) Y ||| ((small (sml n 108) (2^113*ones n) Y &&&
      bad (lvl n (216*2^60) 79) Y) ||| (small (sml n 103) (2^113*ones n) Y &&& bad (lvl n (2^64) 74) Y)))) &&& (2^113*ones n)).testBit _ = true
    rw [Nat.testBit_and, tb, Bool.and_true]
    exact fl _ _ _ _ _ _ _ h
  simp only [not_or, not_and] at N
  obtain ⟨n1, n2, n3, n4⟩ := N
  have big : 2^98 ≤ (V i).natAbs := by
    by_contra c
    exact n2 (small_bit (by decide) hy lt hi (by constructor <;> omega))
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
  have v112 : (((V i).natAbs : ℕ) : ℝ) ≤ 2^112 := by
    have : (V i).natAbs ≤ 2^112 := by omega
    exact_mod_cast this
  by_cases c1 : (V i).natAbs < 2^108
  · have s1 := small_bit (s := 108) (by decide) hy lt hi (by constructor <;> omega)
    by_cases c2 : (V i).natAbs < 2^103
    · have s2 := small_bit (s := 103) (by decide) hy lt hi (by constructor <;> omega)
      have hh : 74 ≤ h := by
        have : 2^98 < 2^(h+25) := lt_of_le_of_lt big hi'
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
      have := lev _ 74 (by decide) (by norm_num) (n4 s2) h q hh
      refine le_trans ?_ this
      have : (((V i).natAbs : ℕ) : ℝ) ≤ 2^103 := by exact_mod_cast c2.le
      unfold room; push_cast
      calc 208*(((V i).natAbs : ℕ) : ℝ)/2^48 + 2^63 ≤ 208*2^103/2^48 + 2^63 := by gcongr
        _ ≤ _ := by norm_num
    · have hh : 79 ≤ h := by
        have : 2^103 < 2^(h+25) := lt_of_le_of_lt (by omega) hi'
        have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
      have := lev _ 79 (by decide) (by norm_num) (n3 s1) h q hh
      refine le_trans ?_ this
      have : (((V i).natAbs : ℕ) : ℝ) ≤ 2^108 := by exact_mod_cast c1.le
      unfold room; push_cast
      calc 208*(((V i).natAbs : ℕ) : ℝ)/2^48 + 2^63 ≤ 208*2^108/2^48 + 2^63 := by gcongr
        _ ≤ _ := by norm_num
  · have hh : 84 ≤ h := by
      have : 2^108 < 2^(h+25) := lt_of_le_of_lt (by omega) hi'
      have := (Nat.pow_lt_pow_iff_right (by decide)).mp this; omega
    have := lev _ 84 (by decide) (by norm_num) n1 h q hh
    refine le_trans ?_ this
    unfold room; push_cast
    calc 208*(((V i).natAbs : ℕ) : ℝ)/2^48 + 2^63 ≤ 208*2^112/2^48 + 2^63 := by gcongr
      _ ≤ _ := by norm_num

/-- The test of the lanes that the mask `K` selects: far from the midpoints, or `deep` accepts the input. -/
theorem lanes_any (k : ℕ) {V : ℕ → ℤ} {Y K : ℕ} {deep : ℕ → Bool} {m : ℕ} (hy : Fits 118 (2^k) (fun i => (V i + 2^113).toNat) Y)
    (b : ∀ i < 2^k, |V i| < 2^112)
    (h : scan (leaf 208 (2^63) (2^120) deep m) k Y (flags (lvl (2^k) (209*2^65) 84) (lvl (2^k) (216*2^60) 79) (lvl (2^k) (2^64) 74)
      (sml (2^k) 108) (sml (2^k) 103) (sml (2^k) 98) (2^113*ones (2^k)) Y &&& K) 0 = true) :
    ∀ i < 2^k, K.testBit (118*i+113) = true → Far (V i).natAbs ∨ deep (m+i) = true := by
  intro i hi hK
  rcases flag_or_far hy hi b with f | f
  · have Yl : Y < 2^(118*2^k) := by rw [hy.1]; exact pack_lt hy.2
    have fb : (flags (lvl (2^k) (209*2^65) 84) (lvl (2^k) (216*2^60) 79) (lvl (2^k) (2^64) 74)
      (sml (2^k) 108) (sml (2^k) 103) (sml (2^k) 98) (2^113*ones (2^k)) Y &&& K).testBit (118*i+113) = true := by
      rw [Nat.testBit_and, f, hK]; rfl
    have := scan_spec k _ _ 0 Yl h i hi fb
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

/-! ### Rounding -/

/-- No midpoint of 25 bits lies closer than `room d` to `d`. -/
theorem Far.clear {d : ℕ} (F : Far d) {z : ℕ} {J : ℤ} (z0 : 2^24 < z) (z1 : z < 2^25) (odd : z % 2 = 1) : room d ≤ |(d:ℝ) - z*2^J| := by
  have d0 : d ≠ 0 := by have := F.big; omega
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.log2 d - 24 := ⟨_, rfl⟩
  have l1 := Nat.log2_self_le d0
  have l2 := Nat.lt_log2_self (n := d)
  have t0 : 68 ≤ t := by
    have : 92 ≤ Nat.log2 d := (Nat.le_log2 d0).mpr F.big
    omega
  rw [show Nat.log2 d = t+24 by omega] at l1 l2
  have b2 : (d:ℝ) < 2^25*(2:ℝ)^t := by have : (d:ℝ) < ((2^(t+24+1) : ℕ) : ℝ) := by exact_mod_cast l2
                                       push_cast at this; rw [show t+24+1 = t+25 by ring, pow_add] at this; linarith
  have big : (2:ℝ)^68 ≤ 2^t := pow_le_pow_right₀ (by norm_num) t0
  have rt : room d ≤ 2^t/2 := by unfold room; norm_num [-abs_nonneg] at *; linarith
  have z0' : (2:ℝ)^24 + 1 ≤ z := by exact_mod_cast z0
  have z1' : (z:ℝ) + 1 ≤ 2^25 := by exact_mod_cast z1
  have g0 : (0:ℝ) < 2^J := by positivity
  rcases lt_trichotomy J t with c | c | c
  · have g : (2:ℝ)^J ≤ 2^t/2 := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show J ≤ (t:ℤ) - 1 by omega)
      rwa [zpow_sub_one₀ two_ne_zero, zpow_natCast, ← div_eq_mul_inv] at this
    have m : (z:ℝ)*2^J ≤ (2^25-1)*(2^t/2) := mul_le_mul (by linarith) g g0.le (by norm_num)
    have b1 : 2^24*(2:ℝ)^t ≤ d := by have : ((2^(t+24) : ℕ) : ℝ) ≤ d := by exact_mod_cast l1
                                     push_cast at this; rw [pow_add] at this; linarith
    refine le_trans ?_ (le_abs_self _)
    linarith
  · rw [c, zpow_natCast]
    obtain ⟨q, hq⟩ : ∃ q, z = 2*q+1 := ⟨z/2, by omega⟩
    have := F.far t q l1 (by rw [show t+25 = t+24+1 by ring]; exact l2)
    rw [hq]; push_cast; exact this
  · have g : 2*(2:ℝ)^t ≤ 2^J := by
      have := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (t:ℤ) + 1 ≤ J by omega)
      rw [zpow_add_one₀ two_ne_zero, zpow_natCast] at this; linarith
    have m : (2^24+1)*(2*(2:ℝ)^t) ≤ z*2^J := mul_le_mul z0' g (by positivity) (by positivity)
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

theorem near_same {a b : ℝ} {d K : ℕ} (F : Far d) (hK : K ≤ 174) (ha : |a-d| < room d) (hb : |b-d| < room d) {w : BitVec 32}
    (N : Nearest (a/2^K) w) : Nearest (b/2^K) w := by
  have P : (0:ℝ) < 2^K := by positivity
  have big : (2:ℝ)^92 ≤ d := by exact_mod_cast F.big
  refine same_side N fun i => ?_
  rw [lt_div_iff₀ P, lt_div_iff₀ P, div_lt_iff₀ P, div_lt_iff₀ P]
  rcases Stirling.cut_form i with ⟨z, j, z0, z1, o, e⟩ | h
  · have c := F.clear (J := j+K) z0 z1 o
    rw [zpow_add₀ two_ne_zero, zpow_natCast, ← mul_assoc, ← e] at c
    rcases side_of le_rfl (lt_of_lt_of_le ha c) with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · exact .inl ⟨s1, t1⟩
      · linarith
    · rcases side_of le_rfl (lt_of_lt_of_le hb c) with ⟨t1, t2⟩ | ⟨t1, t2⟩
      · linarith
      · exact .inr ⟨s1, t1⟩
  · left
    have t : cut i*2^K ≤ 2^48 := by
      have pk : (2:ℝ)^K ≤ 2^174 := pow_le_pow_right₀ (by norm_num) hK
      calc cut i*2^K ≤ (1/2^126)*2^174 := by
            refine mul_le_mul (h.trans ?_) pk P.le (by positivity)
            gcongr; norm_num
        _ = _ := by norm_num
    have h1 := (abs_lt.mp ha).1
    have h2 := (abs_lt.mp hb).1
    unfold room at h1 h2
    constructor <;> nlinarith

/-- The same for a number of either sign. -/
theorem rounds_same {a b : ℝ} {d : ℤ} {K : ℕ} (F : Far d.natAbs) (hK : K ≤ 174) (ha : |a-d| < room |(d:ℝ)|) (hb : |b-d| < room |(d:ℝ)|)
    {w : BitVec 32} (N : Rounds (a/2^K) w) : Rounds (b/2^K) w := by
  have P : (0:ℝ) < 2^K := by positivity
  have na : ((d.natAbs : ℕ) : ℝ) = |(d:ℝ)| := (AsIfReal.Softsign.abs_int d).symm
  have big : (2:ℝ)^92 ≤ |(d:ℝ)| := by rw [← na]; exact_mod_cast F.big
  rw [← na] at ha hb
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  rw [na] at ha' hb'
  unfold room at ha' hb'
  rcases le_total 0 (d:ℝ) with s | s
  · rw [abs_of_nonneg s] at na big ha' hb'
    have a0 : 0 < a := by nlinarith
    have b0 : 0 < b := by nlinarith
    rcases N with N | N
    · exact .inl ⟨by positivity, near_same F hK (by rw [na] at ha ⊢; exact ha) (by rw [na] at hb ⊢; exact hb) N.2⟩
    · exact absurd N.1 (not_lt.mpr (by positivity))
  · rw [abs_of_nonpos s] at na big ha' hb'
    have a0 : a < 0 := by nlinarith
    have b0 : b < 0 := by nlinarith
    rcases N with N | N
    · exact absurd N.1 (not_lt.mpr (div_neg_of_neg_of_pos a0 P).le)
    · refine .inr ⟨div_neg_of_neg_of_pos b0 P, N.2.1, ?_⟩
      have h := N.2.2
      rw [← neg_div] at h ⊢
      refine near_same F hK ?_ ?_ h
      · rw [na] at ha ⊢; rw [neg_sub_neg, abs_sub_comm]; exact ha
      · rw [na] at hb ⊢; rw [neg_sub_neg, abs_sub_comm]; exact hb

end AsIfReal.TrigSinc
