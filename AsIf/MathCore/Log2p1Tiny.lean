import AsIf.MathCore.ErffTiny

/-!
Arguments below `2^-51`: `log2p1f` rounds `x*log2 e`, as `erff` rounds `2/√π*x` in `ErffTiny`. With
`x = M/2^(23+K)` one sweep of `M` covers every `K`: the product has to stay away from all multiples of `2^-24`
(of `2^-23` from `cross` on). The units are `2^-161`. Written with `.local/verify/log/p1tiny.py`.
-/

namespace AsIf.Log2p1
open MathCore EFT EFT.Lane Alg Packed Sweep Poly
open Erf (Band)
open Cell (forceInts forceInts_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 6000
set_option Elab.async false

/-- `log2 e` as the C code stores it. -/
def log2eDF : DF := ⟨0x3fb8aa3b#32, 0x32a57060#32⟩

/-- `log2 e` in units of `2^-98`, rounded to nearest. -/
def kap : Nat := 457208308632296105610550703747

/-- `M*rate` is `log2 e*M/2^23` in units of `2^-161`. -/
def rate : Nat := kap*2^40

/-- The product of the stored constant with the significand `M/2^23`. -/
def tinyProd (M : Nat) : DF := asif_df_mul_f log2eDF (BitVec.ofNat 32 (0x3f800000 + (M - 2^23)))

/-- The product reaches 2 at this significand. -/
def cross : Nat := 11629080

/-- The odd multiples of `2^-h` and, after a shift, the even ones. -/
def tinies : List (Band × Bool) := [
  (⟨8388608, 3240472, 24, 15, 4, 141, 34139371577168461825, 59575864390608925729520353281, [10975455]⟩, false),
  (⟨8388608, 3240472, 24, 15, 4, 141, 34139371577168461825, 59575864390608925729520353281, [10557376]⟩, true),
  (⟨11629080, 5148136, 23, 15, 4, 141, 138778167847341195265, 59575864390608925729520353281, [13614799]⟩, false),
  (⟨11629080, 5148136, 23, 15, 4, 141, 138778167847341195265, 59575864390608925729520353281, [16672222]⟩, true)]

def tinyLine (h : Nat) (even : Bool) : List Int := [cond even (2^(161-h)) 0, rate, 0, 0]

noncomputable def tinyClear (u : Band × Bool) : Bool :=
  Nat.beq u.1.e 141 && Nat.beq u.1.D (24640*2^81+1) && forceInts (tinyLine u.1.h u.2) fun L => u.1.clear L 161 0

/-- `Erf.TinySide` with ties in both directions: a tie rounds down when `z % 4 = 1` and up when `z % 4 = 3`. -/
def TieSide (V P H : Int) (s : Nat) (z : Int) : Prop :=
  (z*2^s*H < V ∧ z*2^s*H + 2^111 ≤ P) ∨ (V < z*2^s*H ∧ P + 2^111 ≤ z*2^s*H) ∨
    (V = z*2^s*H ∧ z%4 = 1 ∧ P + 2^111 ≤ z*2^s*H) ∨ (V = z*2^s*H ∧ z%4 = 3 ∧ z*2^s*H + 2^111 ≤ P)

/-- `Erf.tinyInside`, where the exact value may also lie above a tie. -/
def tieInside (V P H : Int) : Bool :=
  let q := V/H
  decide (P + 2^111 ≤ (q+1)*H) &&
    ((decide (q*H < V) && decide (q*H + 2^111 ≤ P)) ||
      (decide (V = q*H) && decide ((q-1)*H + 2^111 ≤ P) &&
        ((decide (P + 2^111 ≤ q*H) &&
            (List.range 160).all fun s => decide (q % 2^s ≠ 0) || decide (q/2^s % 2 = 0) || decide (q/2^s % 4 = 1)) ||
          (decide (q*H + 2^111 ≤ P) &&
            (List.range 160).all fun s => decide (q % 2^s ≠ 0) || decide (q/2^s % 2 = 0) || decide (q/2^s % 4 = 3)))))

theorem tieInside_sound {V P H : Int} (H0 : 0 < H) (h : tieInside V P H = true) {s : Nat} (hs : s < 160) {z : Int}
    (hz : z % 2 = 1) : TieSide V P H s z := by
  unfold tieInside at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨up, h⟩ := h
  have down := Int.ediv_mul_le V (show H ≠ 0 by omega)
  have lt := Int.lt_ediv_add_one_mul_self V H0
  generalize V/H = q at *
  unfold TieSide
  have p0 : (2:Int)^s ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp (Nat.pow_pos (n := s) (show 0 < 2 by decide))
  generalize hn : z*2^s = n
  have mono {a b : Int} (h : a ≤ b) : a*H ≤ b*H := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt H0)
  rcases Int.lt_trichotomy n q with c | c | c
  · left
    have := mono (show n ≤ q-1 by omega)
    have e : (q-1)*H = q*H - H := by grind
    rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, -⟩
    · omega
    · omega
  · subst c
    rcases h with h | ⟨⟨h1, h2⟩, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩
    · exact .inl h
    · right; right; left
      refine ⟨h1, ?_, h3⟩
      have := h4 s hs
      rw [← hn, Int.mul_emod_left, Int.mul_ediv_cancel _ p0] at this
      rcases this with (h | h) | h
      · exact absurd rfl h
      · omega
      · exact h
    · right; right; right
      refine ⟨h1, ?_, h3⟩
      have := h4 s hs
      rw [← hn, Int.mul_emod_left, Int.mul_ediv_cancel _ p0] at this
      rcases this with (h | h) | h
      · exact absurd rfl h
      · omega
      · exact h
  · right; left
    have := mono (show q+1 ≤ n by omega)
    omega

noncomputable def tinyRun (u : Band × Bool) (M : Nat) : Bool :=
  Nat.ble (u.1.lo+u.1.n) M || dfMulWordF log2eDF (BitVec.ofNat 32 (0x3f800000 + (M - 2^23))) fun r =>
  forceInt ((val r.hi + val r.lo)*2^12) fun V => forceInt (rate*M : Nat) fun P => tieInside V P (2^(161-u.1.h))

theorem tiny_clear : (tinies.all tinyClear) = true := by decide +kernel
theorem tiny_runs : (tinies.all fun u => u.1.skip.all (tinyRun u)) = true := by decide +kernel

/-- Every boundary is on the same side of the unrounded product and of the exact value. -/
theorem tiny_side {M : Nat} (lo : 2^23 ≤ M) (hi : M < 2^24)
    (near : ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12 - (rate*M : Nat)).natAbs ≤ 24640*2^101) {s : Nat}
    (hs : s < 160) {z : Int} (hz : z % 2 = 1) :
    TieSide ((val (tinyProd M).hi + val (tinyProd M).lo)*2^12) (rate*M : Nat) (if M < cross then 2^137 else 2^138) s z := by
  obtain ⟨u, hu, h1, h2, h3, h4⟩ : ∃ u ∈ tinies, u.1.lo ≤ M ∧ M < u.1.lo+u.1.n ∧
      (2:Int)^(161-u.1.h) = (if M < cross then 2^137 else 2^138) ∧ u.2 = decide (0 < s) := by
    unfold cross
    rcases Nat.lt_or_ge M 11629080 with c | c <;> rcases Nat.eq_zero_or_pos s with d | d
    · exact ⟨_, .head _, by change 8388608 ≤ M; omega, by change M < 8388608+3240472; omega,
        (ite_eq_left c).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.head _), by change 8388608 ≤ M; omega, by change M < 8388608+3240472; omega,
        (ite_eq_left c).symm, (decide_eq_true d).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), by change 11629080 ≤ M; omega, by change M < 11629080+5148136; omega,
        (ite_eq_right (by omega)).symm, (decide_eq_false (by omega)).symm⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by change 11629080 ≤ M; omega,
        by change M < 11629080+5148136; omega, (ite_eq_right (by omega)).symm, (decide_eq_true d).symm⟩
  rw [← h3]
  have H0 : (0:Int) < 2^(161-u.1.h) := by exact_mod_cast Nat.pow_pos (n := 161-u.1.h) (show 0 < 2 by decide)
  by_cases mem : M ∈ u.1.skip
  · have r := List.all_eq_true.mp (List.all_eq_true.mp tiny_runs u hu) M mem
    unfold tinyRun at r
    rw [show Nat.ble (u.1.lo+u.1.n) M = false by rw [Bool.eq_false_iff]; intro b; have := Nat.le_of_ble_eq_true b; omega,
      Bool.false_or, dfMulWordF_eq, forceInt_eq, forceInt_eq] at r
    exact tieInside_sound H0 r hs hz
  · have c := List.all_eq_true.mp tiny_clear u hu
    simp only [tinyClear, forceInts_eq, Bool.and_eq_true, Nat.beq_eq] at c
    obtain ⟨⟨e, d⟩, c⟩ := c
    obtain ⟨y, y1, y2⟩ : ∃ y : Int, y%2 = 1 ∧ y = z*2^s + (if u.2 then 1 else 0) := by
      refine ⟨_, ?_, rfl⟩
      rw [h4]
      rcases Nat.eq_zero_or_pos s with rfl | p
      · simpa using hz
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' p
        rw [decide_eq_true p, ite_eq_left rfl, Int.pow_succ, ← Int.mul_assoc]
        omega
    have far := Band.clear_sound c h1 h2 mem y1
    have ev : eval (tinyLine u.1.h u.2) ((M:Int)-0) = (rate*M : Nat) + (if u.2 then (2:Int)^(161-u.1.h) else 0) := by
      unfold tinyLine
      simp only [eval]
      cases u.2 <;> simp <;> grind
    rw [ev, e, d, show 161-141 = 20 by decide, y2] at far
    generalize (val (tinyProd M).hi + val (tinyProd M).lo)*2^12 = V at *
    generalize ((rate*M : Nat) : Int) = P at *
    generalize (2:Int)^(161-u.1.h) = H at *
    unfold TieSide
    generalize z*2^s = n at *
    have far : (24640*2^81+1)*2^20 ≤ (P - n*H).natAbs := by
      cases hb : u.2
      · simpa [hb] using far
      · simp only [hb, ↓reduceIte] at far
        rwa [show P + H - (n+1)*H = P - n*H by grind] at far
    generalize n*H = B at *
    omega

/-- The branch for `|x| < 2^-51`: the sign of `x` on the scaled product. -/
def tinyOf (x : W) : W :=
  (x &&& 0x80000000#32) ||| asif_mc_scale_df_pow2 (asif_df_mul_f log2eDF (Sincos.splitOf (x &&& 0x7fffffff#32)).1)
    (Sincos.splitOf (x &&& 0x7fffffff#32)).2

end AsIf.Log2p1
