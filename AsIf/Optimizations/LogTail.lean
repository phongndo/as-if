import AsIf.Float.Binary
import AsIf.Float.IEEE754

/-!
A rounding certificate for the large-argument branches of log Φ and log erfc.
The analytic bounds on the logarithmic correction are separate from this
integer-grid result. All inputs to the certificate are magnitudes.
-/

namespace AsIf.LogTail
open Grid

private theorem coarse (i : Nat) (h : 172 * 8388608 ≤ i) :
    2^157 ∣ value Format.binary32.n i := by
  have he : 157 ≤ i / 8388608 - 1 := by omega
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 he) _

/-- In doubled real units every midpoint relevant at 2^45 or higher is
divisible by 256. This also covers the last cut before overflow. -/
private theorem midpoint (i : Nat) :
    let m := value Format.binary32.n i + value Format.binary32.n (i+1)
    m ≤ 2^46 * 2^149 ∨ ∃ k, m = (256*k)*2^149 := by
  dsimp only
  by_cases h : 172 * 8388608 ≤ i
  · obtain ⟨k,hk⟩ := Nat.dvd_add (coarse i h) (coarse (i+1) (by omega))
    exact .inr ⟨k, by rw [hk, Nat.mul_right_comm]⟩
  · have ha := monotone Format.binary32.nt (show i ≤ 172 * 8388608 by omega)
    have hb := monotone Format.binary32.nt (show i+1 ≤ 172 * 8388608 by omega)
    have hv : value Format.binary32.n (172*8388608) = 2^194 := by decide
    rw [hv] at ha hb
    exact .inl (by omega)

/-- The two leading terms in doubled units are a² and 2a². For binary32
a ≥ 2^23, the spacing becomes 2, 8, and 16 at 2^24, 2^26 and 2^27.
These divisibilities allow successively wider intervals. -/
def Window (a b : Nat) : Prop :=
  b = 36 ∨ (2 ∣ a ∧ b = 40) ∨ (8 ∣ a ∧ b = 64) ∨ (16 ∣ a ∧ b = 256)

theorem gap {a b s : Nat} (h : Window a b) (hs : s = a*a ∨ s = 2*(a*a))
    (k : Nat) : 256*k ≤ s+32 ∨ s+b ≤ 256*k := by
  have sq : a*a % 16 = 0 ∨ a*a % 16 = 1 ∨ a*a % 16 = 4 ∨ a*a % 16 = 9 := by
    have spec : ∀ r : Fin 16, r.val*r.val % 16 = 0 ∨ r.val*r.val % 16 = 1 ∨
        r.val*r.val % 16 = 4 ∨ r.val*r.val % 16 = 9 := by decide
    rw [Nat.mul_mod]
    exact spec ⟨a%16, Nat.mod_lt a (by decide)⟩
  rcases h with h | ⟨ha,h⟩ | ⟨ha,h⟩ | ⟨ha,h⟩
  · omega
  · have h4 : 4 ∣ a*a := Nat.mul_dvd_mul ha ha
    omega
  · have h64 : 64 ∣ a*a := Nat.mul_dvd_mul ha ha
    omega
  · have h256 : 256 ∣ a*a := Nat.mul_dvd_mul ha ha
    omega

/-- Neither leading square can put a binary32 midpoint in the open
correction interval, including at the transition to infinity. -/
theorem separation {a b s : Nat} (ha : 2^23 ≤ a) (hw : Window a b)
    (hs : s = a*a ∨ s = 2*(a*a)) (i : Nat) :
    value Format.binary32.n i + value Format.binary32.n (i+1) ≤ (s+32)*2^149 ∨
    (s+b)*2^149 ≤ value Format.binary32.n i + value Format.binary32.n (i+1) := by
  have hp := Nat.mul_le_mul ha ha
  have lower : 2^46 ≤ s := by omega
  rcases midpoint i with hsmall | ⟨k,hk⟩
  · exact .inl (Nat.le_trans hsmall (Nat.mul_le_mul_right _ (Nat.le_trans lower (Nat.le_add_right _ _))))
  · rw [hk]
    rcases gap hw hs k with hle | hge
    · exact .inl (Nat.mul_le_mul_right _ hle)
    · exact .inr (Nat.mul_le_mul_right _ hge)

/-- For an exact rational magnitude z/d in least-subnormal units, replace
the correction to the leading square by 17 before rounding once. No
binary32 rounding of the square is permitted before this addition. -/
theorem round_eq {a b s d z : Nat} (ha : 2^23 ≤ a) (hw : Window a b)
    (hs : s = a*a ∨ s = 2*(a*a)) (hd : 0 < d)
    (lo : d * ((s+32)*2^149) < 2*z) (hi : 2*z < d * ((s+b)*2^149)) :
    round .binary32 d z = round .binary32 1 ((s+34)*2^148) := by
  have hb : 34 < b := by unfold Window at hw; omega
  have ⟨ba, ca⟩ := round_correct .binary32 hd z
  have ⟨bb, cb⟩ := round_correct .binary32 (by decide : 0 < 1) ((s+34)*2^148)
  have same (i : Nat) (h : i < Format.binary32.inf) :
      i < round .binary32 d z ↔ i < round .binary32 1 ((s+34)*2^148) := by
    rw [ca i h, cb i h, Grid.Above, Grid.Above, ← Nat.left_distrib, Nat.one_mul, Nat.one_mul]
    have sep := separation ha hw hs i
    rcases sep with hle | hge
    · have := Nat.mul_le_mul_left d hle
      omega
    · have := Nat.mul_le_mul_left d hge
      omega
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun h => Nat.lt_irrefl _ ((same _ (Nat.lt_of_lt_of_le h ba)).mp h)
  · exact Nat.le_of_not_gt fun h => Nat.lt_irrefl _ ((same _ (Nat.lt_of_lt_of_le h bb)).mpr h)

/-- Connect the interval result to the actual -17 binary32 word and the
model of one fused instruction. The two finite factors can be (-a,a)
or (a/2,-a). Their exact product is -s/2 in real units. -/
theorem fma_eq {a b s d z x y : Nat} {u v : Int} {su sv : Bool}
    (ha : 2^23 ≤ a) (hw : Window a b) (hs : s = a*a ∨ s = 2*(a*a))
    (hd : 0 < d) (lo : d * ((s+32)*2^149) < 2*z) (hi : 2*z < d * ((s+b)*2^149))
    (hx : Fused.read .binary32 x = .finite u su)
    (hy : Fused.read .binary32 y = .finite v sv)
    (hp : u*v = -(s : Int)*2^297) (nan : Nat) :
    IEEE754.fma .binary32 .rn nan x y 0xc1880000 =
      Format.binary32.pack true (round .binary32 d z) := by
  have hc : Fused.read .binary32 0xc1880000 = .finite (-(17 : Int)*2^149) true := by
    decide
  have eq := round_eq ha hw hs hd lo hi
  have hmid : round .binary32 (2^149) ((s+34)*2^297) =
      round .binary32 1 ((s+34)*2^148) := by
    apply Nat.le_antisymm
    · apply round_mono _ (by decide) (by decide)
      omega
    · apply round_mono _ (by decide) (by decide)
      omega
  simp only [IEEE754.fma, Bool.false_eq_true, ↓reduceIte, hx, hy, hc,
    Fused.Exact.mul, Fused.Exact.scale, IEEE754.addExact, IEEE754.writeMode,
    show Format.binary32.q = 149 by rfl, hp]
  have hn : -(s : Int)*2^297 + -(17 : Int)*2^149 * ↑(2^149 : Nat) =
      -↑((s+34)*2^297 : Nat) := by omega
  rw [hn]
  have neg (zz : Bool) : Fused.negative (-↑((s+34)*2^297 : Nat)) zz = true := by
    simp only [Fused.negative, Bool.or_eq_true, decide_eq_true_eq]
    exact .inl (by omega)
  rw [neg, Int.natAbs_neg, Int.natAbs_natCast, IEEE754.roundMag, hmid, eq]

end AsIf.LogTail
