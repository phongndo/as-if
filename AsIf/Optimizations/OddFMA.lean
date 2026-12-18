import AsIf.Float.Odd
import AsIf.Float.Fused

/-!
Replace a narrow nearest-even FMA with exact widening, two wide FMAs
rounded in opposite directions, a low-bit select and one nearest-even
narrowing. Every finite result bit, including the zero sign, is observed.
NaN encodings are arbitrary. Gradual underflow; no observable exceptions.
-/

namespace AsIf.Odd
open Grid Fused
variable {f g : Format}

def widen (h : Extension f g) (nan x : Nat) :=
  let i := x % f.sign
  let s := decide (f.sign ≤ x)
  if f.inf < i then nan
  else if i = f.inf then g.pack s g.inf
  else g.pack s (round g 1 (2^h.gap * value f.n i))

def shrink (h : Extension f g) (nan x : Nat) :=
  let i := x % g.sign
  let s := decide (g.sign ≤ x)
  if g.inf < i then nan
  else if i = g.inf then f.pack s f.inf
  else f.pack s (round f (2^h.gap) (value g.n i))

theorem read_widen (h : Extension f g) {nan : Nat} (hn : g.inf < nan % g.sign) (x : Nat) :
    read g (widen h nan x) = (read f x).scale h.gap := by
  let i := x % f.sign
  by_cases big : f.inf < i
  · simp [widen, Fused.read, hn, show f.inf < x % f.sign from big, Exact.scale]
  by_cases inf : i = f.inf
  · simp only [widen, show x % f.sign = f.inf from inf, Nat.lt_irrefl, ↓reduceIte]
    rw [read_pack _ g.room]
    simp [Fused.read, show x % f.sign = f.inf from inf, Exact.scale]
  obtain ⟨j, b, v⟩ := point h (show i < f.inf by omega)
  have small : j < g.inf := by have := g.endpoint; omega
  have eq : round g 1 (2^h.gap * value f.n i) = j := by
    simpa [v] using round_exact g (by decide : 0 < 1) (Nat.le_of_lt small)
  unfold i at big inf v eq
  simp only [widen, big, inf, eq, ↓reduceIte]
  rw [read_pack _ (Nat.lt_trans small g.room)]
  simp only [Fused.read, inf, big, Nat.ne_of_lt small, Nat.not_lt.mpr (Nat.le_of_lt small),
    Exact.scale, v, ↓reduceIte]
  split <;> simp [Int.mul_neg, Int.mul_comm]

private theorem neg_scale (q : Nat) (v : Int) (s : Bool) :
    negative (v * ↑(2^q : Nat)) s = negative v s := by
  have pos : (0 : Int) < ↑(2^q : Nat) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have neg : v * ↑(2^q : Nat) < 0 ↔ v < 0 := by
    simpa only [Int.zero_mul] using Int.mul_lt_mul_right pos (b := v) (c := 0)
  simp only [negative, neg, Int.mul_eq_zero, Int.ne_of_gt pos, or_false]

private theorem mul_scale (q : Nat) (a b : Exact) :
    (a.scale q).mul (b.scale q) = (a.mul b).scale (q+q) := by
  have nz : (↑(2^q : Nat) : Int) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))
  cases a <;> cases b <;> simp only [Exact.scale, Exact.mul, neg_scale, Int.mul_eq_zero,
    nz, or_false, Nat.pow_add, Int.natCast_mul, Exact.finite.injEq, and_true]
  all_goals first | (split <;> rfl) | ac_rfl

private theorem twice (q d : Nat) (a : Exact) :
    (a.scale d).scale (q+d) = (a.scale q).scale (d+d) := by
  cases a <;> simp [Exact.scale, Nat.pow_add]
  ac_rfl

private theorem add_scale (q : Nat) (m : Mode) (a b : Exact) :
    (a.scale q).add m (b.scale q) = (a.add m b).scale q := by
  cases a <;> cases b <;> simp only [Exact.scale, Exact.add, neg_scale, Int.add_mul]
  split <;> rfl

/-- Upward rounding on the product grid. The sign rule for an exact
zero sum agrees with nearest rounding, including −0 + −0. -/
def writeUp (g : Format) (nan : Nat) : Exact → Nat
  | .nan => nan
  | .infinity s => g.pack s g.inf
  | .finite v z =>
    let s := negative v z
    g.pack s (if s then lower g v.natAbs else upper g v.natAbs)

def fmaUp (g : Format) (nan : Nat) (a b c : Exact) :=
  writeUp g nan ((a.mul b).add .nearest (c.scale g.q))

theorem up_bound {nan : Nat} (hn : nan < 2*g.sign) (a : Exact) :
    writeUp g nan a < 2*g.sign := by
  have := g.room
  cases a with
  | nan => exact hn
  | infinity s => simp only [writeUp, Format.pack]; split <;> omega
  | finite v z =>
    have : lower g v.natAbs ≤ g.last := (down_correct g.nt g.q g.last v.natAbs).1
    have : upper g v.natAbs ≤ g.last+1 := (up_correct g.nt g.q g.last v.natAbs).1
    have := g.endpoint
    simp only [writeUp, Format.pack]
    split <;> omega

def viaWide (h : Extension f g) (n₀ n₁ n₂ nan a b c : Nat) :=
  let ext x := read g (widen h n₀ x)
  let lo := fma g .downward n₁ (ext a) (ext b) (ext c)
  let hi := fmaUp g n₂ (ext a) (ext b) (ext c)
  shrink h nan (pick lo hi)

private theorem parity (h : Extension f g) (s : Bool) (i : Nat) :
    g.pack s i % 2 = i%2 := by
  cases s <;> simp [Format.pack, Nat.add_mod, h.sign]

private theorem shrink_pack (h : Extension f g) (nan : Nat) (s : Bool)
    {m : Nat} (hm : m ≤ g.last) :
    shrink h nan (g.pack s m) = f.pack s (round f (2^h.gap) (value g.n m)) := by
  have lt : m < g.inf := by have := g.endpoint; omega
  have ⟨a, b⟩ := Format.packed s (Nat.lt_trans lt g.room)
  simp only [shrink, a, b, Nat.not_lt.mpr (Nat.le_of_lt lt), Nat.ne_of_lt lt, ↓reduceIte]

private theorem selected (h : Extension f g) (z : Nat) (s : Bool) :
    pick (g.pack s (if s then upper g z else lower g z))
         (g.pack s (if s then lower g z else upper g z)) = g.pack s (odd g z) := by
  cases s
  · simp only [pick, parity h, Bool.false_eq_true, ↓reduceIte, odd]
    split <;> rfl
  · rw [← reversed g z]
    simp only [pick, parity h, ↓reduceIte]
    split <;> rfl

private theorem finite_select (h : Extension f g) (n₁ n₂ nan : Nat)
    (v : Int) (lo hi : Bool) :
    shrink h nan (pick
      (write g .downward n₁ ((Exact.finite v lo).scale (h.gap+h.gap)))
      (writeUp g n₂ ((Exact.finite v hi).scale (h.gap+h.gap)))) =
        write f .nearest nan (.finite v hi) := by
  have same : pick
      (write g .downward n₁ ((Exact.finite v lo).scale (h.gap+h.gap)))
      (writeUp g n₂ ((Exact.finite v hi).scale (h.gap+h.gap))) =
      g.pack (negative v hi) (odd g (v.natAbs * 2^(h.gap+h.gap))) := by
    simp only [write, writeUp, Exact.scale, neg_scale, magnitude, Int.natAbs_mul,
      Int.natAbs_natCast]
    by_cases eq : v = 0
    · have up0 : upper g 0 = 0 := (up_zero g.nt g.q g.last 0).mpr rfl
      have dn0 : lower g 0 = 0 := by have := neighbors g 0; omega
      simp only [eq, negative, Int.natAbs_zero, Nat.zero_mul]
      change pick (g.pack _ (if _ then upper g 0 else lower g 0))
        (g.pack _ (if _ then lower g 0 else upper g 0)) = _
      simp [odd, dn0, up0, pick, parity h]
    · have e : negative v lo = negative v hi := by simp [negative, eq]
      rw [e]
      exact selected h _ _
  rw [same, shrink_pack h _ _ (finite h.last _), round_odd]
  rfl

private theorem finish (h : Extension f g) {n₁ n₂ : Nat}
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign)
    (nan : Nat) (p c : Exact) :
    shrink h nan (pick
      (write g .downward n₁ ((p.add .downward c).scale (h.gap+h.gap)))
      (writeUp g n₂ ((p.add .nearest c).scale (h.gap+h.gap)))) =
        write f .nearest nan (p.add .nearest c) := by
  have bad : shrink h nan (pick n₁ n₂) = nan := by
    unfold pick; split <;> simp [shrink, h₁, h₂]
  have inf (s : Bool) : shrink h nan (pick (g.pack s g.inf) (g.pack s g.inf)) =
      f.pack s f.inf := by
    have ⟨a,b⟩ := Format.packed s g.room
    simp [pick, shrink, a, b]
  cases p <;> cases c <;> simp only [Exact.add]
  all_goals
    first
    | exact bad
    | exact inf _
    | exact finite_select h n₁ n₂ nan _ _ _
    | split <;> first | exact bad | exact inf _

theorem scaled (h : Extension f g) {n₁ n₂ : Nat}
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign) (nan : Nat) (a b c : Exact) :
    shrink h nan (pick
      (fma g .downward n₁ (a.scale h.gap) (b.scale h.gap) (c.scale h.gap))
      (fmaUp g n₂ (a.scale h.gap) (b.scale h.gap) (c.scale h.gap))) =
      fma f .nearest nan a b c := by
  simp only [fma, fmaUp, mul_scale, h.units, twice, add_scale]
  exact finish h h₁ h₂ nan _ _

/-- All input words and arbitrary choices of the wide NaN result.
The same final NaN choice is allowed by the narrow source operation. -/
theorem correct (h : Extension f g) {n₀ n₁ n₂ : Nat} (h₀ : g.inf < n₀ % g.sign)
    (h₁ : g.inf < n₁ % g.sign) (h₂ : g.inf < n₂ % g.sign) (nan a b c : Nat) :
    viaWide h n₀ n₁ n₂ nan a b c =
      fma f .nearest nan (read f a) (read f b) (read f c) := by
  simp only [viaWide, read_widen h h₀]
  exact scaled h h₁ h₂ nan _ _ _

end AsIf.Odd
