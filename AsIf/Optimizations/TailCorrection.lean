import AsIf.Optimizations.ShiftedLog

/-!
Uniform bounds for ln(z) in the two large Gaussian tails. The normalizer
is √π or √(2π), and z is the normalizer times the argument magnitude
divided by the normalized Laplace fraction. All estimates hold for
every sufficiently late rational approximant of the same specification
as ShiftedLog. No per-input transcendental evaluation is needed.
-/

namespace AsIf.TailCorrection
open ExpCut ExpExpr ActivationBoundary

def normalizer : Box := ⟨⟨3,2⟩,⟨8,3⟩⟩
def fraction : Box := ⟨⟨3,4⟩,⟨1,1⟩⟩
def arguments (u : Nat) : Box := ⟨⟨2^23,1⟩,⟨u,1⟩⟩
def correction (u : Nat) : Box := times (times normalizer (arguments u)) (invert fraction)

/-- The same bounds apply to both normalization factors. -/
private def fits (e : Expr) (b : Box) : Bool :=
  match bounds (2^96) 32 e with
  | none => false
  | some v => decide (0 < b.lo.d ∧ 0 < b.hi.d ∧ b.lo.n * v.lo.d ≤ v.lo.n * b.lo.d ∧
      v.hi.n * b.hi.d ≤ b.hi.n * v.hi.d)

theorem norm_bound {e : Expr} (h : e = .root Gaussian.pi ∨
    e = .root (.times (.rat 2 1) Gaussian.pi)) {j : Nat} (hj : 32 ≤ j) :
    Contains normalizer (eval j e) := by
  have ok : fits e normalizer := by rcases h with rfl|rfl <;> decide +kernel
  unfold fits at ok
  split at ok
  · contradiction
  · rename_i b hb
    have c := sound (Nat.pow_pos (by decide)) hj hb
    obtain ⟨hl,hu,low,high⟩ := of_decide_eq_true ok
    exact ⟨hl,hu,c.p,chain c.l low c.left,chain c.u c.right high⟩

theorem fraction_bound {p q j : Nat} (hq : 0 < q) (hp : 3*p ≤ q) (hj : 1 ≤ j) :
    Contains fraction (eval j (.fraction p q)) := by
  obtain ⟨hl,hu,lo,hi⟩ := NormalTail.enclosure hq p 0 hj
  have a : le fraction.lo (NormalTail.ends p q 0 1).1 := by
    change 3 * (q*1 + 1*p*1) ≤ q*1 * 4
    omega
  have b : le (NormalTail.ends p q 0 1).2 fraction.hi := by
    change q*1*1 ≤ 1*(q*1 + 1*p*0)
    omega
  exact ⟨by decide,by decide,(NormalTail.valid hq p 0 j).1,chain hl a lo,chain hu hi b⟩

def body (norm : Expr) (m p q : Nat) :=
  ratio (.times norm (.rat m scale32)) (.fraction p q)

theorem uniform {m p q a u : Nat} {norm : Expr}
    (hn : norm = .root Gaussian.pi ∨ norm = .root (.times (.rat 2 1) Gaussian.pi))
    (hm : m = a * scale32) (ha : 2^23 ≤ a) (hu : a ≤ u) (hq : 0 < q) (hp : 3*p ≤ q)
    {j : Nat} (hj : 32 ≤ j) : Contains (correction u) (eval j (body norm m p q)) := by
  have x : Contains (arguments u) (eval j (.rat m scale32)) := by
    refine ⟨show 0 < 1 by decide,show 0 < 1 by decide,show 0 < scale32 by decide,?_,?_⟩
    · change 2^23 * scale32 ≤ m * 1
      rw [Nat.mul_one,hm]
      exact Nat.mul_le_mul_right _ ha
    · change m * 1 ≤ u * scale32
      rw [Nat.mul_one,hm]
      exact Nat.mul_le_mul_right _ hu
  have f := fraction_bound hq hp (show 1 ≤ j by omega)
  exact ((norm_bound hn hj).times x).times (f.invert (by decide))

/-- Concrete range endpoints for a and for twice the log correction. -/
def ranges (u b : Nat) := (u = 2^24 ∧ b = 36) ∨ (u = 2^26 ∧ b = 40) ∨
    (u = 2^27 ∧ b = 64) ∨ (u = 2^128 ∧ b = 256)

def asRat (a : Ratio) := Expr.rat a.n a.d

private theorem low (u : Nat) : separated (.exp 32 2) (asRat (correction u).lo) := by
  change separated (.exp 32 2) (asRat (correction 0).lo)
  exact checked (B := 2^96) (k := 32) (by decide) (by decide +kernel)

private theorem high {u b : Nat} (h : ranges u b) :
    separated (asRat (correction u).hi) (.exp b 2) := by
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    exact checked (B := 2^96) (k := 32) (by decide) (by decide +kernel)

theorem bound {u b : Nat} {e : Expr} (h : ranges u b)
    (hw : ∀ j ≥ 32, Contains (correction u) (eval j e)) :
    separated (.exp 32 2) e ∧ separated e (.exp b 2) := by
  constructor
  · obtain ⟨a,c,k,ha,hc,gap,run⟩ := low u
    refine ⟨a,c,max k 32,ha,hc,gap,fun j hj => ?_⟩
    obtain ⟨hp,hd,lo,hi⟩ := run j (by omega)
    have w := hw j (by omega)
    exact ⟨hp,w.p,lo,chain hd hi w.left⟩
  · obtain ⟨a,c,k,ha,hc,gap,run⟩ := high h
    refine ⟨a,c,max k 32,ha,hc,gap,fun j hj => ?_⟩
    obtain ⟨hd,hp,lo,hi⟩ := run j (by omega)
    have w := hw j (by omega)
    exact ⟨w.p,hp,chain hd w.right lo,hi⟩

end AsIf.TailCorrection
