import AsIf.MathCore.TgammaDrive
import AsIf.MathCore.TgammaEval

/-!
One check for each family of inputs of `tgammaf`: the sweep, the size of its bounds, and the listed inputs one by one.
-/

namespace AsIf.Tgamma
open Sweep Poly
set_option exponentiation.threshold 3000

variable {α β : Type}

/-! ### The families without a pole, and the poles together -/

/-- One binade of `|Γ(±d)|`, for `d` from `2^-s` on. -/
noncomputable def edgeRun (neg : Bool) (s : Nat) (h : Plain) : Bool :=
  h.fits 22 (119-s) && h.third && edge neg s fun l e => h.run l e

/-- `Γ` on `[1,2)`. -/
noncomputable def firstRun (h : Plain) : Bool := h.fits 22 119 && h.third && part 1 0 25 (ref false) 0 fun l e => h.run l e

/-- `Γ(rs.length+2+d)`; `rs` are the shifts of the steps from 2 on. -/
noncomputable def highRun (rs : List Nat) (ν : Nat) (h : Plain) : Bool :=
  Nat.ble rs.sum (120+rs.length) && h.fits ν (120+rs.length-rs.sum) && !h.third &&
  part 1 0 25 (ref false) 0 fun l e => climb rs 5 l e fun l e => h.run l e

/-- The rings below `2^s` for the poles `-1, -2, ...` with their `g` and `need`. -/
noncomputable def ringsRun (neg : Bool) (S : List (Nat × Nat)) (s : Nat) (R : List Ring) : Bool :=
  S.all (fun p => Nat.ble 3 p.1 && Nat.ble p.1 24) && root neg false fun l e => branches neg S 0 l e fun B => rings R s B

/-- `c` rings from the number `a` on. -/
noncomputable def ringsOk (neg : Bool) (S : List (Nat × Nat)) (R : List Ring) (a c : Nat) : Bool := ringsRun neg S (R.length-a) ((R.drop a).take c)

def noRing : Ring := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩

/-! ### The listed inputs -/

/-- The results of `f` on the members of a list and their places. -/
def walk (f : Nat → α → List β) : Nat → List α → List β
  | _, [] => []
  | i, a::l => f i a ++ walk f (i+1) l

theorem mem_walk {f : Nat → α → List β} {b : β} (d : α) : ∀ {l : List α} {i j : Nat}, j < l.length → b ∈ f (i+j) (l.getD j d) → b ∈ walk f i l
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _::_, _, 0, _, h => List.mem_append.mpr (.inl h)
  | _::l, i, j+1, h, m => List.mem_append.mpr (.inr (mem_walk d (l := l) (i := i+1) (j := j) (Nat.lt_of_succ_lt_succ h)
      (by rw [Nat.add_right_comm i 1 j]; exact m)))

/-- The listed inputs of a node: the function and the number. -/
def skipHits (k : Nat) (S : List Skips) : List (Nat × Nat) :=
  walk (fun i l => l.flatMap fun p => p.2.map fun j => (p.1, i*2^k+j)) 0 S

theorem mem_skipHits {k : Nat} {S : List Skips} {q n : Nat} {l : List Nat} (h : (q, l) ∈ S.getD (n/2^k) []) (m : n%2^k ∈ l) : (q, n) ∈ skipHits k S := by
  have b : n/2^k < S.length := by
    refine Nat.lt_of_not_le fun c => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none c] at h
    exact absurd h List.not_mem_nil
  refine mem_walk [] b ?_
  rw [Nat.zero_add]
  exact List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, m, by rw [Nat.mul_comm, Nat.div_add_mod]⟩⟩

def Plain.hits (h : Plain) : List Nat := walk (fun a p => (skipHits h.k p.2).map fun r => a*2^(h.γ₂+1+h.k) + r.2) h.a₀ h.S

/-- The numbers of the parts. -/
def Plain.from (h : Plain) : Nat := h.a₀*2^(h.γ₂+1+h.k)
def Plain.to (h : Plain) : Nat := (h.a₀+h.S.length)*2^(h.γ₂+1+h.k)

theorem Plain.covers {h : Plain} {N : Nat} (lo : h.from ≤ N) (hi : N < h.to) : h.Covers N :=
  ⟨(Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr lo, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hi⟩

/-- The members of the list cover the numbers from `lo` to `hi`. -/
def chain : Nat → List Plain → Nat → Bool
  | lo, [], hi => Nat.ble hi lo
  | lo, h::l, hi => Nat.beq h.from lo && chain h.to l hi

theorem chain_mem : ∀ {l : List Plain} {lo hi N : Nat}, chain lo l hi = true → lo ≤ N → N < hi → ∃ h ∈ l, h.Covers N
  | [], _, _, _, c, a, b => absurd (Nat.le_trans (Nat.ble_eq.mp c) a) (Nat.not_le_of_lt b)
  | h::l, lo, hi, N, c, a, b => by
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at c
    by_cases t : N < h.to
    · exact ⟨h, List.mem_cons_self, h.covers (c.1 ▸ a) t⟩
    · obtain ⟨h', m, q⟩ := chain_mem c.2 (Nat.le_of_not_lt t) b
      exact ⟨h', List.mem_cons_of_mem _ m, q⟩

theorem pair_all {P : α → Prop} {a b : α} (ha : P a) (hb : P b) : ∀ h ∈ [a, b], P h := fun _ m => by
  cases m with
  | head => exact ha
  | tail _ m => cases m with
    | head => exact hb
    | tail _ m => cases m

/-! ### The errors, in thousandths of `2^-48` -/

/-- `need` covers the error `milli` and the error of the model. -/
def enough (milli need : Nat) : Bool := Nat.ble (4096*milli + 3000) (1000*need) && Nat.ble need (2^30)

def leftMilli : Nat → Nat
  | 0 => 0
  | 1 => 20980
  | n+2 => 10900 + 2002*n

/-- The sine for `|r| ≤ (8+j)/64`, and for `1/2-|r| ≤ (j+1)/32`. -/
def sinMilli : List Nat := [9922, 10122, 10422, 10882, 11652, 13012, 15512, 20282, 29482]
def cosMilli : List Nat := [1130, 1400, 1910, 2940, 5840, 16800, 64580, 284770]

def bits (n : Nat) : Nat := cond (Nat.beq n 0) 0 (Nat.log2 n + 1)

/-- The inputs next to `-k` are `-k ± M/2^g`. -/
def grid (neg : Bool) (k : Nat) : Nat := 24 - bits (cond neg k (k-1))

/-- The error on a side of the pole `-k` without the sine. -/
def sideMilli (neg : Bool) (k : Nat) : Nat := leftMilli (cond neg (k+1) k) + 13412

/-! ### The checks -/

/-- A part of the binade from `2^-s` on. -/
noncomputable def edgeOk (neg : Bool) (s : Nat) (h : Plain) : Bool :=
  edgeRun neg s h && h.S.all (fun p => enough (cond (neg || Nat.beq s 1) 22980 16980) p.1) && h.hits.all fun N => pointOk ⟨0, neg, 0, 23+s, 2^23+N⟩

/-- A part of `[1,2)`. -/
noncomputable def firstOk (h : Plain) : Bool :=
  firstRun h && h.S.all (fun p => enough 16980 p.1) && h.hits.all fun N => pointOk ⟨2, false, 0, 23, 2^23+N⟩

def steps : List Nat := (List.range 33).map fun i => Nat.log2 (2*i+5)

/-- `Γ` on `[n+2,n+3)`; above 35.04 it overflows. -/
noncomputable def highOk (n : Nat) (h : Plain) : Bool :=
  highRun (steps.take n) (23 - bits (n+2)) h && chain 0 [h] (2^(24 - bits (n+2))) && h.S.all (fun p => enough (leftMilli (n+2)) p.1) &&
  h.hits.all fun N => Nat.beq n 33 && Nat.ble 10512 N || pointOk ⟨1, false, n, 24 - bits (n+2), N⟩

noncomputable def farOk (h : Side) : Bool :=
  h.runFar && Nat.beq h.g (grid h.neg h.k) && Nat.ble 3 h.far.γ₁ && chain 0 [h.far] (2^(h.g-2)) &&
  (List.range (2^h.far.γ₁)).all (fun a => enough (cosMilli.getD (7 - a/2^(h.far.γ₁-3)) 0 + sideMilli h.neg h.k) (h.far.S.getD a (0, [])).1) &&
  h.far.hits.all fun N => pointOk ⟨0, h.neg, h.k, h.g, 2^(h.g-2)+N⟩

noncomputable def midOk (h : Side) : Bool :=
  h.runMid && Nat.beq h.g (grid h.neg h.k) && Nat.ble 3 h.mid.γ₁ && chain 0 [h.mid] (2^(h.g-3)) &&
  (List.range (2^h.mid.γ₁)).all (fun a => enough (sinMilli.getD (a/2^(h.mid.γ₁-3) + 1) 0 + sideMilli h.neg h.k) (h.mid.S.getD a (0, [])).1) &&
  h.mid.hits.all fun N => pointOk ⟨0, h.neg, h.k, h.g, 2^(h.g-3)+N⟩

/-- The sides of the poles `-1, ..., -K` with the bounds of the rings. -/
def ringSides (neg : Bool) (K : Nat) : List (Nat × Nat) :=
  (List.range K).map fun i => (grid neg (i+1), (4096*(9922 + sideMilli neg (i+1)) + 3999)/1000)

/-- The listed inputs of the rings from `s-1` down. -/
def ringHits (neg : Bool) (s : Nat) (R : List Ring) : List Spot :=
  walk (fun i h => (skipHits h.k h.S).map fun r => ⟨0, neg, r.1+1, grid neg (r.1+1), 2^(s-1-i)+r.2⟩) 0 R

/-- The binades `2^-s` of `|x|`, `c` of them from `a` on, for both signs. Below `2^-26` the tests of the code need less. -/
def binades (a c : Nat) : List Binade := (List.range c).map (fun i => ⟨false, a+i, cond (Nat.ble (a+i) 26) 69635 2048⟩) ++
  (List.range c).map (fun i => ⟨true, a+i, cond (Nat.ble (a+i) 26) 94211 2048⟩)

/-- The listed input `(q, n)` of the blocks from `i` on. -/
def polarSpot (a c i : Nat) (r : Nat × Nat) : Spot := ⟨0, Nat.ble c r.1, 0, 23 + (a + r.1%c), 2^23 + (i*2^16 + r.2)⟩

noncomputable def polarOk (o a c m i : Nat) (S : List Skips) : Bool :=
  polar 10 9664726019 o (binades a c) m i S && (skipHits 16 S).all fun r => pointOk (polarSpot a c i r)

end AsIf.Tgamma
