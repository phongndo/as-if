import AsIf.MathCore.TrigPack

/-!
Rotations of packed lanes for the sweeps of `sinf` and `cosf`. A lane holds `2^80*(cos x, sin x)`,
rounded, plus the offset `2^81`, in 162 bits. Lane 0 is given; doublings give the other lanes of
row 0, and each row comes from the one before by one more turn. Only integers appear here: how close
they are to the cosine and the sine is proved in `real/AsIfReal/TrigRot.lean`.
-/

namespace AsIf.Trig
open AsIf.Packed

/-- The offset of a lane. -/
def O : Int := 2^81
/-- The offset of a product: `2^161`, and `2^79` to round to nearest. -/
def B : Int := 2^161 + 2^79

/-- `t/2^80`, rounded to nearest. -/
def rnd (t : Int) : Int := (t + 2^79) / 2^80

/-- `z` turned by the angle of `w`, where `|w| ≈ 2^80`. -/
def rot (z w : Int × Int) : Int × Int := (rnd (z.1*w.1 + z.2*(-w.2)), rnd (z.1*w.2 + z.2*w.1))

/-- The lanes of row 0. The head of the list is the last doubling. -/
def lane (z : Int × Int) : List (Int × Int) → Nat → Int × Int
  | [], _ => z
  | w :: ws, i => if i < 2^ws.length then lane z ws i else rot (lane z ws (i - 2^ws.length)) w

/-- `j` turns by `w`. -/
def turns (w : Int × Int) : Nat → Int × Int → Int × Int
  | 0, z => z
  | j+1, z => rot (turns w j z) w

/-- Both parts fit in a lane. -/
def InRange (z : Int × Int) : Prop :=
  0 < z.1 + O ∧ z.1 + O < 2^82 ∧ 0 < z.2 + O ∧ z.2 + O < 2^82

/-- The products of a turn fit in a lane. -/
def Safe (z w : Int × Int) : Prop :=
  InRange z ∧ -2^161 ≤ z.1*w.1 + z.2*(-w.2) ∧ z.1*w.1 + z.2*(-w.2) < 2^161 - 2^79 ∧
    -2^161 ≤ z.1*w.2 + z.2*w.1 ∧ z.1*w.2 + z.2*w.1 < 2^161 - 2^79

/-- The cosines `c` and the sines `s` of `n` lanes. -/
def Holds (n : Nat) (z : Nat → Int × Int) (c s : Nat) : Prop :=
  Fits 162 n (fun i => ((z i).1 + O).toNat) c ∧ Fits 162 n (fun i => ((z i).2 + O).toNat) s

/-- `a*c + b*s` in every lane, divided by `2^80` and rounded. -/
def part (a b : Int) (one c s : Nat) : Nat :=
  ((a*c + b*s + (B - (a + b)*O)*one).toNat >>> 80) &&& (2^82 - 1)*one

/-- One turn of all lanes. `one` has 1 in each lane. -/
def turnV (one c s : Nat) (w : Int × Int) : Nat × Nat :=
  (part w.1 (-w.2) one c s, part w.2 w.1 one c s)

theorem lane_shift {t : Int} (lo : -2^161 ≤ t) (hi : t < 2^161 - 2^79) :
    (t + B).toNat >>> 80 = (rnd t + O).toNat := by
  rw [Nat.shiftRight_eq_div_pow]
  unfold rnd B O
  omega

theorem fits_part {n : Nat} {f g : Nat → Int} {c s : Nat} {a b : Int}
    (hc : Fits 162 n (fun i => (f i + O).toNat) c) (hs : Fits 162 n (fun i => (g i + O).toNat) s)
    (rc : ∀ i < n, 0 ≤ f i + O) (rs : ∀ i < n, 0 ≤ g i + O)
    (lo : ∀ i < n, -2^161 ≤ f i * a + g i * b) (hi : ∀ i < n, f i * a + g i * b < 2^161 - 2^79) :
    Fits 162 n (fun i => (rnd (f i * a + g i * b) + O).toNat)
      (part a b (pack 162 (fun _ => 1) n) c s) := by
  have one := (fits_one (w := 162) (n := n) (by decide)).ifits
  have y := ((hc.ifits.smul a).add (hs.ifits.smul b)).add (one.smul (B - (a + b)*O)) |>.congr
    (g := fun i => f i * a + g i * b + B) fun i hi => by
      rw [Int.toNat_of_nonneg (rc i hi), Int.toNat_of_nonneg (rs i hi)]
      push_cast
      grind
  have fy := (y.fits (fun i h => by have := lo i h; unfold B; omega)
    (fun i h => by have := hi i h; unfold B; omega)).shift (P := 80) (by decide)
  have mask : (2^82 - 1) * pack 162 (fun _ => 1) n = pack 162 (fun _ => 2^(162-80) - 1) n :=
    (pack_const _).symm
  unfold part
  rw [mask]
  refine ⟨?_, fun i h => ?_⟩
  · rw [fy.1]
    exact pack_congr fun i h => lane_shift (lo i h) (hi i h)
  · show (rnd (f i * a + g i * b) + O).toNat < 2^162
    rw [← lane_shift (lo i h) (hi i h)]
    exact fy.2 i h

theorem Holds.turn {n : Nat} {z : Nat → Int × Int} {c s : Nat} (h : Holds n z c s)
    {w : Int × Int} (safe : ∀ i < n, Safe (z i) w) :
    Holds n (fun i => rot (z i) w) (turnV (pack 162 (fun _ => 1) n) c s w).1
      (turnV (pack 162 (fun _ => 1) n) c s w).2 := by
  have rc : ∀ i < n, 0 ≤ (z i).1 + O := fun i hi => Int.le_of_lt (safe i hi).1.1
  have rs : ∀ i < n, 0 ≤ (z i).2 + O := fun i hi => Int.le_of_lt (safe i hi).1.2.2.1
  exact ⟨fits_part h.1 h.2 rc rs (fun i hi => (safe i hi).2.1) (fun i hi => (safe i hi).2.2.1),
    fits_part h.1 h.2 rc rs (fun i hi => (safe i hi).2.2.2.1) (fun i hi => (safe i hi).2.2.2.2)⟩

/-! Row 0 by doublings. -/

/-- The ones, the cosines and the sines of the lanes of row 0. -/
def build (z : Int × Int) : List (Int × Int) → Nat × Nat × Nat
  | [] => (1, (z.1 + O).toNat, (z.2 + O).toNat)
  | w :: ws =>
    let v := build z ws
    let b := 2^(162 * 2^ws.length)
    let r := turnV v.1 v.2.1 v.2.2 w
    (v.1 + b * v.1, v.2.1 + b * r.1, v.2.2 + b * r.2)

/-- Every turn of the doublings is safe. -/
def BuildSafe (z : Int × Int) : List (Int × Int) → Prop
  | [] => InRange z
  | w :: ws => BuildSafe z ws ∧ ∀ i < 2^ws.length, Safe (lane z ws i) w

theorem build_holds (z : Int × Int) (ws : List (Int × Int)) (safe : BuildSafe z ws) :
    (build z ws).1 = pack 162 (fun _ => 1) (2^ws.length) ∧
    Holds (2^ws.length) (lane z ws) (build z ws).2.1 (build z ws).2.2 := by
  induction ws with
  | nil =>
    simp only [BuildSafe, InRange] at safe
    refine ⟨rfl, ⟨?_, fun i hi => ?_⟩, ⟨?_, fun i hi => ?_⟩⟩
    · simp [build, pack, lane]
    · simp only [lane]; omega
    · simp [build, pack, lane]
    · simp only [lane]; omega
  | cons w ws ih =>
    simp only [BuildSafe] at safe
    obtain ⟨one, hold⟩ := ih safe.1
    have t := hold.turn safe.2
    rw [← one] at t
    have e : 2^(w :: ws).length = 2^ws.length + 2^ws.length := by
      rw [List.length_cons, Nat.pow_succ]; omega
    refine ⟨?_, ?_, ?_⟩
    · show (build z ws).1 + 2^(162 * 2^ws.length) * (build z ws).1 = _
      rw [one, e, pack_append]
    · rw [e]
      show Fits 162 _ _ ((build z ws).2.1 + 2^(162 * 2^ws.length) *
        (turnV (build z ws).1 (build z ws).2.1 (build z ws).2.2 w).1)
      have a := hold.1.append t.1
      refine ⟨a.1.trans (pack_congr fun i _ => ?_), fun i hi => ?_⟩
      · by_cases h : i < 2^ws.length <;> simp [lane, h]
      · have := a.2 i hi
        by_cases h : i < 2^ws.length <;>
          simp only [lane, h, ↓reduceIte] at this ⊢ <;> exact this
    · rw [e]
      show Fits 162 _ _ ((build z ws).2.2 + 2^(162 * 2^ws.length) *
        (turnV (build z ws).1 (build z ws).2.1 (build z ws).2.2 w).2)
      have a := hold.2.append t.2
      refine ⟨a.1.trans (pack_congr fun i _ => ?_), fun i hi => ?_⟩
      · by_cases h : i < 2^ws.length <;> simp [lane, h]
      · have := a.2 i hi
        by_cases h : i < 2^ws.length <;>
          simp only [lane, h, ↓reduceIte] at this ⊢ <;> exact this

/-! The rows. -/

/-- Check `n` rows from row `j`, turning by `w` between them. -/
def rowsCheck (one : Nat) (w : Int × Int) (chk : Nat → Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | 1, j, c, s => chk j c s
  | n+2, j, c, s => chk j c s && rowsCheck one w chk (n+1) (j+1) (turnV one c s w).1 (turnV one c s w).2

theorem turns_rot (w z : Int × Int) : ∀ k, turns w k (rot z w) = turns w (k+1) z
  | 0 => rfl
  | k+1 => by
    show rot (turns w k (rot z w)) w = rot (turns w (k+1) z) w
    rw [turns_rot w z k]

theorem rows_sound {L : Nat} {w : Int × Int} {chk : Nat → Nat → Nat → Bool} :
    ∀ (n j : Nat) (z : Nat → Int × Int) (c s : Nat), Holds L z c s →
    (∀ k, k + 1 < n → ∀ i < L, Safe (turns w k (z i)) w) →
    rowsCheck (pack 162 (fun _ => 1) L) w chk n j c s = true →
    ∀ k < n, ∃ c' s', Holds L (fun i => turns w k (z i)) c' s' ∧ chk (j + k) c' s' = true
  | 0, _, _, _, _, _, _, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | 1, j, z, c, s, h, _, ok => fun k hk => by
    have : k = 0 := by omega
    subst this
    exact ⟨c, s, h, ok⟩
  | n+2, j, z, c, s, h, safe, ok => fun k hk => by
    simp only [rowsCheck, Bool.and_eq_true] at ok
    cases k with
    | zero => exact ⟨c, s, h, ok.1⟩
    | succ k =>
      have t := h.turn (safe 0 (by omega))
      obtain ⟨c', s', hk', ok'⟩ := rows_sound (n+1) (j+1) (fun i => rot (z i) w) _ _ t
        (fun k hk i hi => by
          have := safe (k+1) (by omega) i hi
          rw [turns_rot]
          exact this) ok.2 k (by omega)
      refine ⟨c', s', ?_, by rw [show j + (k+1) = j + 1 + k by omega]; exact ok'⟩
      have e : (fun i => turns w k (rot (z i) w)) = (fun i => turns w (k+1) (z i)) :=
        funext fun i => turns_rot w (z i) k
      rw [← e]
      exact hk'

end AsIf.Trig
