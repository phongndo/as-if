import AsIf.Float.EFT

/-!
Bounds on an interval of a binary grid. `rise m w d` adds the
spacings of d successive steps, beginning at word w. Except in
`local_error`, the grid continues past the overflow threshold.
-/

namespace AsIf.Grid

def rise (m w d : Nat) := value m (w+d) - value m w

variable {m w d j k : Nat}

@[simp] theorem rise_zero (m w : Nat) : rise m w 0 = 0 := by simp [rise]

theorem rise_succ (hm : 0 < m) (w d : Nat) :
    rise m w (d+1) = rise m w d + spacing m (w+d) := by
  have := monotone hm (Nat.le_add_right w d)
  unfold rise
  rw [← Nat.add_assoc, step hm]
  omega

theorem rise_add (hm : 0 < m) (w j k : Nat) :
    rise m w (j+k) = rise m w j + rise m (w+j) k := by
  have := monotone hm (Nat.le_add_right w j)
  have := monotone hm (Nat.le_add_right (w+j) k)
  unfold rise
  rw [← Nat.add_assoc]
  omega

theorem rise_mono (hm : 0 < m) (le : j ≤ k) (d : Nat) :
    rise m j d ≤ rise m k d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [rise_succ hm, rise_succ hm]
    exact Nat.add_le_add ih (EFT.spacing_mono (Nat.add_le_add_right le _))

/-- Combining two intervals with the same starting word cannot cost
more than walking their total length from there. -/
theorem rise_join (hm : 0 < m) (w j k : Nat) :
    rise m w j + rise m w k ≤ rise m w (j+k) := by
  rw [rise_add hm]
  exact Nat.add_le_add_left (rise_mono hm (Nat.le_add_right ..) _) _

theorem rise_bounds (hm : 0 < m) (w d : Nat) :
    d * spacing m w ≤ rise m w d ∧ rise m w d ≤ d * spacing m (w+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [rise_succ hm, Nat.succ_mul, Nat.succ_mul]
    have lo := EFT.spacing_mono (n := m) (Nat.le_add_right w d)
    have hi := EFT.spacing_mono (n := m) (show w+d ≤ w+(d+1) by omega)
    have := Nat.mul_le_mul_left d hi
    omega

private theorem doubling (hm : 0 < m) (hw : m ≤ w) :
    value m (w+m) = 2 * value m w := by
  have hp := Nat.div_pos hw hm
  unfold value spacing
  rw [Nat.add_div_right _ hm, Nat.add_mod_right, Nat.add_sub_cancel,
      ite_eq_right (Nat.ne_of_gt hp), ite_eq_right (Nat.succ_ne_zero _)]
  rw [show 2 ^ (w/m) = 2 * 2 ^ (w/m-1) by
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hp]]
  exact Nat.mul_left_comm ..

/-- Within one doubling the sum of the intervening spacings is
exactly representable. It can serve as a lower bound even after a
larger radius is rounded to nearest. -/
theorem rise_exact (f : Format) (normal : f.n ≤ w) (limit : d ≤ f.n)
    (safe : w+d < f.inf) : ∃ k < f.inf, value f.n k = rise f.n w d := by
  have lo := monotone f.nt (Nat.le_add_right w d)
  have hi := monotone f.nt (Nat.add_le_add_left limit w)
  rw [doubling f.nt normal] at hi
  obtain ⟨k, hk, val⟩ := EFT.sterbenz f safe (show w < f.inf by omega) (by omega) hi
  refine ⟨k, hk, ?_⟩
  unfold distance at val
  unfold rise
  omega

/-- For a normal starting word the chord through the next doubling
bounds all the intervening points. Equality at d=m makes this useful
also at the upper size limit. -/
theorem rise_relative (hm : 0 < m) (hw : m ≤ w) (hd : d ≤ m) :
    m * rise m w d ≤ d * value m w := by
  have eq : rise m w d + rise m (w+d) (m-d) = value m w := by
    rw [← rise_add hm, Nat.add_sub_of_le hd, rise, doubling hm hw]
    omega
  have upper := Nat.mul_le_mul_left (m-d) (rise_bounds hm w d).2
  have lower := Nat.mul_le_mul_left d (rise_bounds hm (w+d) (m-d)).1
  rw [Nat.mul_left_comm (m-d) d] at upper
  have a := Nat.le_trans upper lower
  have b := congrArg (d * ·) eq
  rw [Nat.mul_add] at b
  rw [Nat.sub_mul] at a
  omega

/-- If the exact input lies at or below the end of the interval,
the largest possible local error uses the *preceding* gap. Rounding
to the right endpoint itself does not require the next larger gap. -/
theorem local_error (f : Format) {z k : Nat} (h : z ≤ value f.n (k+1))
    (finite : k+1 < f.inf) :
    round f 1 z ≤ k+1 ∧
    2 * distance (value f.n (round f 1 z)) z ≤ spacing f.n k := by
  have below : round f 1 z ≤ k+1 := by
    have p := round_mono f (by decide : 0 < 1) (by decide : 0 < 1)
      (a := z) (b := 1 * value f.n (k+1)) (by omega)
    rwa [round_exact f (by decide) (Nat.le_of_lt finite)] at p
  refine ⟨below, ?_⟩
  rcases Nat.eq_or_lt_of_le below with eq | lt
  · have lower := ((round_correct f (by decide : 0 < 1) z).2 k (by omega)).mp (by omega)
    simp only [Above, Nat.one_mul, step f.nt] at lower h
    rw [eq, distance, step f.nt]
    omega
  · have e := EFT.round_error f (by decide : 0 < 1) z (Nat.lt_trans lt finite)
    simp only [Nat.one_mul] at e
    exact Nat.le_trans e (EFT.spacing_mono (by omega))

end AsIf.Grid
