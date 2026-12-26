import AsIf.Optimizations.HeadWeighted.Mixture

/-!
Sharp cost of hiding the price vector. Use the same sound randomized
tree at every point of the product of intervals. The fixed-price problem
is the special case of singleton intervals.
-/

namespace AsIf.Head.Box.Index.Weighted

variable {l u : Scores} {n h b : Nat} {lo hi c : Prices} {f : Nat → Nat}

def robust (lo hi : Prices) (l u : Scores) (n h : Nat) (f : Nat → Nat) : Mixture :=
  let rows := middle l u n h
  let d := Game.plan (leaderMax lo hi h) (rivalsMax lo hi rows) h (above u n h) rows f
  Game.implement l u n h d

theorem robust_support (lo hi : Prices) (l u : Scores) (n h : Nat) (f : Nat → Nat) :
    (robust lo hi l u n h f).length ≤ (middle l u n h).length + 1 := by
  rw [robust, Game.implement, List.length_map]
  exact Game.plan_length ..

theorem achieves (hh : Top l n h) (den : 0 < b) (inc : Increasing f)
    (room : let rows := middle l u n h
            let a := leaderMax lo hi h
            let z := rivalsMax lo hi rows
            b * (risk z h rows * a h) ≤ reserve a z h (above u n h) rows f) :
    Uniform lo hi l u n b f (robust lo hi l u n h f) := by
  obtain ⟨good, pos, ok⟩ := Game.sufficient ((rivals_nodup ..).filter _) den room
  exact Game.realize hh inc good pos ok

/-- Exact feasibility of every nondecreasing allowance f(k)/b above
a certificate of price k. The witness on the left can use an arbitrary
finite mixture of adaptive trees. The right side needs only two values
of the allowance, even when some probes may be free. -/
theorem robust_frontier (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (den : 0 < b) (inc : Increasing f) :
    (∃ ps, Uniform lo hi l u n b f ps) ↔
      let rows := middle l u n h
      let a := leaderMax lo hi h
      let z := rivalsMax lo hi rows
      b * (risk z h rows * a h) ≤ reserve a z h (above u n h) rows f := by
  constructor
  · rintro ⟨ps,ok⟩
    obtain ⟨d,wt,good,bound⟩ := Game.endpoints hv hh valid ok
    apply Game.necessary bound ((rivals_nodup ..).filter _) good
    rw [wt, Game.weights]
    exact ok.2.1
  · exact fun room => ⟨_, achieves hh den inc room⟩

theorem optimal (hv : Inside l u l n) (hh : Top l n h) (valid : ∀ i, lo i ≤ hi i)
    (den : 0 < b) (inc : Increasing f) :
    (∃ ps, Uniform lo hi l u n b f ps) ↔ Uniform lo hi l u n b f (robust lo hi l u n h f) :=
  ⟨fun ok => achieves hh den inc ((robust_frontier hv hh valid den inc).mp ok),
    fun ok => ⟨_, ok⟩⟩

def balance (c : Prices) (l u : Scores) (n h : Nat) (f : Nat → Nat) :=
  robust c c l u n h f

theorem singleton (c : Prices) (l u : Scores) (n b : Nat) (f : Nat → Nat) (ps : Mixture) :
    Uniform c c l u n b f ps ↔ Sound l u n ps ∧ 0 < mass ps ∧ Fits c l u n b f ps := by
  constructor
  · exact fun ok => ⟨ok.1, ok.2.1, ok.2.2 c (fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩
  · rintro ⟨ok, pos, fits⟩
    refine ⟨ok, pos, ?_⟩
    intro d le
    have eq : c = d := funext fun i => Nat.le_antisymm (le i).1 (le i).2
    exact eq ▸ fits

theorem frontier (hv : Inside l u l n) (hh : Top l n h)
    (den : 0 < b) (inc : Increasing f) :
    Possible c l u n b f ↔ b * (risk c h (middle l u n h) * c h) ≤
      reserve c c h (above u n h) (middle l u n h) f := by
  have a : leaderMax c c h = c := by funext i; simp [leaderMax]
  have z : rivalsMax c c (middle l u n h) = c := by funext i; simp [rivalsMax]
  simpa only [Possible, singleton, a, z] using
    (robust_frontier hv hh (lo := c) (hi := c) (fun _ => Nat.le_refl _) den inc)

/-- Sharp relative cost. No division by the price of a certificate
is required, including when a free certificate is possible. -/
theorem ratio {a : Nat} (hv : Inside l u l n) (hh : Top l n h) (den : 0 < b) :
    let p := bill c (above u n h)
    let rows := middle l u n h
    let w := bill c rows
    let m := risk c h rows
    Possible c l u n b (fun k => a * k) ↔
      b * (m * c h) ≤ a * (m * (p + w) + c h * w * (p + c h)) := by
  rw [frontier hv hh den (fun _ _ le => Nat.mul_le_mul_left a le)]
  simp only [reserve, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Sharp expected additive excess. The compulsory price cancels. -/
theorem additive {a : Nat} (hv : Inside l u l n) (hh : Top l n h) (den : 0 < b) :
    let rows := middle l u n h
    let m := risk c h rows
    Possible c l u n b (fun _ => a) ↔
      b * (m * c h) ≤ a * (m + c h * bill c rows) := by
  rw [frontier hv hh den (fun _ _ _ => Nat.le_refl _)]
  simp only [reserve, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]

end AsIf.Head.Box.Index.Weighted
