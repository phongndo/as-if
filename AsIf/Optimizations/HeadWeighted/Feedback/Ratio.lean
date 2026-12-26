import AsIf.Optimizations.HeadWeighted.Feedback.Survey

/-!
Exact relative excess with post-payment price disclosure. When the
leader's upper endpoint beats all rivals and q > 0 can beat its lower
endpoint, three draws suffice for the whole integer price box [1,R].
The lower bound compares against all finite mixtures of adaptive policies.
-/

namespace AsIf.Head.Box.Index.Weighted.Feedback.Integral

/-- Ordinary score search or one of two opposite surveys. The draw is
independent of both hidden vectors. At q = 1 the two orders coincide. -/
def plan (R : Nat) (l u : Scores) (n h : Nat) : Draws :=
  let rows := rivals l u n h
  let q := rows.length
  [(q * twice R q, Policy.blind (search n l u n)),
   (R, scan n h l u rows), (R, scan n h l u rows.reverse)]

variable {l u s : Scores} {c : Prices} {R n h w a b : Nat} {seen : List Nat}

private theorem combine {q k score both x y : Nat}
    (first : score ≤ k + x) (pair : both ≤ 2 * k + y)
    (room : q * twice R q * x + R * y ≤ R * twice R q * k) :
    q * twice R q * score + R * both ≤ tickets R q * k + R * twice R q * k := by
  have le := Nat.add_le_add (Nat.mul_le_mul_left (q * twice R q) first)
    (Nat.mul_le_mul_left R pair)
  simp only [tickets,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.mul_left_comm]
    at le room ⊢
  omega

private theorem bound (hh : Top l n h) (range : Between (fun _ => 1) (fun _ => R) c)
    (hs : Inside l u s n) (hw : Top s n w) (cert : IndexCertificate l u s n seen w) :
    let rows := rivals l u n h
    let q := rows.length
    q * twice R q * price c s (search n l u n) + R *
      (price c s (tree c n h l u rows) + price c s (tree c n h l u rows.reverse)) ≤
      tickets R q * bill c seen + R * twice R q * bill c seen := by
  let rows := rivals l u n h
  have score := score_le hs hw cert c
  by_cases hit : w ∈ seen
  · have unit : 1 ≤ bill c seen := by
      rw [bill.erase c hit]
      have paid : 1 ≤ c w := (range w).1
      omega
    apply combine (x := 0) (y := twice R rows.length)
      (by simpa using score.2 hit) (pair_hit hs hw (allowed (.refl rows)) range cert hit)
    simpa using Nat.mul_le_mul_left (R * twice R rows.length) unit
  · obtain ⟨size,fwd,cheap⟩ := miss hs hw hh (.refl rows) range cert hit
    obtain ⟨_,rev,back⟩ := miss hs hw hh (List.reverse_perm rows) range cert hit
    rw [List.length_reverse] at back
    have first : price c s (search n l u n) ≤ bill c seen + R := by
      have cap : c w ≤ R := (range w).2
      omega
    by_cases small : bill c seen ≤ rows.length
    · apply combine first (y := 0)
      · rw [Nat.add_zero,Nat.two_mul]
        exact Nat.add_le_add (cheap small) (back small)
      · simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
          using Nat.mul_le_mul_left (R * twice R rows.length) size
    · apply combine first (y := 2 * R)
      · have cap : c w ≤ R := (range w).2
        unfold rows at fwd rev
        omega
      · have gap : rows.length + 1 ≤ bill c seen := Nat.lt_of_not_ge small
        have enough : tickets R rows.length ≤ twice R rows.length * bill c seen := by
          apply Nat.le_trans _ (Nat.mul_le_mul_left _ gap)
          rw [tickets,Nat.mul_add,Nat.mul_one,Nat.mul_comm (twice ..)]
          unfold twice
          omega
        simpa only [tickets,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          using Nat.mul_le_mul_left R enough

/-- The upper bound needs no ordering assumption on the upper endpoints.
The score and survey continuations use all prior collapsed intervals. -/
theorem achieves (hh : Top l n h) (low : 0 < R)
    (room : let q := (rivals l u n h).length
            b * (R * twice R q) ≤ a * tickets R q) :
    Guarantee (fun _ => 1) (fun _ => R) l u n b (fun k => a * k) (plan R l u n h) := by
  let rows := rivals l u n h
  constructor
  · simp only [plan,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  intro c range
  have eq : freeze c (plan R l u n h) =
      [(rows.length * twice R rows.length,search n l u n),
       (R,tree c n h l u rows),(R,tree c n h l u rows.reverse)] := by
    simp only [freeze,plan,specialize,List.map_cons,List.map_nil,blind_tree,tree,rows]
  rw [eq]
  constructor
  · intro e mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact fun s hs => (search_sound l u (Nat.zero_lt_of_lt hh.1) s hs).1
    · exact sound hh (.refl rows)
    · exact sound hh (List.reverse_perm rows)
  · intro s seen w hs hw cert
    have le := Nat.mul_le_mul_left b (bound hh range hs hw cert)
    have budget := Nat.mul_le_mul_right (bill c seen) room
    simp only [spend,Resume.total,mass,Nat.add_zero]
    simp only [rows,tickets,Nat.mul_add,Nat.add_mul,Nat.two_mul,Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] at le budget ⊢
    omega

/-- For b positive, feasible expected cost at most (1+a/b) times
each certificate bill, exactly when a/b ≥ R·twice/(q·twice+2R).
The prices have unit spacing. No continuum assumption is used. -/
theorem ratio (hv : Inside l u l n) (hh : Top l n h) (empty : above u n h = [])
    (pos : 0 < (rivals l u n h).length) (low : 0 < R) :
    (∃ ps, Guarantee (fun _ => 1) (fun _ => R) l u n b (fun k => a * k) ps) ↔
      let q := (rivals l u n h).length
      b * (R * twice R q) ≤ a * tickets R q := by
  constructor
  · rintro ⟨ps,ok⟩
    exact lower hv hh empty pos low ok
  · exact fun room => ⟨_,achieves hh low room⟩

/-- Exact excess on three binary rows with prices 1 or 2. The two
models have thresholds 5/7 and 3/4 respectively. -/
theorem binary (den : 0 < b) :
    ((∃ ps, Guarantee (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1)
      3 b (fun k => a * k) ps) ↔ b * 5 ≤ a * 7) ∧
    ((∃ ps, Uniform (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1)
      3 b (fun k => a * k) ps) ↔ b * 3 ≤ a * 4) := by
  have hv : Inside (fun _ => 0) (fun _ => 1) (fun _ => 0) 3 := fun _ _ => by simp
  have hh : Top (fun _ => 0) 3 0 := by simp [Top,Leads,wins]
  constructor
  · rw [ratio hv hh (by decide) (by decide) (by decide)]
    change b * 10 ≤ a * 14 ↔ _
    omega
  · rw [robust_frontier hv hh (fun _ => by simp) den
      (fun _ _ le => Nat.mul_le_mul_left a le)]
    change b * 24 ≤ 12 * (a * 2) + (2 * (a * 1)) * 4 ↔ _
    omega

/-- On three binary rows with prices 1 or 2, disclosure attains
a cost factor of 12/7. No price-blind mixture attains that factor. -/
theorem separation :
    (∃ ps, Guarantee (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1)
      3 7 (fun k => 5 * k) ps) ∧
    ¬ ∃ ps, Uniform (fun _ => 1) (fun _ => 2) (fun _ => 0) (fun _ => 1)
      3 7 (fun k => 5 * k) ps := by
  obtain ⟨adaptive,blind⟩ := binary (a := 5) (b := 7) (by decide)
  exact ⟨adaptive.mpr (by decide),fun ok => (by decide : ¬ 7 * 3 ≤ 5 * 4) (blind.mp ok)⟩

end AsIf.Head.Box.Index.Weighted.Feedback.Integral
