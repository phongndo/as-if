import AsIf.MathCore.LogfCross

/-!
The walks of `LogfCross` for `1+x`. The input `x` of `log2p1f` is a multiple of a power of two, and so is
`1+x` or `x`. A position in the walk is compared with the grid `n*2^a + s` in units of `2^-99`: `a < 99`
for `1+x` on a finer grid than its own exponent, and `s > 0` for `1+x = x + 1` with a large `x`.
-/

namespace AsIf.Log2p1
open Packed Sweep Cross

/-- Lane values below `2^128` minus the same `g i`. -/
theorem pack_sub {w n : Nat} {f g : Nat → Nat} (h : ∀ i < n, g i ≤ f i) :
    pack w f n - pack w g n = pack w (fun i => f i - g i) n := by
  have e : pack w f n = pack w (fun i => f i - g i) n + pack w g n := by
    rw [← pack_add]
    exact pack_congr fun i hi => by have := h i hi; omega
  omega

/-- Drop the bits of a lane below `a`. -/
theorem and_from {x a : Nat} (ha : a ≤ 128) (h : x < 2^128) : x &&& (2^(128-a)-1)*2^a = x/2^a*2^a := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases c : a ≤ j
  · by_cases b : j < 128
    · simp [c, show j - a < 128 - a by omega, show j - a + a = j by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [c, show j - a + a = j by omega,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 128 ≤ j by omega)))]
  · simp [c]

theorem mask_lt {a : Nat} (ha : a ≤ 128) : (2^(128-a)-1)*2^a < 2^128 := by
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel ha]
  have := Nat.two_pow_pos a
  omega

/-- The lanes rise, and lane `i` of `p` holds `n` from bit `a` on. -/
noncomputable def listedAt (p B a : Nat) : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (i, n)::l, lo => Nat.ble lo i && Nat.blt i B &&
      Nat.beq (Nat.mod (Nat.shiftRight p (128*i+a)) (2^(128-a))) n && listedAt p B a l (i+1)

theorem listedAt_sound {p B a : Nat} {l : List (Nat × Nat)} {lo : Nat} (h : listedAt p B a l lo = true) :
    (l.map Prod.fst).Nodup ∧ ∀ x ∈ l, lo ≤ x.1 ∧ x.1 < B ∧ p >>> (128*x.1+a) % 2^(128-a) = x.2 := by
  induction l generalizing lo with
  | nil => simp
  | cons x l ih =>
    obtain ⟨i, n⟩ := x
    simp only [listedAt, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨a, b⟩, c⟩, h⟩ := h
    obtain ⟨nd, all⟩ := ih h
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun mem => ?_, nd⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp mem
      have := (all y hy).1
      dsimp only at e
      omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a, b, c⟩
      · have := all x hx
        exact ⟨by omega, this.2⟩

/-- No point `n*2^a + s` lies between lane `i` of `c*t` and of `c*u`, except those listed. `o` has 1 in every
lane and `m` keeps the bits from `a` on. -/
noncomputable def blockAt (t u o m B c a s : Nat) (l : List (Nat × Nat)) : Bool :=
  forceNat (Nat.mul s o) fun so => forceNat (Nat.sub (Nat.mul c u) so) fun p => listedAt p B a l 0 &&
    Nat.beq (Nat.add (Nat.land (Nat.sub (Nat.mul c t) so) m) (marks 128 (2^a) (l.map Prod.fst))) (Nat.land p m)

theorem blockAt_sound {f g : Nat → Nat} {B c a s : Nat} {l : List (Nat × Nat)} (ha : a ≤ 99)
    (hf : ∀ i < B, c*f i < 2^127) (hg : ∀ i < B, c*g i < 2^127) (sf : ∀ i < B, s ≤ c*f i)
    (sg : ∀ i < B, s ≤ c*g i)
    (h : blockAt (pack 128 f B) (pack 128 g B) (pack 128 (fun _ => 1) B)
      ((2^(128-a)-1)*2^a*pack 128 (fun _ => 1) B) B c a s l = true)
    {i : Nat} (hi : i < B) {n : Nat} (lo : c*f i < n*2^a + s) (up : n*2^a + s ≤ c*g i) : (i, n) ∈ l := by
  simp only [blockAt, forceNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨ls, h⟩ := h
  have ef : c*pack 128 f B - s*pack 128 (fun _ => 1) B = pack 128 (fun i => c*f i - s) B := by
    rw [← pack_const, ← pack_mul, pack_sub sf]
  have eg : c*pack 128 g B - s*pack 128 (fun _ => 1) B = pack 128 (fun i => c*g i - s) B := by
    rw [← pack_const, ← pack_mul, pack_sub sg]
  change listedAt (c*pack 128 g B - s*pack 128 (fun _ => 1) B) B a l 0 = true at ls
  change (c*pack 128 f B - s*pack 128 (fun _ => 1) B &&& (2^(128-a)-1)*2^a*pack 128 (fun _ => 1) B) +
    marks 128 (2^a) (l.map Prod.fst) =
    (c*pack 128 g B - s*pack 128 (fun _ => 1) B &&& (2^(128-a)-1)*2^a*pack 128 (fun _ => 1) B) at h
  rw [ef, eg] at h
  rw [eg] at ls
  obtain ⟨nodup, ls⟩ := listedAt_sound ls
  have inside : ∀ e ∈ l.map Prod.fst, e < B := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (ls x hx).2.1
  have hF : ∀ i < B, c*f i - s < 2^127 := fun i hi => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hf i hi)
  have hG : ∀ i < B, c*g i - s < 2^127 := fun i hi => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hg i hi)
  have wide : (2:Nat)^127 < 2^128 := by decide
  have Mw := mask_lt (show a ≤ 128 by omega)
  rw [← pack_const, marks_eq _ inside,
    pack_and (by decide) (fun i hi => Nat.lt_trans (hF i hi) wide) (fun _ _ => Mw),
    pack_and (by decide) (fun i hi => Nat.lt_trans (hG i hi) wide) (fun _ _ => Mw), ← pack_add] at h
  have count (j : Nat) : (l.map Prod.fst).count j ≤ 1 := List.nodup_iff_count.mp nodup j
  have p99 := Nat.pow_le_pow_right (show 0 < 2 by decide) ha
  have lane := pack_inj (fun j hj => by
      have c1 := count j
      have b := Nat.mul_le_mul_left (2^a) c1
      have := Nat.lt_of_le_of_lt (Nat.and_le_left (n := c*f j - s) (m := (2^(128-a)-1)*2^a)) (hF j hj)
      omega) (fun j hj => Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_trans (hG j hj) wide)) h hi
  rw [and_from (by omega) (Nat.lt_trans (hF i hi) wide), and_from (by omega) (Nat.lt_trans (hG i hi) wide)] at lane
  have P0 : 0 < 2^a := Nat.two_pow_pos a
  have gi := hG i hi
  have si := sf i hi
  have si' := sg i hi
  have q2 : n ≤ (c*g i - s)/2^a := (Nat.le_div_iff_mul_le P0).mpr (by omega)
  have q3 : (c*f i - s)/2^a < n := (Nat.div_lt_iff_lt_mul P0).mpr (by omega)
  by_cases mem : i ∈ l.map Prod.fst
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
    have v := (ls x hx).2.2
    have word : pack 128 (fun i => c*g i - s) B >>> (128*i+a) % 2^(128-a) = (c*g i - s)/2^a := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
      by_cases hb : b < 128 - a
      · rw [show 128*i+a+b = 128*i+(a+b) by omega,
          testBit_pack (fun i hi => Nat.lt_trans (hG i hi) wide) (by omega), Nat.add_comm a b]
        simp [hb, hi]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le gi (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp [hb]
    rw [e, word] at v
    have c1 : 1 ≤ (l.map Prod.fst).count i := by
      first
        | exact List.count_pos_iff.mpr mem
        | exact List.count_pos_iff_mem.mpr mem
    have c2 := count i
    have cnt : (l.map Prod.fst).count i = 1 := by omega
    rw [cnt, Nat.mul_one] at lane
    have q1 : (c*g i - s)/2^a = (c*f i - s)/2^a + 1 := by
      have : ((c*f i - s)/2^a + 1)*2^a = (c*g i - s)/2^a*2^a := by rw [Nat.add_mul, Nat.one_mul]; exact lane
      exact (Nat.eq_of_mul_eq_mul_right P0 this).symm
    have : n = x.2 := by
      generalize (c*g i - s)/2^a = Gq at *
      generalize (c*f i - s)/2^a = Fq at *
      omega
    rw [this, ← e]
    exact hx
  · rw [List.count_eq_zero.mpr mem, Nat.mul_zero, Nat.add_zero] at lane
    have q1 := Nat.eq_of_mul_eq_mul_right P0 lane
    generalize (c*g i - s)/2^a = Gq at *
    generalize (c*f i - s)/2^a = Fq at *
    omega

/-- The walk of `LogfCross` with the grid `n*2^(A e) + S e` at the exponent `e`. `bot` bounds the lanes from
below. -/
noncomputable def loop (G A S : Int → Nat) (q low B t o T bot : Nat) :
    Nat → Nat → Int → Nat → Nat → List (Nat × Nat × Int) → Bool
  | 0, _, _, _, _, _ => true
  | n+1, c, e, U, p, l => forceNat (p+B) fun p' => forceNat (shrink (G e) c) fun c' =>
    forceNat (A e) fun a => forceNat (S e) fun s => forceNat (Nat.mul ((2^(128-a)-1)*2^a) o) fun m =>
    Nat.blt (c'*(T + gain (G e) T)) (2^127) && Nat.ble a 99 && Nat.ble s (c'*bot) &&
    (l.takeWhile fun x => Nat.blt x.1 p').all (fun x => Nat.ble p x.1 && decide (x.2.2 = e)) &&
    blockAt t U o m B c' a s ((l.takeWhile fun x => Nat.blt x.1 p').map fun x => (x.1-p, x.2.1)) &&
    forceNat (q*c/2^100) fun d =>
      cond (Nat.ble (2*low) d)
        (forceNat (d/2) fun c => EFT.Lane.forceInt (e+1) fun e =>
          forceNat (Nat.add t (Nat.mul (gain (G e) T) o)) fun U =>
          loop G A S q low B t o T bot n c e U p' (l.dropWhile fun x => Nat.blt x.1 p'))
        (cond (Nat.blt d low)
          (forceNat (2*d) fun c => EFT.Lane.forceInt (e-1) fun e =>
            forceNat (Nat.add t (Nat.mul (gain (G e) T) o)) fun U =>
            loop G A S q low B t o T bot n c e U p' (l.dropWhile fun x => Nat.blt x.1 p'))
          (loop G A S q low B t o T bot n d e U p' (l.dropWhile fun x => Nat.blt x.1 p')))

/-- The whole walk. -/
noncomputable def clearAt (G A S : Int → Nat) (u : Walk) : Bool :=
  roomy u.factors && grow u.factors fun o t => forceNat (top u.factors) fun T =>
    forceNat (bottom u.factors) fun bot => forceNat (2^u.factors.length) fun B =>
    forceNat (Nat.add t (Nat.mul (gain (G u.e) T) o)) fun U =>
    loop G A S u.step u.low B t o T bot u.blocks u.c u.e U 0 u.hits

theorem loop_sound {G A S : Int → Nat} {u : Walk} {n b : Nat} {l : List (Nat × Nat × Int)}
    (h : loop G A S u.step u.low (2^u.factors.length) (pack 128 (lane u.factors) (2^u.factors.length))
      (pack 128 (fun _ => 1) (2^u.factors.length)) (top u.factors) (bottom u.factors) n (u.state b).1
      (u.state b).2
      (pack 128 (fun i => lane u.factors i + gain (G (u.state b).2) (top u.factors)) (2^u.factors.length))
      (b*2^u.factors.length) l = true) {j i N : Nat} (lo : b ≤ j) (hi : j < b+n) (lt : i < 2^u.factors.length)
    (above : shrink (G (u.state j).2) (u.state j).1*lane u.factors i < N*2^(A (u.state j).2) + S (u.state j).2)
    (below : N*2^(A (u.state j).2) + S (u.state j).2 ≤ shrink (G (u.state j).2) (u.state j).1*
      (lane u.factors i + gain (G (u.state j).2) (top u.factors))) :
    (j*2^u.factors.length + i, N, (u.state j).2) ∈ l := by
  generalize hB : 2^u.factors.length = B at *
  induction n generalizing b l with
  | zero => omega
  | succ n ih =>
    simp only [loop, forceNat_eq, EFT.Lane.forceInt_eq, raise_eq, Bool.and_eq_true, Nat.blt_eq,
      List.all_eq_true, Nat.ble_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨size, a99⟩, sb⟩, all⟩, bl⟩, more⟩ := h
    by_cases here : j = b
    · subst here
      have bound (i : Nat) : shrink (G (u.state j).2) (u.state j).1*
          (lane u.factors i + gain (G (u.state j).2) (top u.factors)) < 2^127 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right (lane_le _ _) _)) size
      have low (i : Nat) : S (u.state j).2 ≤ shrink (G (u.state j).2) (u.state j).1*lane u.factors i :=
        Nat.le_trans sb (Nat.mul_le_mul_left _ (bottom_le _ _))
      have mem := blockAt_sound a99
        (fun i _ => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (bound i))
        (fun i _ => bound i) (fun i _ => low i)
        (fun i _ => Nat.le_trans (low i) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))) bl lt above below
      obtain ⟨x, hx, e⟩ := List.mem_map.mp mem
      have a := all x hx
      have hx := (List.takeWhile_sublist _).subset hx
      obtain ⟨t, N', e'⟩ := x
      simp only [Prod.mk.injEq] at e a
      obtain ⟨e1, rfl⟩ := e
      obtain ⟨a1, rfl⟩ := a
      rwa [show j*B + i = t by omega]
    · have next : (b+1)*B = b*B + B := Nat.succ_mul _ _
      have lo' : b+1 ≤ j := Nat.lt_of_le_of_ne lo (Ne.symm here)
      have hi' : j < b+1+n := by rw [Nat.add_assoc, Nat.add_comm 1 n]; exact hi
      refine (List.dropWhile_sublist _).subset (ih (b := b+1)
        (l := l.dropWhile fun x => Nat.blt x.1 (b*B+B)) lo' hi' ?_)
      rw [next]
      have st : u.state (b+1) = u.next (u.state b) := rfl
      rw [st]
      unfold Walk.next
      dsimp only
      by_cases c1 : 2*u.low ≤ u.step*(u.state b).1/2^100
      · rw [Nat.ble_eq_true_of_le c1, Bool.cond_true] at more
        rw [ite_eq_left c1]
        exact more
      · rw [Bool.eq_false_iff.mpr fun e => c1 (Nat.ble_eq.mp e), Bool.cond_false] at more
        rw [ite_eq_right c1]
        by_cases c2 : u.step*(u.state b).1/2^100 < u.low
        · rw [Nat.blt_eq.mpr c2, Bool.cond_true] at more
          rw [ite_eq_left c2]
          exact more
        · rw [Bool.eq_false_iff.mpr fun e => c2 (Nat.blt_eq.mp e), Bool.cond_false] at more
          rw [ite_eq_right c2]
          exact more

/-- **Every grid point close to the input of a midpoint is listed.** -/
theorem clearAt_sound {G A S : Int → Nat} {u : Walk} (h : clearAt G A S u = true) {j i N : Nat}
    (hj : j < u.blocks) (hi : i < 2^u.factors.length)
    (above : shrink (G (u.state j).2) (u.state j).1*lane u.factors i < N*2^(A (u.state j).2) + S (u.state j).2)
    (below : N*2^(A (u.state j).2) + S (u.state j).2 ≤ shrink (G (u.state j).2) (u.state j).1*
      (lane u.factors i + gain (G (u.state j).2) (top u.factors))) :
    (j*2^u.factors.length + i, N, (u.state j).2) ∈ u.hits := by
  unfold clearAt at h
  rw [Bool.and_eq_true] at h
  obtain ⟨room, h⟩ := h
  rw [grow_eq _ _ room] at h
  simp only [forceNat_eq, raise_eq] at h
  refine loop_sound (b := 0) (n := u.blocks) ?_ (by omega) (by omega) hi above below
  rw [Nat.zero_mul]
  exact h

end AsIf.Log2p1
