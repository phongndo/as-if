import AsIf.Optimizations.BFOne.Observation

/-!
Two tests for a hidden addend. At a reachable midpoint, the sum was
either exact or a nonzero addend disappeared completely. In the latter
case its magnitude fits within half a binary32 step, and rounding the
product on its own gives the same signed word. The converse needs the
nonzero test. Away from midpoints none of these tests affect the answer.
-/

namespace AsIf.BFOne.Message

open Grid AsIf.Dyadic X86 Fused Observation

variable {c i x : Nat}

/-- A substitute addend need only give the right increment at an actual
midpoint. Include the case where just the low bits of a NaN carry the payload. -/
theorem narrow_eq {d : Nat} (agree : ∀ i < 0x7f80, code i = x%0x80000000 →
    let s := decide (0x80000000 ≤ x)
    bump i (d%32768) (s == decide (32768 ≤ d)) =
      bump i (c%32768) (s == decide (32768 ≤ c))) : narrow d x = narrow c x := by
  unfold narrow
  dsimp only
  split
  · rfl
  apply congrArg (Format.bfloat16.pack _)
  suffices h : ∀ i,
      i < reduce (x%0x80000000) (d%32768)
        (decide (0x80000000 ≤ x) == decide (32768 ≤ d)) ↔
      i < reduce (x%0x80000000) (c%32768)
        (decide (0x80000000 ≤ x) == decide (32768 ≤ c)) by
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((h _).mp lt)))
      (Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((h _).mpr lt)))
  intro i
  rw [reduce_cut, reduce_cut]
  by_cases same : code i = x%0x80000000
  · have hi : i < 0x7f80 := by unfold code at same; omega
    rw [agree i hi same]
  · simp [same]

private def center (i : Nat) (s : Bool) : Int := if s then -↑(mid i) else ↑(mid i)
private def rounded (v : Int) (z : Bool) :=
  Format.binary32.pack (negative v z) (wide v.natAbs)

private theorem parts (v : Int) (z : Bool) :
    rounded v z % 0x80000000 = wide v.natAbs ∧
      decide (0x80000000 ≤ rounded v z) = negative v z := by
  have mag : wide v.natAbs ≤ 0x7f800000 := (round_correct .binary32
    (by decide : 0 < 2^117) _).1
  exact Format.packed (f := .binary32) (m := wide v.natAbs) (negative v z)
    (by change _ < 0x80000000; omega)

private theorem locate {p a : Int} {z : Bool} (hp : Small 65025 p)
    (ha : a.natAbs = value 128 c * 2^133)
    (hi : i < 0x7f80) (hit : code i = wide (p+a).natAbs) :
    let m := center i (negative (p+a) z)
    (Far i c ∧ p = m ∧ a ≠ 0) ∨ (¬ Far i c ∧ p+a = m) := by
  obtain ⟨down, up⟩ := wide_cut hi (p+a).natAbs
  dsimp only
  cases sign : negative (p+a) z
  · have pos : 0 ≤ p+a := by simp [negative] at sign; omega
    exact isolate hp ha (by omega)
  · have neg : p+a ≤ 0 := by simp [negative] at sign; omega
    have hp' : Small 65025 (-p) := by simpa only [Small, Int.natAbs_neg] using hp
    have ha' : (-a).natAbs = value 128 c * 2^133 := by rw [Int.natAbs_neg, ha]
    have near : 2 * (-p + -a - ↑(mid i)).natAbs ≤ ulp i := by omega
    rcases isolate hp' ha' near with ⟨far, eq, nz⟩ | ⟨close, eq⟩
    · exact .inl ⟨far, by change p = -↑(mid i); omega, by omega⟩
    · exact .inr ⟨close, by change p+a = -↑(mid i); omega⟩

/-- A product of two BF16 inputs cannot round to a BF16 midpoint in
binary32 unless it already equals it, including the sign. -/
private theorem product_at {p v : Int} {t z : Bool} (hp : Small 65025 p)
    (hi : i < 0x7f80) (hit : code i = wide v.natAbs) :
    rounded p t = rounded v z ↔ p = center i (negative v z) := by
  constructor
  · intro eq
    have cut := hit.trans (parts v z).1.symm
    rw [← eq, (parts p t).1] at cut
    have sign := (parts v z).2
    rw [← eq, (parts p t).2] at sign
    have atZero := locate (z := t) (a := 0) (c := 0) hp (by rfl) hi (by simpa using cut)
    simpa [Far, sign] using atZero
  · intro eq
    have pos : 0 < mid i :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 2))
    have mag : p.natAbs = mid i := by
      rw [eq]
      cases negative v z <;> simp [center]
    have sign : negative p t = negative v z := by
      rw [eq]
      cases negative v z <;> simp [center, negative, pos, Nat.ne_of_gt pos]
    obtain ⟨l, r⟩ := wide_cut hi p.natAbs
    have same : wide p.natAbs = wide v.natAbs := by omega
    rw [rounded, rounded, same, sign]

/-- Two independent ways to recognize a hidden addend at a midpoint.
The parameters are the addend, wide sum and separately rounded product. -/
def Info (c x y : Nat) :=
  ∀ i < 0x7f80, code i = x%0x80000000 →
    (Far i (c%32768) ↔ c%32768 ≠ 0 ∧ y = x) ∧
    (Far i (c%32768) → 2 * (value 128 (c%32768) * 2^133) ≤ ulp i)

private theorem finite_info {p a : Int} {z t : Bool} (hp : Small 65025 p)
    (ha : a.natAbs = value 128 (c%32768) * 2^133) :
    Info c (rounded (p+a) z) (rounded p t) := by
  intro i hi eq
  have hit := eq.trans (parts (p+a) z).1
  rw [product_at hp hi hit]
  rcases locate (z := z) hp ha hi hit with ⟨far, same, nz⟩ | ⟨no, same⟩
  · refine ⟨⟨fun _ => ⟨far.1, same⟩, fun _ => far⟩, fun _ => ?_⟩
    obtain ⟨down, up⟩ := wide_cut hi (p+a).natAbs
    rw [← ha]
    unfold center at same
    cases sign : negative (p+a) z <;> rw [sign] at same
    · have pos : 0 ≤ p+a := by simp [negative] at sign; omega
      change p = ↑(mid i) at same
      omega
    · have neg : p+a ≤ 0 := by simp [negative] at sign; omega
      change p = -↑(mid i) at same
      omega
  · refine ⟨⟨fun far => False.elim (no far), ?_⟩, fun far => False.elim (no far)⟩
    rintro ⟨nz, equal⟩
    have gt := increasing (n := 128) (by decide) (Nat.pos_of_ne_zero nz)
    rw [show value 128 0 = 0 by rfl] at gt
    omega

private theorem info_sum {p a : Exact} {n : DWord} (hn : Odd.wideNaN n)
    (hp : Product p) (ha : Addend c a) :
    Info c (write .binary32 .nearest n.toNat ((p.add .nearest a).scale 32))
      (write .binary32 .nearest n.toNat ((p.add .nearest (.finite 0 false)).scale 32)) := by
  have nan (y : Nat) : Info c n.toNat y := by
    intro i hi eq
    change 0x7f800000 < n.toNat%0x80000000 at hn
    unfold code at eq
    omega
  have inf (b : Bool) (y : Nat) : Info c (Format.binary32.pack b 0x7f800000) y := by
    intro i hi eq
    have bound := (Format.packed (f := .binary32) b (m := 0x7f800000) (by decide)).1
    change _ % 0x80000000 = _ at bound
    unfold code at eq
    omega
  cases p <;> cases a <;> simp only [Exact.add]
  all_goals first
    | exact nan _
    | exact inf _ _
    | split <;> first | exact nan _ | exact inf _ _
    | skip
  simp only [finite_write, Int.add_zero]
  exact finite_info (hp _ _ rfl) (ha _ _ rfl).1

theorem info {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    Info c.toNat (rn n a b c).toNat (rn n a b 0).toNat := by
  have bound (a b c : Exact) : fma .binary32 .nearest n.toNat a b c < 2^32 :=
    write_bound (f := .binary32) n.isLt _ _
  simp only [rn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound ..), Odd.read_shift]
  simp only [fma, Odd.mul_scale, Odd.bfloat.units, Odd.twice, Odd.add_scale]
  have zero : (read .bfloat16 (0 : Word).toNat).scale Format.bfloat16.q = .finite 0 false := by decide +kernel
  rw [zero]
  exact info_sum hn (product _ _) (addend _)

abbrev Inputs := Word × Word × Word
def wideResult (n : DWord) (t : Inputs) := rn n t.1 t.2.1 t.2.2
def side (t : Inputs) := t.2.2
def target (n : DWord) (t : Inputs) := reference n t.1 t.2.1 t.2.2

end AsIf.BFOne.Message
