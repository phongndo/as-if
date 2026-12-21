import AsIf.X86.StreamHint

/-!
A variant for exact coverage of the lines that intersect one tile.
A variable final hint handles partial chunks and unaligned starts.
The guarantee concerns addresses issued, independent of cache policy.
-/
namespace AsIf.X86.StreamHint

def site (p : Nat) (last : Prop) (k : Nat) : Prop :=
  k = 0 ∨ k = 64 ∨
  (k = 128 ∧ (48 ≤ p % 64 ∨ last)) ∨
  (k = 143 ∧ last ∧ 48 < p % 64)

def issued (base count j k : Nat) : Prop :=
  j < count ∧ site (base + 144*j) (j+1 = count) k

theorem valid {base count j k : Nat} (h : issued base count j k) : 144*j + k < 144*count := by
  unfold issued site at h
  omega

private theorem one (p t : Nat) (last : Prop) (bound : t < 144) :
    (∃ k, site p last k ∧ line 64 (p+k) = line 64 (p+t)) ∨
    (¬last ∧ line 64 (p+144) = line 64 (p+t)) := by
  unfold line
  by_cases e : (p+t) / 64 = p / 64
  · exact .inl ⟨0, .inl rfl, e.symm⟩
  by_cases f : (p+t) / 64 = (p+64) / 64
  · exact .inl ⟨64, .inr (.inl rfl), f.symm⟩
  by_cases h : last
  · left
    by_cases g : (p+t) / 64 = (p+128) / 64
    · exact ⟨128, .inr (.inr (.inl ⟨rfl, .inr h⟩)), g.symm⟩
    · exact ⟨143, .inr (.inr (.inr ⟨rfl, h, by omega⟩)), by omega⟩
  by_cases g : 48 ≤ p % 64 ∧ (p+t) / 64 = (p+128) / 64
  · exact .inl ⟨128, .inr (.inr (.inl ⟨rfl, .inl g.1⟩)), g.2.symm⟩
  exact .inr ⟨h, by omega⟩

/-- Every byte in a tile has a hint to its line. -/
theorem covered {base count y : Nat} (bound : y < 144*count) :
    ∃ j k, issued base count j k ∧ line 64 (base+144*j+k) = line 64 (base+y) := by
  let j := y / 144
  have pos : j < count := by unfold j; omega
  have eq : base + 144*j + y%144 = base + y := by unfold j; omega
  have h := one (base + 144*j) (y%144) (j+1 = count) (by omega)
  rw [eq] at h
  rcases h with ⟨k, hk, hit⟩ | ⟨ne,hit⟩
  · exact ⟨j, k, ⟨pos, hk⟩, hit⟩
  refine ⟨j+1, 0, ⟨by omega, .inl rfl⟩, ?_⟩
  rwa [show base+144*(j+1)+0 = base+144*j+144 by omega]

private theorem before (p k : Nat) (h : site p False k) :
    line 64 (p+k) < line 64 (p+144) := by
  unfold line
  simp only [site, and_false, false_and, or_false] at h
  rcases h with rfl|rfl|⟨rfl, a⟩ <;> omega

private theorem prior {base count j k m t : Nat} (h : issued base count j k)
    (g : issued base count m t) (hj : j < m) :
    line 64 (base+144*j+k) < line 64 (base+144*m+t) := by
  have ne : j+1 ≠ count := by have := g.1; omega
  have s := h.2
  rw [eq_false ne] at s
  have := before _ _ s
  exact Nat.lt_of_lt_of_le this (Nat.div_le_div_right (by omega))

/-- No two hints hit the same line, even at an unaligned boundary. -/
theorem once {base count j k m t : Nat} (h : issued base count j k)
    (g : issued base count m t)
    (eq : line 64 (base+144*j+k) = line 64 (base+144*m+t)) : j = m ∧ k = t := by
  rcases Nat.lt_trichotomy j m with l|rfl|r
  · exact False.elim ((Nat.ne_of_lt (prior h g l)) eq)
  · have a := h.2
    have b := g.2
    unfold site at a b
    unfold line at eq
    omega
  · exact False.elim ((Nat.ne_of_lt (prior g h r)) eq.symm)

end AsIf.X86.StreamHint
