import AsIf.Optimizations.BFOne.Midpoint

/-!
Connect the midpoint argument to a signed FMA on raw inputs. Widening
each input scales it by 2^16 on the wide grid. The exact sum on the
wide product grid is therefore 2^32 times the narrow-grid sum.
-/

namespace AsIf.BFOne
open Grid AsIf.Dyadic Fused X86

/-- Natural-number form for a 16-bit addend and a 32-bit FMA result. -/
def narrow (c x : Nat) :=
  let j := x % 0x80000000
  let s := decide (0x80000000 ≤ x)
  if 0x7f800000 < j then (x / 65536) ||| 64
  else Format.bfloat16.pack s (reduce j (c % 32768) (s == decide (32768 ≤ c)))

def Product (p : Exact) : Prop :=
  ∀ x z, p = .finite x z → Small 65025 x

def Addend (c : Nat) (a : Exact) : Prop :=
  ∀ x z, a = .finite x z → x.natAbs = value 128 (c%32768) * 2^133 ∧
    (x ≠ 0 → (32768 ≤ c ↔ x < 0))

private theorem factor (i : Nat) (v : Int) (b : Bool)
    (h : read .bfloat16 i = .finite v b) : Small 255 v := by
  simp only [Fused.read] at h
  split at h
  · contradiction
  split at h
  · contradiction
  obtain ⟨rfl, _⟩ := Exact.finite.inj h
  refine ⟨_, shift 128 (i%32768), ?_, mant_bound (i%32768)⟩
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> rfl

theorem product (x y : Nat) : Product ((read .bfloat16 x).mul (read .bfloat16 y)) := by
  intro p z h
  cases hx : read .bfloat16 x <;> cases hy : read .bfloat16 y <;>
    simp only [hx, hy, Exact.mul] at h
  all_goals try first | contradiction | (split at h <;> contradiction)
  obtain ⟨rfl, _⟩ := Exact.finite.inj h
  obtain ⟨u,e,hu,bu⟩ := factor _ _ _ hx
  obtain ⟨v,f,hv,bv⟩ := factor _ _ _ hy
  exact ⟨u*v, e+f, by rw [Int.natAbs_mul, hu, hv, Nat.pow_add, Nat.mul_mul_mul_comm],
    Nat.mul_le_mul bu bv⟩

theorem addend (c : Nat) : Addend c ((read .bfloat16 c).scale 133) := by
  intro x z h
  simp only [Fused.read] at h
  split at h
  · contradiction
  split at h
  · contradiction
  simp only [Exact.scale, Exact.finite.injEq] at h
  obtain ⟨rfl, _⟩ := h
  let m := value 128 (c%32768)
  let v : Int := (if decide (32768 ≤ c) then -(m : Int) else (m : Int)) * ↑(2^133 : Nat)
  change v.natAbs = m * 2^133 ∧ (v ≠ 0 → (32768 ≤ c ↔ v < 0))
  unfold v
  simp only [decide_eq_true_eq]
  split <;> simp only [Int.neg_mul, ← Int.natCast_mul, Int.natAbs_neg, Int.natAbs_natCast,
    true_and] <;> intro nz <;> omega

private theorem scaled_round (z : Nat) :
    round .binary32 (2^149) (z*2^32) = wide z := by
  have eq : (2^117) * (z * 2^32) = 2^149 * z := by
    rw [Nat.mul_comm z, ← Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_antisymm (round_mono _ (by decide) (by decide) (Nat.le_of_eq eq))
    (round_mono _ (by decide) (by decide) (Nat.le_of_eq eq.symm))

theorem finite_write (n : Nat) (v : Int) (z : Bool) :
    write .binary32 .nearest n ((Exact.finite v z).scale 32) =
    Format.binary32.pack (negative v z) (wide v.natAbs) := by
  simp only [write, Exact.scale, Odd.neg_scale, Fused.magnitude, Int.natAbs_mul,
    Int.natAbs_natCast]
  exact congrArg (Format.binary32.pack _) (scaled_round _)

private theorem narrow_pack (c : Nat) (s : Bool) {j : Nat} (b : j ≤ 0x7f800000) :
    narrow c (Format.binary32.pack s j) =
      Format.bfloat16.pack s (reduce j (c%32768) (s == decide (32768 ≤ c))) := by
  have ⟨eq, neg⟩ := Format.packed (f := .binary32) s
    (m := j) (by change _ < 0x80000000; omega)
  change _ % 0x80000000 = _ at eq
  change decide (0x80000000 ≤ _) = _ at neg
  simp only [narrow, eq, Nat.not_lt.mpr b, ↓reduceIte]
  exact congrArg (fun t => Format.bfloat16.pack t
    (reduce j (c%32768) (t == decide (32768 ≤ c)))) neg

private theorem finite_narrow {c : Nat} {p a : Int}
    (hp : Small 65025 p) (ha : a.natAbs = value 128 (c%32768) * 2^133)
    (hs : a ≠ 0 → (32768 ≤ c ↔ a < 0)) (z : Bool) (n nan : Nat) :
    narrow c (write .binary32 .nearest n ((Exact.finite (p+a) z).scale 32)) =
      write .bfloat16 .nearest nan (.finite (p+a) z) := by
  let s := negative (p+a) z
  have b : wide (p+a).natAbs ≤ 0x7f800000 := (round_correct .binary32
    (by decide : 0 < 2^117) _).1
  rw [finite_write]
  change narrow c (Format.binary32.pack s (wide (p+a).natAbs)) =
    Format.bfloat16.pack s (round .bfloat16 (2^133) (p+a).natAbs)
  rw [narrow_pack _ _ b]
  apply congrArg (Format.bfloat16.pack s)
  cases h : s
  · have positive : 0 ≤ p+a := by simp [s, negative] at h; omega
    apply magnitude hp ha (Int.natAbs_of_nonneg positive).symm
    intro nz
    rw [beq_iff_eq, eq_comm (a := false), decide_eq_false_iff_not]
    have := hs nz
    omega
  · have negative' : p+a ≤ 0 := by simp [s, negative] at h; omega
    have hsum : -p + -a = (↑(p+a).natAbs : Int) := by
      rw [Int.ofNat_natAbs_of_nonpos negative', Int.neg_add]
    have hp' : Small 65025 (-p) := by simpa only [Small, Int.natAbs_neg] using hp
    apply magnitude hp' (by rw [Int.natAbs_neg]; exact ha) hsum
    intro nz
    rw [beq_iff_eq, eq_comm (a := true), decide_eq_true_eq]
    have := hs (by omega)
    omega

theorem finish {c : Nat} {p a : Exact} {n : DWord} (hn : Odd.wideNaN n)
    (hp : Product p) (ha : Addend c a) :
    narrow c (write .binary32 .nearest n.toNat ((p.add .nearest a).scale 32)) =
      write .bfloat16 .nearest (BF16.spec n) (p.add .nearest a) := by
  have nan : narrow c n.toNat = BF16.spec n := by
    simp only [narrow, BF16.spec, show 0x7f800000 < n.toNat % 0x80000000 from hn,
      ↓reduceIte]
  have inf (s : Bool) : narrow c (Format.binary32.pack s 0x7f800000) =
      Format.bfloat16.pack s 0x7f80 := by
    have h := bump_bound (0x7f800000/65536) (c%32768) (s == decide (32768 ≤ c))
    have eq : reduce 0x7f800000 (c%32768) (s == decide (32768 ≤ c)) = 0x7f80 := by
      unfold reduce; omega
    rw [narrow_pack _ _ (Nat.le_refl _), eq]
  cases p <;> cases a <;> simp only [Exact.add]
  all_goals first
    | exact nan
    | exact inf _
    | exact finite_narrow (hp _ _ rfl) (ha _ _ rfl).1 (ha _ _ rfl).2 _ _ _
    | split <;> first | exact nan | exact inf _

def rn (n : DWord) (a b c : Word) : DWord :=
  let ext x := read .binary32 (Odd.shiftIn x).toNat
  BitVec.ofNat 32 (fma .binary32 .nearest n.toNat (ext a) (ext b) (ext c))

theorem correct {n : DWord} (hn : Odd.wideNaN n) (a b c : Word) :
    narrow c.toNat (rn n a b c).toNat =
      fma .bfloat16 .nearest (BF16.spec n) (read .bfloat16 a.toNat)
        (read .bfloat16 b.toNat) (read .bfloat16 c.toNat) := by
  have bound (a b c : Exact) : fma .binary32 .nearest n.toNat a b c < 2^32 :=
    write_bound (f := .binary32) n.isLt _ _
  simp only [rn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound ..), Odd.read_shift]
  simp only [fma, Odd.mul_scale, Odd.bfloat.units, Odd.twice, Odd.add_scale]
  exact finish hn (product _ _) (addend _)

end AsIf.BFOne
