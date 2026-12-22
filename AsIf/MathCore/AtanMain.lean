import AsIf.MathCore.AtanCore

/-! `as_if_atanf_cr`: its branches, and a fast evaluation of its double-word result. -/

namespace AsIf.Atan
open MathCore EFT.Lane Alg

variable {x : W}

def mag (x : W) : W := x &&& 0x7fffffff#32
def sign (x : W) : W := x &&& 0x80000000#32

theorem mag_toNat (x : W) : (mag x).toNat = x.toNat % 2^31 := mag_eq x

theorem ult_t {a b : W} (h : a.toNat < b.toNat) : BitVec.ult a b = true := decide_eq_true h
theorem ult_f {a b : W} (h : b.toNat ≤ a.toNat) : BitVec.ult a b = false :=
  decide_eq_false (Nat.not_lt.mpr h)
theorem ule_t {a b : W} (h : a.toNat ≤ b.toNat) : BitVec.ule a b = true := decide_eq_true h
theorem ule_f {a b : W} (h : b.toNat < a.toNat) : BitVec.ule a b = false :=
  decide_eq_false (Nat.not_le.mpr h)

/-- The magnitude before the table of hard inputs is consulted. -/
def main (a : W) : W := fadd (asif_atan_pos_df a).hi (asif_atan_pos_df a).lo

def bloom (a : W) : Bool :=
  (((ASIF_BLOOM1_ATAN >>> ((a * 0x9e3779b1#32) >>> 26).toNat) &&&
    (ASIF_BLOOM2_ATAN >>> ((a * 0x85ebca6b#32) >>> 26).toNat)) &&& 1#64) != 0#64

def lookup (s a : W) : Option W :=
  search (fun k => cond (a == at1 (at2 ASIF_HARD_ATAN (BitVec.ofNat 32 k)) 0#32)
    (some (s ||| at1 (at2 ASIF_HARD_ATAN (BitVec.ofNat 32 k)) 1#32)) none) 11

attribute [local irreducible] fadd fsub fmul fdiv fmaf fneg rintf toInt ofInt asif_df_add asif_df_add_f
  asif_df_mul asif_df_mul_f asif_df_div in
theorem shape (x : W) : as_if_atanf_cr x = cond (BitVec.ult 0x7f800000#32 (mag x)) (fadd x x)
    (cond (BitVec.ult (mag x) 0x39800000#32) x
    (cond (BitVec.ule 0x4d000000#32 (mag x)) (sign x ||| 0x3fc90fdb#32)
    (cond (bloom (mag x)) (match lookup (sign x) (mag x) with
      | some r => r
      | none => sign x ||| main (mag x)) (sign x ||| main (mag x))))) := by
  rfl

/-! ### Neighbouring words -/

theorem value_bound (i : Nat) : Grid.value F.n i ≤ (2^24-1)*Grid.spacing F.n i := by
  have := Division.mant_lt (n := 2^23) (by decide) i
  change Dyadic.mant (2^23) i*Grid.spacing (2^23) i ≤ (2^24-1)*Grid.spacing (2^23) i
  exact Nat.mul_le_mul_right _ (by omega)

/-- The word before `n` is at least `value n/2^24` away. -/
theorem steps_low {n : Nat} (h : 0 < n) : Grid.value F.n n + 2^24*Grid.value F.n (n-1) ≤ 2^24*Grid.value F.n n := by
  have s := Grid.step (n := F.n) (by decide) (n-1)
  rw [show n-1+1 = n by omega] at s
  have b := value_bound (n-1)
  omega

/-! ### The branches -/

theorem eq_nan (h : 0x7f800000 < x.toNat % 2^31) : as_if_atanf_cr x = fadd x x := by
  rw [← mag_toNat] at h
  rw [shape, ult_t (by change 0x7f800000 < _; omega)]
  rfl

theorem eq_tiny (h : x.toNat % 2^31 < 0x39800000) : as_if_atanf_cr x = x := by
  rw [← mag_toNat] at h
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_t (by change _ < 0x39800000; omega)]
  rfl

theorem eq_large (lo : 0x4d000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 ≤ 0x7f800000) :
    as_if_atanf_cr x = sign x ||| 0x3fc90fdb#32 := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x39800000 ≤ _; omega),
    ule_t (by change 0x4d000000 ≤ _; omega)]
  rfl

theorem lookup_hit : ∀ l ∈ ASIF_HARD_ATAN, ∀ s : W, bloom (at1 l 0#32) = true ∧
    lookup s (at1 l 0#32) = some (s ||| at1 l 1#32) := by
  simp only [ASIF_HARD_ATAN, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun s => ⟨by decide +kernel, rfl⟩

theorem lookup_miss {s a : W} (h : a ∉ ASIF_HARD_ATAN.map fun l => at1 l 0#32) : lookup s a = none := by
  apply search_none
  intro i hi
  have all : ((List.range 11).all fun i => (ASIF_HARD_ATAN.map fun l => at1 l 0#32).contains
      (at1 (at2 ASIF_HARD_ATAN (BitVec.ofNat 32 i)) 0#32)) = true := by decide +kernel
  have ne : a ≠ at1 (at2 ASIF_HARD_ATAN (BitVec.ofNat 32 i)) 0#32 := by
    intro e
    apply h
    rw [e]
    exact List.contains_iff_mem.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))
  rw [beq_eq_false_iff_ne.mpr ne]
  rfl

/-- The table entry of the input, or the rounded sum. -/
theorem eq_main (lo : 0x39800000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x4d000000) :
    (∃ l ∈ ASIF_HARD_ATAN, mag x = at1 l 0#32 ∧ as_if_atanf_cr x = sign x ||| at1 l 1#32) ∨
    ((mag x ∉ ASIF_HARD_ATAN.map fun l => at1 l 0#32) ∧ as_if_atanf_cr x = sign x ||| main (mag x)) := by
  rw [← mag_toNat] at lo hi
  rw [shape, ult_f (by change _ ≤ 0x7f800000; omega), ult_f (by change 0x39800000 ≤ _; omega),
    ule_f (by change _ < 0x4d000000; omega)]
  by_cases h : mag x ∈ ASIF_HARD_ATAN.map fun l => at1 l 0#32
  · obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    obtain ⟨t, f⟩ := lookup_hit l hl (sign x)
    rw [← e, t, f]
    exact .inl ⟨l, hl, rfl, rfl⟩
  · rw [lookup_miss h]
    refine .inr ⟨h, ?_⟩
    cases bloom (mag x) <;> rfl

end AsIf.Atan
