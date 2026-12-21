import AsIf.Optimizations.FP4Peak
import AsIf.Optimizations.NVCancel

/-!
Can a packed matrix kernel split an FMA using just the Q8 activation?
The stored half and all Q8 codes are fixed. Every weight nibble, every
legal E4M3FN scale, and every finite binary32 accumulator (with +0 as
the only zero) remain available to the adversary.
-/

namespace AsIf.Optimizations.NVGuard
open Format Grid NVMinimal NVScale NVGrid.Attain FP4Peak NVCancel

set_option exponentiation.threshold 512

private abbrev F := binary32

def Safe (nan : Nat) (qs : List Int) (d : Half) : Prop :=
  ∀ g : Group, g.d = d → g.lanes.map Lane.q = qs →
    ∀ v : Int, v.natAbs ≤ value F.n F.last → g.step nan (word v) = split g nan (word v)

private theorem decoded (ls : List Lane) :
    NVGrid.Attain (ls.map Lane.q) (ls.map Lane.raw).sum := by
  induction ls with
  | nil => exact .nil
  | cons a ls ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, Lane.raw, Int.mul_comm]
    exact .cons a.nibble ih

private theorem realize {qs : List Int} {z : Int} (h : NVGrid.Attain qs z)
    (legal : ∀ q ∈ qs, q.natAbs ≤ 127) :
    ∃ ls : List Lane, ls.map Lane.q = qs ∧ (ls.map Lane.raw).sum = z := by
  induction h with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons q qs z w _ ih =>
    obtain ⟨ls, proj, exactValue⟩ := ih fun b hb => legal b (List.mem_cons_of_mem _ hb)
    refine ⟨⟨w, q, legal q List.mem_cons_self⟩ :: ls, ?_, ?_⟩
    · rw [List.map_cons, proj]
    · rw [List.map_cons, List.sum_cons, exactValue, Int.mul_comm q]; rfl

private theorem finite (g : Group) (eq : rn (total g.terms) = total g.terms) :
    ∃ i, value F.n i = (total g.terms).natAbs := by
  have t := congrArg Int.natAbs eq
  rw [rn_eq] at t
  refine ⟨round F 1 (total g.terms).natAbs, ?_⟩
  split at t <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using t

/-- A finite half is written in units of 2⁻²⁴ and the Q8 and FP4 codes
are integers. Here common powers of two are factored out explicitly. -/
private theorem combine (g : Group) {a m k r : Nat}
    (raw : g.raw.natAbs = a * 2^k) (half : value binary16.n g.d.val = m * 2^r) :
    (total g.terms).natAbs =
      a * m * Dyadic.mant 8 g.s.val * 2^(k + r + Dyadic.shift 8 g.s.val + 115) := by
  rw [g.sum, Int.natAbs_mul, Int.natAbs_natCast, raw, productUnits, half, Dyadic.fields]
  simp only [Nat.pow_add]
  ac_rfl

private theorem mag {a k r : Nat} {y z : Int} (eq : z = y * 2^k)
    (hy : y.natAbs = a * 2^r) : z.natAbs = a * 2^(r+k) := by
  rw [eq, Int.natAbs_mul, Int.natAbs_pow, hy, Nat.mul_assoc, Nat.pow_add]
  rfl

/-- Sharp criterion. The constant 15 is the largest odd significand
of a legal weight scale. The guard does not inspect the weight data. -/
theorem safe_iff (nan : Nat) {qs cs : List Int} {k r m : Nat} {d : Half}
    (len : qs.length ≤ 16) (legal : ∀ q ∈ qs, q.natAbs ≤ 127)
    (scale : qs = cs.map fun c => c * 2^k) (norm : Normalized cs)
    (half : value binary16.n d.val = m * 2^r) (odd : m % 2 = 1) :
    Safe nan qs d ↔ peak cs * m * 15 < 2^24 := by
  constructor
  · intro safe
    obtain ⟨parity, j, _, hit⟩ := attained norm
    let a := (↑(peak cs * 2^j : Nat) : Int)
    have reach : NVGrid.Attain qs (a * 2^k) := by
      rw [scale, NVGrid.Attain.scale]
      exact ⟨a, hit, rfl⟩
    obtain ⟨ls, proj, total⟩ := realize reach legal
    let g : Group := ⟨15, d, ls, by rw [← proj, List.length_map] at len; exact len⟩
    obtain ⟨i, eq⟩ := finite g ((universal g nan).mp (safe g rfl proj))
    have raw : g.raw.natAbs = peak cs * 2^(j+k) :=
      mag total (Int.natAbs_natCast _)
    rw [combine g raw half, show Dyadic.mant 8 g.s.val = 15 by
      change Dyadic.mant 8 (15 : NVBlock.Scale).val = 15
      decide] at eq
    exact odd_mant_lt F eq (by rw [Nat.mul_mod, Nat.mul_mod (peak cs) m, parity, odd])
  · intro check g hd proj
    apply (universal g nan).mpr
    apply rn_exact
    have reach : NVGrid.Attain (cs.map fun c => c * 2^k) g.raw := by
      rw [← scale, ← proj]
      exact decoded g.lanes
    obtain ⟨y, hit, eq⟩ := (NVGrid.Attain.scale ..).mp reach
    obtain ⟨a, j, val, le, _⟩ := factor norm hit
    have fixed : value binary16.n g.d.val = m * 2^r := hd.symm ▸ half
    have bound : (total g.terms).natAbs ≤ value F.n F.last :=
      Nat.le_trans (Nat.le_of_lt g.grid.2) (by decide)
    rw [combine g (mag eq val) fixed] at bound ⊢
    have sm : Dyadic.mant 8 g.s.val ≤ 15 := by
      unfold Dyadic.mant
      split <;> omega
    exact EFT.exists_code_of_mant F
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ le) sm) check) bound

theorem zero_scale (nan : Nat) (qs : List Int) {d : Half} (zero : d.val = 0) :
    Safe nan qs d := by
  intro g hd _
  apply (universal g nan).mpr
  rw [g.sum, productUnits, hd, zero, show value binary16.n 0 = 0 by rfl, Nat.mul_zero,
    Nat.zero_mul, Int.natCast_zero, Int.mul_zero, rn, word_zero]
  rfl

theorem zero_codes (nan : Nat) {qs : List Int} (zero : ∀ q ∈ qs, q = 0) (d : Half) :
    Safe nan qs d := by
  intro g _ proj
  apply (universal g nan).mpr
  have cap := (decoded g.lanes).bound.1
  rw [proj, NVBlock.l1, List.map_congr_left
    (show ∀ a ∈ qs, a.natAbs = (fun _ => 0) a by intro a ha; rw [zero a ha]; rfl),
    List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.mul_zero] at cap
  have val : g.raw = 0 := by unfold Group.raw; omega
  rw [g.sum, val, Int.zero_mul, rn, word_zero]
  rfl

end AsIf.Optimizations.NVGuard
