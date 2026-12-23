import AsIf.MathCore.LogCauchySweep1
import AsIf.MathCore.LogCauchySweep2
import AsIf.MathCore.LogCauchySweep3
import AsIf.MathCore.LogCauchySweep4
import AsIf.MathCore.LogCauchySweep5
import AsIf.MathCore.LogCauchyHits1
import AsIf.MathCore.LogCauchyHits2
import AsIf.MathCore.LogCauchyHits3
import AsIf.MathCore.LogCauchyHits4
import AsIf.MathCore.LogCauchyHits5

/-! What the sweeps, the walks and the listed inputs of `log_cauchy_pdff` prove together. -/

namespace AsIf.LogCauchy
open MathCore EFT EFT.Lane Alg Grid Packed Sweep Cross

variable {b m : Nat}

theorem runs_ok : (runs.all fun u => u.ok) = true := by decide +kernel

theorem binades_clear : ∀ b ∈ List.range' 114 36, binadeClear b = true ∧ skipsOk b = true := by
  have c {b : Nat} {l : List Nat} (h : binadeClear b = true ∧ skipsOk b = true)
      (t : ∀ a ∈ l, binadeClear a = true ∧ skipsOk a = true) :
      ∀ a ∈ b::l, binadeClear a = true ∧ skipsOk a = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c ⟨clear114, skips114⟩ <|
    c ⟨clear115, skips115⟩ <|
    c ⟨clear116, skips116⟩ <|
    c ⟨clear117, skips117⟩ <|
    c ⟨clear118, skips118⟩ <|
    c ⟨clear119, skips119⟩ <|
    c ⟨clear120, skips120⟩ <|
    c ⟨clear121, skips121⟩ <|
    c ⟨clear122, skips122⟩ <|
    c ⟨clear123, skips123⟩ <|
    c ⟨clear124, skips124⟩ <|
    c ⟨clear125, skips125⟩ <|
    c ⟨clear126, skips126⟩ <|
    c ⟨clear127, skips127⟩ <|
    c ⟨clear128, skips128⟩ <|
    c ⟨clear129, skips129⟩ <|
    c ⟨clear130, skips130⟩ <|
    c ⟨clear131, skips131⟩ <|
    c ⟨clear132, skips132⟩ <|
    c ⟨clear133, skips133⟩ <|
    c ⟨clear134, skips134⟩ <|
    c ⟨clear135, skips135⟩ <|
    c ⟨clear136, skips136⟩ <|
    c ⟨clear137, skips137⟩ <|
    c ⟨clear138, skips138⟩ <|
    c ⟨clear139, skips139⟩ <|
    c ⟨clear140, skips140⟩ <|
    c ⟨clear141, skips141⟩ <|
    c ⟨clear142, skips142⟩ <|
    c ⟨clear143, skips143⟩ <|
    c ⟨clear144, skips144⟩ <|
    c ⟨clear145, skips145⟩ <|
    c ⟨clear146, skips146⟩ <|
    c ⟨clear147, skips147⟩ <|
    c ⟨clear148, skips148⟩ <|
    c ⟨clear149, skips149⟩ <|
    fun _ h => absurd h List.not_mem_nil

/-- Runs that follow each other from `a` to `z`. -/
def chain (z : Nat) : List Run → Nat → Bool
  | [], a => Nat.beq a z
  | u::l, a => Nat.beq u.lo a && chain z l u.hi

theorem chain_spec {l : List Run} {a z : Nat} (h : chain z l a = true) (lo : a ≤ m) (hi : m < z) :
    ∃ u ∈ l, u.lo ≤ m ∧ m < u.hi := by
  induction l generalizing a with
  | nil => have := Nat.beq_eq.mp h; omega
  | cons u l ih =>
    rw [chain, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases c : m < u.hi
    · exact ⟨u, List.mem_cons_self, by omega, c⟩
    · obtain ⟨v, hv, r⟩ := ih h.2 (by omega)
      exact ⟨v, List.mem_cons_of_mem _ hv, r⟩

/-- The significand in the last binade from which the results are at least 32. -/
def turn : Nat := 10026902
def last (b : Nat) : Nat := cond (Nat.beq b 149) turn (2^24)

theorem runs_cover : ((List.range' 114 36).all fun b =>
    chain (last b) (runs.filter fun u => Nat.beq u.b b) (2^23)) = true := by decide +kernel

theorem turn_ok : exactOk 149 turn = true ∧ 32*U + 2^23 ≤ exact 149 turn ∧ 2^23 ≤ turn ∧ turn < 2^24 := by
  decide +kernel

/-- **Every input below the turn** is in a run, and if the run lists it, then the kernel has checked it. -/
theorem run_of (hb : 114 ≤ b) (hb' : b < 150) (lo : 2^23 ≤ m) (hi : m < last b) :
    ∃ u ∈ runs, u.b = b ∧ u.lo ≤ m ∧ m < u.hi ∧ u.ok = true ∧ u.clear (moments (28+6*u.k) u.k) = true ∧
      (m ∉ u.skip ∨ pointOk (codeOf b m) = true) := by
  have mem' := List.mem_range'_1.mpr (show 114 ≤ b ∧ b < 114+36 by omega)
  have c := List.all_eq_true.mp runs_cover b mem'
  obtain ⟨u, mem, l1, l2⟩ := chain_spec c lo hi
  have mem2 := mem
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  have e := Nat.beq_eq.mp e
  obtain ⟨cl, sk⟩ := binades_clear b mem'
  refine ⟨u, mem, e, l1, l2, List.all_eq_true.mp runs_ok u mem, binade_run mem (e ▸ cl), ?_⟩
  by_cases s : m ∈ u.skip
  · right
    have := List.all_eq_true.mp (List.all_eq_true.mp sk u mem2) m s
    rwa [Nat.ble_eq.mpr l1, Nat.blt_eq.mpr l2, Bool.and_self, Bool.not_true, Bool.false_or] at this
  · exact .inl s

theorem hits5_ok : walk5.hits.all hitOk = true := LogTools.of_parts 60 5 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits5_0
  | 1, _ => exact hits5_1
  | 2, _ => exact hits5_2
  | 3, _ => exact hits5_3
  | 4, _ => exact hits5_4
theorem hits6_ok : walk6.hits.all hitOk = true := LogTools.of_parts 60 9 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits6_0
  | 1, _ => exact hits6_1
  | 2, _ => exact hits6_2
  | 3, _ => exact hits6_3
  | 4, _ => exact hits6_4
  | 5, _ => exact hits6_5
  | 6, _ => exact hits6_6
  | 7, _ => exact hits6_7
  | 8, _ => exact hits6_8
theorem hits7_ok : walk7.hits.all hitOk = true := LogTools.of_parts 60 7 (by decide +kernel) fun i h => by
  match i, h with
  | 0, _ => exact hits7_0
  | 1, _ => exact hits7_1
  | 2, _ => exact hits7_2
  | 3, _ => exact hits7_3
  | 4, _ => exact hits7_4
  | 5, _ => exact hits7_5
  | 6, _ => exact hits7_6

end AsIf.LogCauchy
