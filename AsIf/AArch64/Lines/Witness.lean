import AsIf.AArch64.Lines.CorrColumns
import AsIf.AArch64.Lines.CorrCross
import AsIf.AArch64.Lines.CorrLanes
import AsIf.AArch64.Lines.CorrelateGroup
import AsIf.AArch64.Lines.CorrelateLine
import AsIf.AArch64.Lines.UniformGroup
import AsIf.AArch64.Lines.UniformGroups
import AsIf.AArch64.Lines.UniformLine
import AsIf.Machine.Lines.Witness

/-!
The theorems about the seven functions for lines and lanes in the AArch64 image, and about the loop
over the groups in the image of the ndimage filter, are about something: for each there is a state
in which all their hypotheses hold.
-/

namespace AsIf.AArch64.Lines.Witness

open AsIf.Machine AsIf.Machine.Sym AsIf.Math64 AsIf.Machine.Lines.Witness

/-- With the image `P` there is a call of `d` with all hypotheses of `Fn`, for arguments and a heap
with `want`. -/
def MetIn (P : List Chunk) (d : HCallee) (want : List W64 → Heap → Prop) : Prop :=
  ∃ (E : Env) (s : State) (R : Rest) (h : Heap) (args : List W64),
    s.pc = E.base + BitVec.ofNat 64 d.call.id ∧
      Ready A64.abi P E d.call.frame (R.of s) ∧ Args s d.call.args args ∧
      h.In R s ∧ d.pre args h ∧ want args h

/-- The same for the image of the loops over arrays. -/
abbrev Met := MetIn [text, rodata]

theorem met {P : List Chunk} {d : HCallee} {want : List W64 → Heap → Prop} {args : List W64}
    {h : Heap} (hc : Call.plain A64.abi d.call = true) (len : args.length = d.call.args.length)
    (p : d.pre args h) (w : want args h) (up : ∀ a, h.rd a = true → 2^41 ≤ a)
    (hP : separate 0x10000 P = true := by decide +kernel) : MetIn P d want := by
  obtain ⟨E, s, R, pc, r, a, i⟩ := exists_start A64.abi P d.call args 0#64 h
    hP (by decide +kernel) A64.plain hc len up
  exact ⟨E, s, R, h, args, pc, r, a, i, p, w⟩

theorem uniform_line : Met UniformLine.self fun _ _ => True := by
  obtain ⟨h, i, o, p, up⟩ := uniform_line_met 100#64 5#64 (by decide) (by decide) (by decide)
  exact met (args := [i, o, 100#64, 5#64]) (h := h) (by decide) rfl p trivial up

theorem uniform_group : Met UniformGroup.self fun _ _ => True := by
  obtain ⟨h, i, o, p, up⟩ := uniform_group_met 100#64 5#64 (by decide) (by decide) (by decide)
  exact met (args := [i, o, 100#64, 5#64]) (h := h) (by decide) rfl p trivial up

/-- The numbers of lines, of results in a line, and of numbers in a mean are these. -/
def Sizes (lines length size : W64) (args : List W64) (_ : Heap) : Prop :=
  args.drop 2 = [lines, length, size]

/-- For 40 lines, which are two groups of 16 and 8 lines more, with 100 results each. -/
theorem uniform_groups : MetIn [Ndimage.text, Ndimage.rodata] Ndimage.UniformGroups.self
    (Sizes 40#64 100#64 5#64) := by
  obtain ⟨h, i, o, p, -, -, up⟩ := uniform_groups_met 40#64 100#64 5#64 2#64 2#64 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact met (args := [i, o, 40#64, 100#64, 5#64]) (h := h) (by decide) rfl p rfl up

/-- The filter of the call has `k` in its field `symmetric`. -/
def Has (k : W64) (args : List W64) (h : Heap) : Prop :=
  Machine.Lines.Correlate.flag h (args.getD 3 0#64) = k

/-- For each kind of filter. -/
theorem correlate_line (k : W64) (hk : k.toNat < 2^32) : Met CorrelateLine.self (Has k) := by
  obtain ⟨h, i, o, f, p, -, -, e, up⟩ := correlate_met 1 3#64 3#64 100#64 k (by decide)
    (by decide) (by decide) (by decide) hk (.inr rfl)
  exact met (args := [i, o, 100#64, f]) (h := h) (by decide) rfl p e up

theorem correlate_group (k : W64) (hk : k.toNat < 2^32) : Met CorrelateGroup.self (Has k) := by
  obtain ⟨h, i, o, f, p, -, -, e, up⟩ := correlate_met 16 3#64 3#64 100#64 k (by decide)
    (by decide) (by decide) (by decide) hk (.inr rfl)
  exact met (args := [i, o, 100#64, f]) (h := h) (by decide) rfl p e up

theorem corr_columns : Met CorrColumns.self fun _ _ => True := by
  obtain ⟨h, v, m, q, d, e, p, up⟩ := columns_met 0x3ff0000000000000#64 100#64 (by decide)
  exact met (args := [v, 0x3ff0000000000000#64, m, q, d, e, 100#64]) (h := h) (by decide) rfl p
    trivial up

theorem corr_cross : Met CorrCross.self fun _ _ => True := by
  obtain ⟨h, c, m, w, p, up⟩ := cross_met 100#64 50#64 10#64 (by decide) (by decide) (by decide)
  exact met (args := [c, m, w, 100#64, 50#64, 10#64]) (h := h) (by decide) rfl p trivial up

theorem corr_lanes : Met CorrLanes.self fun _ _ => True := by
  obtain ⟨h, a, q, c, p, -, -, -, up⟩ := lanes_met 100#64 50#64 32#64 (by decide) (by decide)
    (by decide)
  exact met (args := [a, q, c]) (h := h) (by decide) rfl p trivial up

end AsIf.AArch64.Lines.Witness
