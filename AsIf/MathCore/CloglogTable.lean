import AsIf.MathCore.CloglogAll

/-! The table of `as_if_cloglogf_cr`, and the ranges of its inputs. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Grid Sigmoid1
open Logit (Job floorOf)

set_option maxRecDepth 100000

theorem edge_codes : ∀ i < 125, 0x3f800001 ≤ edges.getD i 0 ∧ edges.getD i 0 ≤ 0x43000000 := by decide +kernel
theorem loss_range : ∀ i < 124, 0 < lossOf i ∧ lossOf i ≤ 2^13 := by decide +kernel
theorem edges_below : ((List.range 125).all fun i => job.edgeAt (2^30) (edges.getD i 0) (floorOf i) false) = true := by decide +kernel
theorem edges_above : ((List.range 125).all fun i => job.edgeAt (2^30) (edges.getD i 0 - 1) (floorOf i) true) = true := by decide +kernel
theorem walks_cover : ((List.range 124).all fun i =>
    coverOk ((walks.filter fun w => w.1.u == (i : Int) - 150).map (·.1.r)) true (edges.getD (i+1) 0) (edges.getD i 0)) = true := by
  decide +kernel
theorem walks_fit : (walks.all fun w => job.fits w.1) = true := by decide +kernel

theorem done : job.Done edges walks := ⟨edge_codes, loss_range, edges_below, edges_above, walks_cover, walks_fit, all_walks⟩

theorem all_closes : ∀ b ∈ closes, b.part 0 (b.hi - b.lo) = true :=
  List.forall_mem_cons.mpr ⟨close0_points, List.forall_mem_cons.mpr ⟨close1_points, List.forall_mem_cons.mpr ⟨close2_points,
  List.forall_mem_cons.mpr ⟨close3_points, List.forall_mem_cons.mpr ⟨close4_points, List.forall_mem_cons.mpr ⟨close5_points,
  List.forall_mem_cons.mpr ⟨close6_points, List.forall_mem_cons.mpr ⟨close7_points, List.forall_mem_cons.mpr ⟨close8_points,
  List.forall_mem_cons.mpr ⟨close9_points,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem directs_fit : directs.all Direct.fits = true := by decide +kernel
theorem closes_fit : closes.all Close.fits = true := by decide +kernel

/-- `b` at its place in a list that is sorted by the lower ends. -/
def put (b : Sigmoid1.Span) : List Sigmoid1.Span → List Sigmoid1.Span
  | [] => [b]
  | r::l => cond (Nat.beq r.g b.g && decide (b.lo < r.lo)) (b::r::l) (r::put b l)

theorem mem_put {b r : Sigmoid1.Span} {l : List Sigmoid1.Span} (h : r ∈ put b l) : r = b ∨ r ∈ l := by
  induction l with
  | nil => exact .inl (List.mem_singleton.mp h)
  | cons a l ih =>
    unfold put at h
    cases c : Nat.beq a.g b.g && decide (b.lo < a.lo)
    · rw [c, cond_f] at h
      rcases List.mem_cons.mp h with h | h
      · exact .inr (List.mem_cons.mpr (.inl h))
      · exact (ih h).imp_right (List.mem_cons_of_mem _)
    · rw [c, cond_t] at h
      exact (List.mem_cons.mp h)

/-- The ranges and the blocks in the order of the inputs. -/
def spansOf (D : List Direct) (C : List Close) : List Sigmoid1.Span := C.foldr (fun b l => put b.span l) (D.map (·.r))

theorem mem_spans {D : List Direct} {C : List Close} {r : Sigmoid1.Span} (h : r ∈ spansOf D C) :
    (∃ d ∈ D, d.r = r) ∨ ∃ b ∈ C, b.span = r := by
  induction C with
  | nil => exact .inl (List.mem_map.mp h)
  | cons b C ih =>
    rcases mem_put h with h | h
    · exact .inr ⟨b, List.mem_cons_self, h.symm⟩
    · exact (ih h).imp_right fun ⟨c, m, e⟩ => ⟨c, List.mem_cons_of_mem _ m, e⟩

theorem direct_cover : coverOk (spansOf directs closes) false 0x3e800000 0x3f800000 = true := by decide +kernel

/-- The word next to the zero `1 - 1/e` of the function, in units of 2^-24. The result is positive from there on. -/
def zeroAt : Nat := 10605224

/-- The size of `-log(1-x)` at an entry from 1/4 on. -/
def sizeFor (x : W) : Nat := cond (Nat.ble 0x3ec974d0 x.toNat) 1 2

/-- The table: each entry is right. -/
theorem entries_ok : (hardWords.all fun x => Nat.blt 0 x.toNat && Nat.blt x.toNat 0x3f400000 &&
    cond (Nat.blt x.toNat 0x3e800000)
      (Nat.blt (2^31) (as_if_cloglogf_cr x).toNat && job.backIs (val x).toNat ((as_if_cloglogf_cr x).toNat % 2^31))
      (cond (Nat.ble (zeroAt - 2^23 + 0x3f000000) x.toNat) (Nat.blt (as_if_cloglogf_cr x).toNat (2^31)) (Nat.blt (2^31) (as_if_cloglogf_cr x).toNat) &&
        hardOk (sizeOne (Nat.ble (zeroAt - 2^23 + 0x3f000000) x.toNat) (cond (Nat.ble 0x3f000000 x.toNat) 2 1) (sizeFor x)) x
          ((as_if_cloglogf_cr x).toNat % 2^31))) = true := by
  decide +kernel

end AsIf.Cloglog
