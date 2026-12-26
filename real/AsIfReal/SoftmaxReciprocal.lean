import AsIfReal.Softmax
import AsIf.Optimizations.SoftmaxReciprocalCuts
import AsIf.Optimizations.SoftmaxReciprocalGuard
import AsIf.Optimizations.SoftmaxOnlineFold
import AsIf.Optimizations.SoftmaxReciprocalPrefix

/-!
First maximizing index for the generated correctly rounded exponential
and a separately rounded reciprocal. Every bound concerns the binary32
word operations. A target exponential or reduction needs its own bridge.
-/

namespace AsIfReal

open AsIf.EFT.Lane (F finite)
open AsIf.MathCore (W fdiv)
open AsIf.SoftmaxArgmax

variable {xs ws : List W} {p d r : W} {n k : ℕ}

theorem softmax_scaled (h : Peak xs p) (lo : F.n < r.toNat) (hi : r.toNat ≤ one.toNat) :
    AsIf.SoftmaxArgmax.first (Reciprocal.scaled xs p r) = search xs p 0 :=
  Reciprocal.index expf_antitone h lo hi

theorem softmax_reciprocal_serial (h : Peak xs p) :
    Reciprocal.serialWinner xs p = search xs p 0 :=
  Reciprocal.serial_index expf_antitone h

/-- Recompute the final weights at the running peak. Only the first
index is shared with the serial algorithm. No tile-count limit is needed. -/
theorem softmax_online (c : Online.Chunks) (cs : List Online.Chunks)
    (fin : ∀ x ∈ Online.row c cs, finite x) :
    let result := Online.fold AsIf.MathCore.as_if_expf_cr c cs
    Row.evaluate .reciprocal (Online.row c cs) = some (AsIf.SoftmaxArgmax.first
      (Reciprocal.scaled (Online.row c cs) result.1 (fdiv one result.2))) := by
  have run := Online.fold_run AsIf.MathCore.as_if_expf_cr c cs fin
  obtain ⟨_,peak,_,ok⟩ := softmax_row .reciprocal (List.ne_nil_of_mem run.peak.1) fin
  dsimp only
  rw [run.same_serial (Online.Law.cr expf_antitone) expf_antitone peak]
  exact ok

theorem softmax_reciprocal_tree (h : Peak xs p) (order : ws.Perm (xs.map (weight p)))
    (reduction : Tree ws d) (size : xs.length ≤ 2^64) :
    AsIf.SoftmaxArgmax.first (Reciprocal.scaled xs p (fdiv one d)) = search xs p 0 :=
  Reciprocal.tree_index expf_antitone h order reduction size

theorem softmax_reciprocal_external (h : Peak xs p) (hd : Denominator d) :
    AsIf.SoftmaxArgmax.first (Reciprocal.scaled xs p (fdiv one d)) =
      search xs p (Reciprocal.tier (fdiv one d)) :=
  Reciprocal.external_index expf_antitone h hd

theorem softmax_reciprocal_narrow (hd : Denominator d) :
    (∀ ys p, Peak ys p →
      AsIf.SoftmaxArgmax.first (Reciprocal.scaled ys p (fdiv one d)) = search ys p 0) ↔
      d.toNat < 0x7e800000 :=
  Reciprocal.narrow_iff expf_antitone hd

theorem softmax_reciprocal_messages :
    AsIf.Observation.Sufficient (fun q : Query => (q.z, q.peak)) Reciprocal.hit ∧
    AsIf.Observation.Sufficient (fun q : Query => (q.z, Reciprocal.encode q.d)) Reciprocal.hit ∧
    ∀ {j} (send : W → Fin j),
      AsIf.Observation.Sufficient (fun q : Query => (q.z, send q.d)) Reciprocal.hit → 5 ≤ j :=
  ⟨Reciprocal.peak_sufficient expf_antitone, Reciprocal.encode_enough expf_antitone,
    fun _ ok => Reciprocal.five_minimum ok⟩

theorem softmax_reciprocal_guard (actual : PeakTest.Rows n k p xs) :
    AsIf.Observation.Exact (PeakTest.Rows n k p) (fun ys => Reciprocal.serialWinner ys p)
      (Reciprocal.guard k p) :=
  Reciprocal.exact_guard expf_antitone actual

theorem softmax_reciprocal_decide (actual : PeakTest.Rows n k p xs) :
    Reciprocal.decideRow xs p k = Reciprocal.serialWinner xs p :=
  Reciprocal.decideRow_correct expf_antitone actual

theorem softmax_reciprocal_answers (hp : finite p) (valid : k < n)
    (reject : Reciprocal.guard k p = none) :
    0 < k ∧ ∀ i ≤ k, ∃ ys, PeakTest.Rows n k p ys ∧ serial ys p = 0x40000000 ∧
      Reciprocal.serialWinner ys p = i :=
  Reciprocal.all_answers expf_antitone hp valid reject

theorem softmax_reciprocal_prefix (m : ℕ) :
    Reciprocal.Streaming.Enough (Reciprocal.Streaming.encode m) m ∧
    ∀ {j} (send : Prefix.Side → Fin j),
      Reciprocal.Streaming.Enough send m → Reciprocal.Streaming.cost m ≤ j :=
  Reciprocal.Streaming.optimal expf_antitone m

theorem softmax_reciprocal_no_subtotal (m : ℕ) :
    Reciprocal.Streaming.EnoughBare (Reciprocal.Streaming.position m) m ∧
    ∀ {j} (send : Prefix.Side → Fin j), Reciprocal.Streaming.EnoughBare send m → m+1 ≤ j :=
  Reciprocal.Streaming.position_optimal expf_antitone m

theorem softmax_reciprocal_decode {m : ℕ} (s : Prefix.Stream m) :
    Reciprocal.Streaming.decode m (Prefix.main s)
      (Reciprocal.Streaming.encode m (Prefix.side s)) = Reciprocal.Streaming.answer s ∧
    Reciprocal.Streaming.decodePosition m (Reciprocal.Streaming.bare s)
      (Reciprocal.Streaming.position m (Prefix.side s)) = Reciprocal.Streaming.answer s :=
  ⟨Reciprocal.Streaming.decode_correct expf_antitone s,
    Reciprocal.Streaming.position_correct expf_antitone s⟩

end AsIfReal
