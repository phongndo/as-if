import AsIf.Optimizations.SoftmaxReciprocal
import AsIf.Optimizations.SoftmaxWitness

/-!
Use the same communication problem as for direct division. The sender
knows the prefix, the peak word and its first position. The receiver has
the two peak fields, the serial prefix subtotal and the entire suffix.
Reciprocal multiplication reduces the message to one position. For a
singleton prefix the subtotal already identifies that position.
-/

namespace AsIf.SoftmaxArgmax.Reciprocal.Streaming

open MathCore EFT.Lane Observation Prefix

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

variable {m k : Nat} {p x : W}

def answer (s : Stream m) := serialWinner (s.left ++ s.right) s.pivot

def Enough {k : Nat} (send : Side → Fin k) (m : Nat) :=
  Sufficient (fun s : Stream m => (main s, send (side s))) answer

def cost (m : Nat) := if m ≤ 1 then 1 else m+1

/-- A miss is position m. Clamp only to make the sender total on
inputs whose prefix length differs from the advertised length. -/
def encode (m : Nat) (v : Side) : Fin (cost m) :=
  if h : m ≤ 1 then ⟨0, by simp [cost, h]⟩
  else ⟨min m (search v.1 v.2.1 0), by
    rw [cost, ite_eq_right h]
    exact Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

def recover (m : Nat) (subtotal : W) (code : Fin (cost m)) :=
  if m = 1 then if subtotal = one then 0 else 1 else code.val

def decode (m : Nat) (view : W × Nat × W × List W) (code : Fin (cost m)) :=
  let (p, _, subtotal, suffix) := view
  continueAt m (recover m subtotal code) (search suffix p 0)

private theorem singleton (law : AntitoneExp) (hx : finite x) (hp : finite p)
    (le : val x ≤ val p) :
    (if serial [x] p = one then 0 else 1) = search [x] p 0 := by
  have ha : (weight p x).toNat ≤ one.toNat := (exp_cuts law (nonpositive_sub hx hp le)).1
  simp only [single ha, peaks_tie law hx hp le, search, List.findIdx_singleton, cutoff,
    decide_eq_true_eq]

theorem recover_correct (law : AntitoneExp) (s : Stream m) :
    recover m (serial s.left s.pivot) (encode m (side s)) = search s.left s.pivot 0 := by
  unfold recover
  split
  · rename_i size
    obtain ⟨a, row⟩ := List.length_eq_one_iff.mp (s.size.trans size)
    have ha := s.valid.2 a (List.mem_append_left _ (by simp [row]))
    rw [row]
    exact singleton law ha.1 s.valid.finite_peak ha.2
  · rename_i many
    have le : search s.left s.pivot 0 ≤ m :=
      Nat.le_trans (candidates_bound _ _).2 (Nat.le_of_eq s.size)
    by_cases short : m ≤ 1
    · simp [encode, short, show search s.left s.pivot 0 = 0 by omega]
    · simp [encode, short, side, Nat.min_eq_right le]

private theorem join (law : AntitoneExp) (s : Stream m) :
    continueAt m (search s.left s.pivot 0) (search s.right s.pivot 0) = answer s := by
  rw [answer, serial_index law s.valid]
  simp only [search, List.findIdx_append, s.size, continueAt]
  rfl

theorem decode_correct (law : AntitoneExp) (s : Stream m) :
    decode m (main s) (encode m (side s)) = answer s := by
  simp only [decode, main, recover_correct law, join law]

theorem encode_enough (law : AntitoneExp) (m : Nat) : Enough (encode m) m :=
  sufficient_of_decoder (fun v => decode m v.1 v.2) (decode_correct law)

def exampleSubtotal (m : Nat) : W := if m = 2 then 0x3fc00000 else 0x40000000

/-- At length two, examples 0, 2 and 1 hit at positions 0, 1 and 2.
At greater lengths use the diagonal of the direct-division family. -/
private theorem witness (law : AntitoneExp) (two : 2 ≤ m) (i : Fin (m+1)) :
    ∃ xs, Witness m (exampleSubtotal m) xs ∧ search xs 0 0 = i.val := by
  by_cases equal : m = 2
  · subst m
    let pick (j : Fin 3) : Fin 5 := match j.val with
      | 0 => 0
      | 1 => 2
      | _ => 1
    have hits : ∀ j : Fin 3, search (pairExample (pick j).val) 0 0 = j.val := by
      decide +kernel
    exact ⟨_, (pair_examples (pick i)).1, hits i⟩
  · obtain ⟨xs, h, eq⟩ := realize law (by omega : 3 ≤ m) (Nat.le_refl i.val)
      (Nat.le_of_lt_succ i.isLt)
    rw [exampleSubtotal, ite_eq_right equal]
    exact ⟨xs, h, congrArg Prod.snd eq⟩

/-- A single suffix separates all m+1 possible positions. The free
peak, peak index and subtotal agree for the entire family. -/
theorem common_suffix (law : AntitoneExp) (two : 2 ≤ m) (i : Fin (m+1)) :
    ∃ s : Stream m, main s = (0, m, exampleSubtotal m, [0]) ∧ answer s = i.val := by
  obtain ⟨xs, ⟨len, lower, sum⟩, hit⟩ := witness law two i
  have peak : Peak (xs ++ [0]) 0 := by
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases List.mem_append.mp hx with mem | mem
    · exact ⟨(lower x mem).1, Int.le_of_lt (lower x mem).2⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact ⟨by unfold finite; decide, Int.le_refl _⟩
  let s : Stream m := ⟨xs, [0], 0, len, peak⟩
  refine ⟨s, ?_, ?_⟩
  · have left : xs.findIdx (fun x => decide (val x = val (0 : W))) = xs.length := by
      apply List.findIdx_eq_length_of_false
      intro x mem
      exact decide_eq_false (Int.ne_of_lt (lower x mem).2)
    simp only [main, s, peakIndex, List.findIdx_append, left, len, sum]
    simp
  · change serialWinner (xs ++ [0]) 0 = i.val
    rw [serial_index law peak, search, List.findIdx_append]
    unfold search at hit
    have head : gap 0 0 = 0 := by decide +kernel
    rw [hit, len, List.findIdx_singleton, head]
    simp
    omega

theorem minimum (law : AntitoneExp) {send : Side → Fin k} (ok : Enough send m) :
    cost m ≤ k := by
  by_cases short : m ≤ 1
  · rw [cost, ite_eq_left short]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (send ([], 0, 0)).isLt
  rw [cost, ite_eq_right short]
  have family := common_suffix law (by omega : 2 ≤ m)
  let row i := Classical.choose (family i)
  have spec (i) : main (row i) = (0, m, exampleSubtotal m, [0]) ∧ answer (row i) = i.val :=
    Classical.choose_spec (family i)
  let keys := (List.finRange (m+1)).map fun i => side (row i)
  have pairs : keys.Pairwise (Confusable (main (m := m)) side answer) := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    let u := (List.finRange (m+1))[i]
    let v := (List.finRange (m+1))[j]
    refine ⟨row u, row v, rfl, rfl, (spec u).1.trans (spec v).1.symm, ?_⟩
    rw [(spec u).2, (spec v).2]
    exact Nat.ne_of_lt (by simpa [u, v] using lt)
  simpa [keys] using alphabet ok pairs

theorem optimal (law : AntitoneExp) (m : Nat) :
    Enough (encode m) m ∧ ∀ {k} (send : Side → Fin k), Enough send m → cost m ≤ k :=
  ⟨encode_enough law m, fun _ ok => minimum law ok⟩

/-! A receiver skipping summation entirely does not have the subtotal.
The exact extra cost is one additional symbol at length one. -/

def bare (s : Stream m) := (s.pivot, peakIndex s, s.right)

def EnoughBare {k : Nat} (send : Side → Fin k) (m : Nat) :=
  Sufficient (fun s : Stream m => (bare s, send (side s))) answer

def position (m : Nat) (v : Side) : Fin (m+1) :=
  ⟨min m (search v.1 v.2.1 0), Nat.lt_succ_of_le (Nat.min_le_left ..)⟩

def decodePosition (m : Nat) (view : W × Nat × List W) (code : Fin (m+1)) :=
  continueAt m code.val (search view.2.2 view.1 0)

theorem position_correct (law : AntitoneExp) (s : Stream m) :
    decodePosition m (bare s) (position m (side s)) = answer s := by
  have le : search s.left s.pivot 0 ≤ m :=
    Nat.le_trans (candidates_bound _ _).2 (Nat.le_of_eq s.size)
  simp only [decodePosition, position, bare, side, Nat.min_eq_right le, join law]

private theorem singleton_minimum (law : AntitoneExp) {send : Side → Fin k}
    (ok : EnoughBare send 1) : 2 ≤ k := by
  let pair (x : W) (valid : finite x ∧ val x ≤ val (0 : W)) : Stream 1 :=
    ⟨[x], [0], 0, rfl, by
      refine ⟨by simp, ?_⟩
      intro y hy
      simp at hy
      rcases hy with rfl | rfl
      · exact valid
      · exact ⟨by unfold finite; decide, Int.le_refl _⟩⟩
  let early := pair 0xb3000000 (by unfold finite; decide +kernel)
  let late := pair 0xb3800000 (by unfold finite; decide +kernel)
  have same : bare early = bare late := by decide +kernel
  have different : answer early ≠ answer late := by
    rw [answer, answer, serial_index law early.valid, serial_index law late.valid]
    decide +kernel
  have ne : (send (side early)).val ≠ (send (side late)).val :=
    fun eq => different (ok late early (Prod.ext same (Fin.ext eq)))
  omega

theorem position_optimal (law : AntitoneExp) (m : Nat) :
    EnoughBare (position m) m ∧ ∀ {k} (send : Side → Fin k), EnoughBare send m → m+1 ≤ k := by
  refine ⟨sufficient_of_decoder (fun v => decodePosition m v.1 v.2) (position_correct law), ?_⟩
  intro k send ok
  by_cases single : m = 1
  · subst m
    exact singleton_minimum law ok
  have withSum : Enough send m := by
    intro x y same
    obtain ⟨⟨peak, pos, _, tail⟩, code⟩ := by
      simpa only [main, Prod.mk.injEq] using same
    exact ok x y (Prod.ext (Prod.ext peak (Prod.ext pos tail)) code)
  have lower := minimum law withSum
  unfold cost at lower
  split at lower <;> omega

end AsIf.SoftmaxArgmax.Reciprocal.Streaming
