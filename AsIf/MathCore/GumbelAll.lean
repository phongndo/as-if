import AsIf.MathCore.GumbelSweep1
import AsIf.MathCore.GumbelSweep2
import AsIf.MathCore.GumbelSweep3
import AsIf.MathCore.GumbelSweep4
import AsIf.MathCore.GumbelSweep5
import AsIf.MathCore.GumbelSweep6
import AsIf.MathCore.GumbelSweep7
import AsIf.MathCore.GumbelPoints1
import AsIf.MathCore.GumbelPoints2
import AsIf.MathCore.GumbelPoints3
import AsIf.MathCore.GumbelPoints4

/-! What the sweeps and the listed inputs of `gumbel_cdff` prove together. -/

namespace AsIf.Gumbel
open MathCore EFT EFT.Lane Alg Packed Sweep

variable {b m : Nat}

theorem runs_ok : (runs.all fun u => u.ok) = true := by decide +kernel

/-- What the sweeps and the kernel runs say about the parts of the list. -/
theorem parts_clear : ∀ i ∈ List.range' 0 192, (LogTools.part runs 1 i).all clearOk = true := by
  have c {i : Nat} {l : List Nat} (h : (LogTools.part runs 1 i).all clearOk = true)
      (t : ∀ a ∈ l, (LogTools.part runs 1 a).all clearOk = true) :
      ∀ a ∈ i::l, (LogTools.part runs 1 a).all clearOk = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c clear0 <|
    c clear1 <|
    c clear2 <|
    c clear3 <|
    c clear4 <|
    c clear5 <|
    c clear6 <|
    c clear7 <|
    c clear8 <|
    c clear9 <|
    c clear10 <|
    c clear11 <|
    c clear12 <|
    c clear13 <|
    c clear14 <|
    c clear15 <|
    c clear16 <|
    c clear17 <|
    c clear18 <|
    c clear19 <|
    c clear20 <|
    c clear21 <|
    c clear22 <|
    c clear23 <|
    c clear24 <|
    c clear25 <|
    c clear26 <|
    c clear27 <|
    c clear28 <|
    c clear29 <|
    c clear30 <|
    c clear31 <|
    c clear32 <|
    c clear33 <|
    c clear34 <|
    c clear35 <|
    c clear36 <|
    c clear37 <|
    c clear38 <|
    c clear39 <|
    c clear40 <|
    c clear41 <|
    c clear42 <|
    c clear43 <|
    c clear44 <|
    c clear45 <|
    c clear46 <|
    c clear47 <|
    c clear48 <|
    c clear49 <|
    c clear50 <|
    c clear51 <|
    c clear52 <|
    c clear53 <|
    c clear54 <|
    c clear55 <|
    c clear56 <|
    c clear57 <|
    c clear58 <|
    c clear59 <|
    c clear60 <|
    c clear61 <|
    c clear62 <|
    c clear63 <|
    c clear64 <|
    c clear65 <|
    c clear66 <|
    c clear67 <|
    c clear68 <|
    c clear69 <|
    c clear70 <|
    c clear71 <|
    c clear72 <|
    c clear73 <|
    c clear74 <|
    c clear75 <|
    c clear76 <|
    c clear77 <|
    c clear78 <|
    c clear79 <|
    c clear80 <|
    c clear81 <|
    c clear82 <|
    c clear83 <|
    c clear84 <|
    c clear85 <|
    c clear86 <|
    c clear87 <|
    c clear88 <|
    c clear89 <|
    c clear90 <|
    c clear91 <|
    c clear92 <|
    c clear93 <|
    c clear94 <|
    c clear95 <|
    c clear96 <|
    c clear97 <|
    c clear98 <|
    c clear99 <|
    c clear100 <|
    c clear101 <|
    c clear102 <|
    c clear103 <|
    c clear104 <|
    c clear105 <|
    c clear106 <|
    c clear107 <|
    c clear108 <|
    c clear109 <|
    c clear110 <|
    c clear111 <|
    c clear112 <|
    c clear113 <|
    c clear114 <|
    c clear115 <|
    c clear116 <|
    c clear117 <|
    c clear118 <|
    c clear119 <|
    c clear120 <|
    c clear121 <|
    c clear122 <|
    c clear123 <|
    c clear124 <|
    c clear125 <|
    c clear126 <|
    c clear127 <|
    c clear128 <|
    c clear129 <|
    c clear130 <|
    c clear131 <|
    c clear132 <|
    c clear133 <|
    c clear134 <|
    c clear135 <|
    c clear136 <|
    c clear137 <|
    c clear138 <|
    c clear139 <|
    c clear140 <|
    c clear141 <|
    c clear142 <|
    c clear143 <|
    c clear144 <|
    c clear145 <|
    c clear146 <|
    c clear147 <|
    c clear148 <|
    c clear149 <|
    c clear150 <|
    c clear151 <|
    c clear152 <|
    c clear153 <|
    c clear154 <|
    c clear155 <|
    c clear156 <|
    c clear157 <|
    c clear158 <|
    c clear159 <|
    c clear160 <|
    c clear161 <|
    c clear162 <|
    c clear163 <|
    c clear164 <|
    c clear165 <|
    c clear166 <|
    c clear167 <|
    c clear168 <|
    c clear169 <|
    c clear170 <|
    c clear171 <|
    c clear172 <|
    c clear173 <|
    c clear174 <|
    c clear175 <|
    c clear176 <|
    c clear177 <|
    c clear178 <|
    c clear179 <|
    c clear180 <|
    c clear181 <|
    c clear182 <|
    c clear183 <|
    c clear184 <|
    c clear185 <|
    c clear186 <|
    c clear187 <|
    c clear188 <|
    c clear189 <|
    c clear190 <|
    c clear191 <|
    fun _ h => absurd h List.not_mem_nil
theorem parts_skips : ∀ i ∈ List.range' 0 192, (LogTools.part runs 1 i).all skipsOk = true := by
  have c {i : Nat} {l : List Nat} (h : (LogTools.part runs 1 i).all skipsOk = true)
      (t : ∀ a ∈ l, (LogTools.part runs 1 a).all skipsOk = true) :
      ∀ a ∈ i::l, (LogTools.part runs 1 a).all skipsOk = true := List.forall_mem_cons.mpr ⟨h, t⟩
  exact c skips0 <|
    c skips1 <|
    c skips2 <|
    c skips3 <|
    c skips4 <|
    c skips5 <|
    c skips6 <|
    c skips7 <|
    c skips8 <|
    c skips9 <|
    c skips10 <|
    c skips11 <|
    c skips12 <|
    c skips13 <|
    c skips14 <|
    c skips15 <|
    c skips16 <|
    c skips17 <|
    c skips18 <|
    c skips19 <|
    c skips20 <|
    c skips21 <|
    c skips22 <|
    c skips23 <|
    c skips24 <|
    c skips25 <|
    c skips26 <|
    c skips27 <|
    c skips28 <|
    c skips29 <|
    c skips30 <|
    c skips31 <|
    c skips32 <|
    c skips33 <|
    c skips34 <|
    c skips35 <|
    c skips36 <|
    c skips37 <|
    c skips38 <|
    c skips39 <|
    c skips40 <|
    c skips41 <|
    c skips42 <|
    c skips43 <|
    c skips44 <|
    c skips45 <|
    c skips46 <|
    c skips47 <|
    c skips48 <|
    c skips49 <|
    c skips50 <|
    c skips51 <|
    c skips52 <|
    c skips53 <|
    c skips54 <|
    c skips55 <|
    c skips56 <|
    c skips57 <|
    c skips58 <|
    c skips59 <|
    c skips60 <|
    c skips61 <|
    c skips62 <|
    c skips63 <|
    c skips64 <|
    c skips65 <|
    c skips66 <|
    c skips67 <|
    c skips68 <|
    c skips69 <|
    c skips70 <|
    c skips71 <|
    c skips72 <|
    c skips73 <|
    c skips74 <|
    c skips75 <|
    c skips76 <|
    c skips77 <|
    c skips78 <|
    c skips79 <|
    c skips80 <|
    c skips81 <|
    c skips82 <|
    c skips83 <|
    c skips84 <|
    c skips85 <|
    c skips86 <|
    c skips87 <|
    c skips88 <|
    c skips89 <|
    c skips90 <|
    c skips91 <|
    c skips92 <|
    c skips93 <|
    c skips94 <|
    c skips95 <|
    c skips96 <|
    c skips97 <|
    c skips98 <|
    c skips99 <|
    c skips100 <|
    c skips101 <|
    c skips102 <|
    c skips103 <|
    c skips104 <|
    c skips105 <|
    c skips106 <|
    c skips107 <|
    c skips108 <|
    c skips109 <|
    c skips110 <|
    c skips111 <|
    c skips112 <|
    c skips113 <|
    c skips114 <|
    c skips115 <|
    c skips116 <|
    c skips117 <|
    c skips118 <|
    c skips119 <|
    c skips120 <|
    c skips121 <|
    c skips122 <|
    c skips123 <|
    c skips124 <|
    c skips125 <|
    c skips126 <|
    c skips127 <|
    c skips128 <|
    c skips129 <|
    c skips130 <|
    c skips131 <|
    c skips132 <|
    c skips133 <|
    c skips134 <|
    c skips135 <|
    c skips136 <|
    c skips137 <|
    c skips138 <|
    c skips139 <|
    c skips140 <|
    c skips141 <|
    c skips142 <|
    c skips143 <|
    c skips144 <|
    c skips145 <|
    c skips146 <|
    c skips147 <|
    c skips148 <|
    c skips149 <|
    c skips150 <|
    c skips151 <|
    c skips152 <|
    c skips153 <|
    c skips154 <|
    c skips155 <|
    c skips156 <|
    c skips157 <|
    c skips158 <|
    c skips159 <|
    c skips160 <|
    c skips161 <|
    c skips162 <|
    c skips163 <|
    c skips164 <|
    c skips165 <|
    c skips166 <|
    c skips167 <|
    c skips168 <|
    c skips169 <|
    c skips170 <|
    c skips171 <|
    c skips172 <|
    c skips173 <|
    c skips174 <|
    c skips175 <|
    c skips176 <|
    c skips177 <|
    c skips178 <|
    c skips179 <|
    c skips180 <|
    c skips181 <|
    c skips182 <|
    c skips183 <|
    c skips184 <|
    c skips185 <|
    c skips186 <|
    c skips187 <|
    c skips188 <|
    c skips189 <|
    c skips190 <|
    c skips191 <|
    fun _ h => absurd h List.not_mem_nil

theorem runs_clear : runs.all clearOk = true := LogTools.of_parts 1 192 (by decide +kernel) fun i h =>
  parts_clear i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)
theorem runs_skips : runs.all skipsOk = true := LogTools.of_parts 1 192 (by decide +kernel) fun i h =>
  parts_skips i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)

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

/-- The end of the significands in a binade: the results are 0 from `edge` on, and the inputs are below 20. -/
def last (neg : Bool) (b : Nat) : Nat :=
  cond neg (cond (Nat.beq b 129) edge (2^24)) (cond (Nat.beq b 131) 0xa00000 (2^24))

theorem runs_cover : ([true, false].all fun s => (List.range' 99 (cond s 31 33)).all fun b =>
    chain (last s b) (runs.filter fun u => (u.neg == s) && Nat.beq u.b b) (2^23)) = true := by decide +kernel

/-- **Every input** is in a run, and if the run lists it, then the kernel has checked it. -/
theorem run_of {s : Bool} (hb : 99 ≤ b) (hb' : b < 99 + cond s 31 33) (lo : 2^23 ≤ m) (hi : m < last s b) :
    ∃ u ∈ runs, u.neg = s ∧ u.b = b ∧ u.lo ≤ m ∧ m < u.hi ∧ u.ok = true ∧
      u.clear (moments (28+6*u.k) u.k) = true ∧ (m ∉ u.skip ∨ pointOk (codeOf s b m) = true) := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp runs_cover s (by cases s <;> decide)) b
    (List.mem_range'_1.mpr ⟨hb, hb'⟩)
  obtain ⟨u, mem, l1, l2⟩ := chain_spec c lo hi
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  rw [Bool.and_eq_true, beq_iff_eq, Nat.beq_eq] at e
  have cl := List.all_eq_true.mp runs_clear u mem
  unfold clearOk at cl
  rw [forceMoments_eq] at cl
  refine ⟨u, mem, e.1, e.2, l1, l2, List.all_eq_true.mp runs_ok u mem, cl, ?_⟩
  by_cases k : m ∈ u.skip
  · right
    have := List.all_eq_true.mp (List.all_eq_true.mp runs_skips u mem) m k
    rwa [Nat.ble_eq.mpr l1, Nat.blt_eq.mpr l2, Bool.and_self, Bool.not_true, Bool.false_or, e.1, e.2] at this
  · exact .inl k

end AsIf.Gumbel
