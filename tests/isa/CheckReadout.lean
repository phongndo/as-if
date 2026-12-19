import CheckFixed
import CheckLibrary
import AsIf.X86.ReadoutLayout

/- Specialize the four projections to the extracted ggml symbol and the
   six fixed-pitch images used on SmolLM2. All weight and activation
   words remain variables. -/

open AsIf.X86 AsIf.X86.Dot AsIf.X86.Dot.Readout CheckFixed

namespace CheckReadout

def direct : Methods := ⟨.rows ggml, .rows ggml, .rows ggml, .rows ggml⟩

def tiles (n w : Nat) : Methods :=
  let narrow := if n = 1 then Method.tiles b8x1_576 d8x1_576 4 w
    else if n = 2 then Method.tiles b4x2_576 d4x2_576 4 w
    else Method.tiles b4x3_576 d4x3_576 4 w
  let wide := if n = 1 then Method.tiles b8x1_1536 d8x1_1536 2 w
    else if n = 2 then Method.tiles b4x2_1536 d4x2_1536 2 w
    else Method.tiles b4x3_1536 d4x3_1536 2 w
  ⟨narrow, narrow, wide, narrow⟩

variable {X : Type} {a : Head X 1536 576 49152} {n k w : Nat}

structure Pitch (a : Head X 1536 576 49152) : Prop where
  u : a.up.steps = 9
  g : a.branch.steps = 9
  d : a.down.steps = 24
  o : a.output.steps = 9

theorem rows (h : Pitch a) (lo : 1 ≤ n) (hi : n ≤ 128) : a.Ready n direct := by
  obtain ⟨_, _, _, _⟩ := h
  constructor <;> refine ⟨?_, image⟩ <;> constructor <;> omega

theorem fixed (h : Pitch a) (lo : 1 ≤ n) (hi : n ≤ 128) (hw : 0 < w) :
    a.Ready n (tiles n w) := by
  have f := rows h lo hi
  refine ⟨⟨f.up.1, ?_⟩, ⟨f.branch.1, ?_⟩, ⟨f.down.1, ?_⟩, ⟨f.output.1, ?_⟩⟩
  all_goals
    simp only [tiles]
    split
    · first
      | refine ⟨⟨_, image8x1_576⟩, by decide, ?_, ?_, by decide, hw⟩
      | refine ⟨⟨_, image8x1_1536⟩, by decide, ?_, ?_, by decide, hw⟩
      all_goals simp [h.u, h.g, h.d, h.o, d8x1_576, d8x1_1536] <;> omega
    · split
      · first
        | refine ⟨⟨_, image4x2_576⟩, by decide, ?_, ?_, by decide, hw⟩
        | refine ⟨⟨_, image4x2_1536⟩, by decide, ?_, ?_, by decide, hw⟩
        all_goals simp [h.u, h.g, h.d, h.o, d4x2_576, d4x2_1536] <;> omega
      · first
        | refine ⟨⟨_, image4x3_576⟩, by decide, ?_, ?_, by decide, hw⟩
        | refine ⟨⟨_, image4x3_1536⟩, by decide, ?_, ?_, by decide, hw⟩
        all_goals simp [h.u, h.g, h.d, h.o, d4x3_576, d4x3_1536] <;> omega

theorem choose (h : Pitch a) (lo : 1 ≤ n) (hi : n ≤ 128) (w : Nat) :
    a.Ready n (if w = 0 then direct else tiles n w) := by
  split
  · exact rows h lo hi
  · exact fixed h lo hi (by omega)

/-- Use worker count zero to select the ggml reference, independently
for each method. The smaller request can select any positions. -/
theorem selected (h : Pitch a) (hn : 1 ≤ n) (hn' : n ≤ 128) (hk : 1 ≤ k) (hk' : k ≤ 128)
    (r : Fin n → X) (ix : Fin k → Fin n) (w w' : Nat) :
    let allRows := if w = 0 then direct else tiles n w
    let selectedRows := if w' = 0 then direct else tiles k w'
    (∃ out part, a.Run r allRows out ∧ a.Run (r ∘ ix) selectedRows part) ∧
    ∀ out part, a.Run r allRows out → a.Run (r ∘ ix) selectedRows part → part = out ∘ ix :=
  Head.equivalent (choose h hn hn' w) (choose h hk hk' w') r ix

#print axioms selected
run_cmd do
  for ax in ← Lean.collectAxioms `CheckReadout.selected do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom: {ax}"

end CheckReadout
