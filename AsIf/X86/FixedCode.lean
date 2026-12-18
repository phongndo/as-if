import AsIf.X86.FixedSchedule

/-!
The fixed-pitch loop can return eight or twelve answers. In the latter
case the final eight trees are packed into two more 128-bit blocks.
The upper four output lanes duplicate the third block; none are padding
read from input memory.
-/

namespace AsIf.X86.Dot.Fixed

def init (cells : Nat) : List Op :=
  .clear :: ((List.range 16 ++ if cells = 8 then [] else (List.range 8).map (18+·)).map Op.zero)

def update : List Op := [.advance 128, .sub 64]

def extra : List Op :=
  let a := stage .shuf4 0x44 0xee
  let b := stage .shuf4 0x88 0xdd
  let c := stage .shuf 0x44 0xee
  let d := stage .shuf 0x88 0xdd
  a 18 22 ++ a 19 23 ++ a 20 24 ++ a 21 25 ++
  b 18 20 ++ b 19 21 ++ c 18 19 ++ [.shuf4 19 18 18 0xee] ++ d 18 19

def gather : List Op :=
  [.shuf4 16 0 18 0x04, .shuf4 17 0 18 0x5e, .zero 2, .plus 0 16 2, .plus 0 0 17]

def finishOps (cells : Nat) : List Op :=
  tree ++ if cells = 8 then Narrow.suffix else extra ++ gather

-- Infer the schedule and branch destinations from the actual instruction
-- stream. Image rechecks both destinations and the entire entry path.
structure Program where
  head : Nat
  done : Nat
  ops : List Op

def inferProgram (code : Code) : Program :=
  match decodeAt code 0 with
  | some (_, .jnz head done) =>
    match decodeAt code head with
    | some (body, _) => ⟨head, done, body.dropLast.dropLast⟩
    | _ => ⟨0, 0, []⟩
  | _ => ⟨0, 0, []⟩

structure Image (d : Layout) (code : Code) (g : Program) : Prop where
  shape : d.Valid
  entry : decodeAt code 0 = some (init d.size ++ (g.ops ++ update), .jnz g.head g.done)
  again : decodeAt code g.head = some (g.ops ++ update, .jnz g.head g.done)
  last : decodeAt code g.done = some (finishOps d.size, .ret)
  schedule : check d g.ops = true

theorem initialized (cells : Nat) (hc : cells = 8 ∨ cells = 12) (f : Arithmetic)
    (s : State) (i p : Nat) (hi : i < cells) (hp : p < 2) :
    (eval f s (init cells)).z (acc i p) = fun _ => 0 := by
  have first : i < 8 ∨ cells = 12 ∧ 8 ≤ i := by omega
  have par : p = 0 ∨ p = 1 := by omega
  rcases first with h | ⟨rfl, h⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases par with rfl|rfl <;> rcases hc with rfl|rfl <;> rfl
  · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rcases par with rfl|rfl <;> rfl

private def pureVector : Op → Bool
  | .zero .. | .shuf4 .. | .shuf .. | .plus .. | .extract .. => true
  | _ => false

private theorem regOnly (ops : List Op) (h : ops.all pureVector = true)
    (s : State) (p : Permissions) (f : Arithmetic) :
    (eval f s ops).toCore = s.toCore ∧ Safe f p s ops := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, trivial⟩
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨e, ok⟩ := ih h.2 (step f s op)
    refine ⟨e.trans ?_, ?_, ok⟩
    · cases op <;> first | rfl | simp [pureVector] at h
    · cases op <;> first | trivial | simp [pureVector] at h

theorem init_effect (cells : Nat) (s : State) (p : Permissions) (f : Arithmetic) :
    (eval f s (init cells)).toCore = (step f s .clear).toCore ∧
    Safe f p s (init cells) := by
  unfold init
  split <;> exact ⟨(regOnly _ (by decide) (step f s .clear) p f).1, trivial,
    (regOnly _ (by decide) (step f s .clear) p f).2⟩

theorem finish_effect (cells : Nat) (s : State) (p : Permissions) (f : Arithmetic) :
    (eval f s (finishOps cells)).toCore = s.toCore ∧ Safe f p s (finishOps cells) := by
  unfold finishOps
  split <;> exact regOnly _ (by decide) s p f

-- The final two additions are in binary32. Prove all 16 lanes without
-- reducing the arithmetic, then apply the x86-specific rounding lemma.
def index (i : Nat) := if i < 12 then i else i-4

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem twelve (f : Arithmetic) (s : State) (i : Nat) (hi : i < 16) :
    (eval f s (finishOps 12)).z 0 i =
      f.add (f.add (reduce f.add (s.z (acc (index i) 0))) 0)
        (reduce f.add (s.z (acc (index i) 1))) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem lane (s : State) {cells i : Nat} (hc : cells = 8 ∨ cells = 12) (hi : i < cells) :
    (eval x86 s (finishOps cells)).z 0 i =
      finish x86 (reduce x86.add (s.z (acc i 0))) (reduce x86.add (s.z (acc i 1))) := by
  rcases hc with rfl|rfl
  · change (eval x86 s (tree ++ Narrow.suffix)).z 0 i = _
    rw [eval_append, Narrow.lane _ i hi, tree_lane _ _ i (by omega),
      tree_lane _ _ (8+i) (by omega)]
    simp only [acc, hi, ↓reduceIte, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.add_comm 8 i]
  · rw [twelve _ _ _ (by omega), Merge.correct, index, ite_eq_left hi]

theorem upper (s : State) {cells i : Nat} (hc : cells = 8 ∨ cells = 12)
    (lo : cells ≤ i) (hi : i < 16) :
    (eval x86 s (finishOps cells)).z 0 i =
      if cells = 8 then 0 else (eval x86 s (finishOps cells)).z 0 (i-4) := by
  rcases hc with rfl|rfl
  · let u := eval x86 (eval x86 s tree) (Narrow.suffix.take 4)
    change first8 (fun j => u.z 0 (0+j)) i = 0
    exact ite_eq_right (Nat.not_lt.mpr lo)
  · rw [ite_eq_right (by decide : ¬12 = 8), twelve _ _ _ hi, twelve _ _ _ (by omega)]
    rw [show index i = index (i-4) by unfold index; split <;> split <;> omega]

end AsIf.X86.Dot.Fixed
