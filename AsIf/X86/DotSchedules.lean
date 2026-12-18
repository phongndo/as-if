import AsIf.X86.DotCode

/-!
Check the constant register assignments of the loop and each shuffle
immediate of the reduction by definitional equality. The additions are
uninterpreted here. In particular a permutation that even swaps the
two operands of an addition would require a different proof.
-/

namespace AsIf.X86.Dot

private theorem sixteen (p : Nat → Prop)
    (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3)
    (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7)
    (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11)
    (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) :
    ∀ i, i < 16 → p i := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

def aReg : Nat → Reg
  | 0 => rdi
  | 1 => rcx
  | 2 => 8
  | _ => 9

def bReg (i : Nat) : Reg := if i = 0 then rsi else 10

theorem setup_zero (f : Arithmetic) (s : State) :
    ∀ i, i < 16 → (eval f s setup).z i = fun _ => 0 := by
  apply sixteen <;> rfl

private theorem even_lanes (f : Arithmetic) (s : State) :
    ∀ i, i < 16 → ∀ j, (eval f s (half 0 0)).z i j =
      if i < 8 then f.dp (s.z i j) (loaded s.toCore (aReg (i%4)) (64*(i/8)) j)
        (loaded s.toCore (bReg (i/4%2)) (64*(i/8)) j) else s.z i j := by
  apply sixteen <;> intro j <;> rfl

private theorem odd_lanes (f : Arithmetic) (s : State) :
    ∀ i, i < 16 → ∀ j, (eval f s (half 64 8)).z i j =
      if i < 8 then s.z i j else f.dp (s.z i j)
        (loaded s.toCore (aReg (i%4)) (64*(i/8)) j)
        (loaded s.toCore (bReg (i/4%2)) (64*(i/8)) j) := by
  apply sixteen <;> intro j <;> rfl

theorem body_lane (f : Arithmetic) (s : State) :
    ∀ i, i < 16 → ∀ j, (eval f s body).z i j =
      f.dp (s.z i j) (loaded s.toCore (aReg (i%4)) (64*(i/8)) j)
        (loaded s.toCore (bReg (i/4%2)) (64*(i/8)) j) := by
  intro i hi j
  let t := eval f s (half 0 0)
  have h : t.toCore = s.toCore := rfl
  change (eval f t (half 64 8)).z i j = _
  rw [odd_lanes f t i hi, h, show t.z i j = _ from even_lanes f s i hi j]
  split <;> rfl

set_option maxHeartbeats 2000000 in
theorem tree_lane (f : Arithmetic) (s : State) :
    ∀ i, i < 16 → (eval f s tree).z 0 i = reduce f.add (s.z i) := by
  apply sixteen <;> rfl

theorem merge_lane (f : Arithmetic) (s : State) {i : Nat} (hi : i < 8) :
    (eval f s merge).z 0 i = finish f (s.z 0 i) (s.z 0 (8+i)) := by
  let x := ofDouble (fun j => f.ext (s.z 0 j))
  let y := ofDouble (fun j => f.ext (first8 (fun k => s.z 0 (8+k)) j))
  let t := ofDouble (fun j => f.addD (toDouble x j) (toDouble (fun _ => 0) j))
  let u := ofDouble (fun j => f.addD (toDouble t j) (toDouble y j))
  change first8 (fun j => f.trunc (toDouble u j)) i = _
  have zero : toDouble (fun _ => 0) i = 0 := rfl
  simp only [u, t, x, y, double_lane, zero, first8, hi, ↓reduceIte, finish]

theorem reduce_congr (op : DWord → DWord → DWord) {x y : Vec}
    (eq : ∀ i, i < 16 → x i = y i) : reduce op x = reduce op y := by
  have halve {a b : Vec} {n : Nat} (h : ∀ i, i < 2*n → a i = b i) :
      ∀ i, i < n → halfSum op n a i = halfSum op n b i := by
    intro i hi
    rw [halfSum, halfSum, h i (by omega), h (i+n) (by omega)]
  exact halve (n := 1) (halve (halve (halve eq))) 0 (by decide)

theorem reduced (f : Arithmetic) (s : State) {i : Nat} (hi : i < 8) :
    (eval f s (tree ++ merge)).z 0 i =
      finish f (reduce f.add (s.z i)) (reduce f.add (s.z (8+i))) := by
  rw [eval_append, merge_lane _ _ hi, tree_lane _ _ i (by omega), tree_lane _ _ (8+i) (by omega)]

theorem row_congr (f : Arithmetic) {a b x y : Vec} {n : Nat}
    (left : ∀ j, j < 32*n → a j = x j) (right : ∀ j, j < 32*n → b j = y j) :
    row f a b n = row f x y n := by
  have chains (p : Nat) (hp : p < 2) (k : Nat) (hk : k ≤ n) (j : Nat) (hj : j < 16) :
      chain f a b p k j = chain f x y p k j := by
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [chain, ih (by omega), left (32*m+16*p+j) (by omega),
        right (32*m+16*p+j) (by omega)]
  rw [row, row, reduce_congr _ (chains 0 (by decide) n (Nat.le_refl _)),
    reduce_congr _ (chains 1 (by decide) n (Nat.le_refl _))]

end AsIf.X86.Dot
