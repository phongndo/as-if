import AsIf.Semantics.RowTradeoff

/-!
At seven rows a single bit can change which ternary question to ask.
A bit arriving after that question cannot finish identification. The
early code is a small witness: every possible cut mask has one of two
images assigned to it, with no duplicate observation in either class.
-/

namespace AsIf.Observation.Carry.Advice

private def bits (p : Schedule) (i : Fin 6) : Fin 2 :=
  if p (i.val+1) then 0 else 1

def mask (p : Schedule) : Fin 64 := ⟨pack (bits p),pack_bound _⟩

def schedule (x : Fin 64) : Schedule
  | 0 => true
  | i+1 => if h : i < 6 then unpack (by decide : 0 < 2) 6 x.val ⟨i,h⟩ == 0 else true

private theorem canonical (p : Schedule) :
    profile 7 (schedule (mask p)) = profile 7 p := by
  apply profile_iff.mpr
  intro i lt
  have h : i < 6 := by omega
  simp only [schedule,mask,dite_eq_left h,unpack_pack,bits]
  cases p (i+1) <;> decide

/-- Bit j is set for the masks assigned to the second image.
The low bit of a mask records a cut after row zero. -/
def choice (x : Fin 64) : Bool :=
  Nat.testBit 0xc808b0c087c0b0c0 x.val

/-- The two images are 0120120 and 0121212. -/
def paint (second : Bool) (i : Nat) : Fin 3 :=
  if second then
    if i = 0 then 0 else if i%2 = 1 then 1 else 2
  else ⟨i%3, Nat.mod_lt _ (by decide)⟩

def view (p : Schedule) :=
  let second := choice (mask p)
  (second, image 7 copy (paint second) p)

private def tag (x : Fin 64) :=
  (choice x, pack (image 7 copy (paint (choice x)) (schedule x)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checked : ((List.finRange 64).map tag).Nodup := by
  decide +kernel

private theorem separate {x y : Fin 64} (eq : tag x = tag y) : x = y := by
  have dis := List.pairwise_map.mp checked
  have lt {a b : Fin 64} (h : a.val < b.val) : tag a ≠ tag b := by
    have ha : a.val < (List.finRange 64).length := by simp
    have hb : b.val < (List.finRange 64).length := by simp
    have d := dis.rel_getElem_of_lt ha hb h
    simpa using d
  exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt (fun h => lt h eq.symm))
    (Nat.le_of_not_gt (fun h => lt h eq)))

private theorem actual (p : Schedule) :
    tag (mask p) = ((view p).1, pack (view p).2) := by
  simp only [tag,view,image_eq (canonical p) copy]

theorem early : Sufficient view (profile 7) := by
  intro p r same
  have eq : mask p = mask r := separate (by rw [actual,actual,same])
  exact (canonical r).symm.trans (by rw [← eq,canonical])

theorem late : ¬Budget 3 7 1 (fun _ => True) 1 0 (fun _ => True) := by
  rw [tradeoff (by decide)]
  decide

end AsIf.Observation.Carry.Advice
