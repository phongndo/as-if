import AsIf.Optimizations.TailInput

/-!
Two branch-level correctness theorems. The only inputs are the positive
binary32 magnitude word and a NaN propagation choice (unused here).
The output is the exact word of the modeled IEEE operations. Rounding
is nearest-even, with no intermediate rounding of the large square.
-/

namespace AsIf.TailFMA
open Grid Format TailInput TailRounding TailCorrection ActivationBoundary ExpExpr

private theorem combine {i m s x n d q r : Nat} {norm : Expr} {op : ShiftedLog.Op}
    (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf)
    (hx : x < 2*binary32.sign) (hx' : x % binary32.sign = i)
    (hm : m = a i * scale32)
    (hn : norm = .root Gaussian.pi ∨ norm = .root (.times (.rat 2 1) Gaussian.pi))
    (hq : 3*(scale32*scale32) ≤ q)
    (form : ShiftedLog.formulaOf op x = ⟨true,n,d,body norm m (scale32*scale32) q⟩)
    (hd : 0 < d) (hs : s = a i * a i ∨ s = 2*(a i * a i)) (h : 2*n = s*d)
    (hr : r = binary32.pack true (result s)) :
    ShiftedLog.rounded binary32 op x r := by
  obtain ⟨u,b,hu,ranges,window⟩ := windows hi hf
  have pos : 0 < q := Nat.lt_of_lt_of_le (by decide) hq
  have hbody := bound ranges (fun _ hj => uniform hn hm (large hi) hu pos hq hj)
  let z : ShiftedLog.Target := ⟨true,n,d,body norm m (scale32*scale32) q⟩
  have hc := TailRounding.rounded (z := z) (large hi) window hs hd h hbody.1 hbody.2
  simp only [ShiftedLog.rounded,form,hr,ShiftedLog.valid,ShiftedLog.offsetOf,pack,↓reduceIte,
    hx',Nat.add_sub_cancel_left,decide_eq_true_eq]
  exact ⟨⟨hx,hf,hd,Nat.le_add_right _ _⟩,hc⟩

private theorem fused {i s x y : Nat} {u v : Int} {su sv : Bool}
    (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf)
    (hs : s = a i * a i ∨ s = 2*(a i * a i))
    (hx : Fused.read binary32 x = .finite u su)
    (hy : Fused.read binary32 y = .finite v sv)
    (hp : u*v = -(s : Int)*2^297) (nan : Nat) :
    IEEE754.fma binary32 .rn nan x y 0xc1880000 = binary32.pack true (result s) := by
  obtain ⟨_,b,_,_,hw⟩ := windows hi hf
  have hb : 34 < b := by unfold LogTail.Window at hw; omega
  apply LogTail.fma_eq (large hi) hw hs (by decide : 0 < 1) _ _ hx hy hp
  · omega
  · omega

private theorem argument {i : Nat} (hi : 0x4b000000 ≤ i) :
    4*scale32 ≤ a i*scale32 ∧
    3*(scale32*scale32) ≤ a i*scale32*(a i*scale32) := by
  have ha := large hi
  have hp := Nat.mul_le_mul ha ha
  rw [Nat.mul_mul_mul_comm (a i)]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

private theorem twice (v w : Nat) :
    2 * (v*w * (v*w)) = v*v * (2*(w*w)) ∧
    2 * (v*w * (v*w)) = 2*(v*v)*(w*w) := by
  constructor <;> ac_rfl

private theorem negate (v l r : Int) :
    -(v*l*(v*r)) = -(v*v*(l*r)) :=
  congrArg Neg.neg (by ac_rfl)

private theorem full (v l r c : Int) (h : l*l = c*r) :
    -(v*l*(v*l)) = -(c*(v*v)*r) := by
  rw [negate v l l,h]
  exact congrArg Neg.neg (by ac_rfl)

/-- Negative x, with i the sign-cleared input word. The half factor is
formed by binary32 multiplication by −0.5. The second operand is x. -/
theorem log_cdf {i : Nat} (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf) (nan : Nat) :
    ShiftedLog.rounded binary32 .logCdf (bits true i)
      (IEEE754.fma binary32 .rn nan
        (IEEE754.fmul binary32 .rn nan 0xbf000000 (bits true i)) (bits true i) 0xc1880000) := by
  have lt := Nat.lt_trans hf binary32.room
  have sign : bits true i = binary32.sign + i := rfl
  have hx : bits true i % binary32.sign = i := by rw [sign]; simp [Nat.mod_eq_of_lt lt]
  have hm := TailInput.exact hi hf true
  obtain ⟨hl,hq⟩ := argument hi
  rw [← hm] at hl hq
  have hneg : binary32.sign ≤ bits true i := by omega
  let m := units (bits true i)
  refine combine (i := i) (n := m*m) (d := 2*(scale32*scale32)) hi hf (by omega) hx hm
    (.inr rfl) hq ?_ (by decide) (.inl rfl) ?_ ?_
  · simp only [ShiftedLog.formulaOf,hneg,hl, and_self,↓reduceIte]
    rfl
  · dsimp only [m]
    rw [hm]
    exact (twice _ _).1
  · let j := i - 8388608
    have hj : j + 8388608 = i := Nat.sub_add_cancel (by omega)
    have hf' : j < binary32.inf := by omega
    rw [half_mul hj hi hf]
    apply fused hi hf (.inl rfl) (read_pos hf') (read_neg hf)
    have val := decoded hi
    have val' : value binary32.n j = a i * 2^148 := by
      have h := halved hj hi
      change value binary32.n i = a i * 2^149 at val
      omega
    rw [val,val']
    simp only [Int.natCast_mul,Int.mul_neg,Int.neg_mul]
    rw [show (2:Int)^297 = ↑(2^148 : Nat) * ↑scale32 by decide +kernel]
    exact negate ..

/-- Positive x. The first FMA operand is obtained by setting its sign bit. -/
theorem log_erfc {i : Nat} (hi : 0x4b000000 ≤ i) (hf : i < binary32.inf) (nan : Nat) :
    ShiftedLog.rounded binary32 .logErfc i
      (IEEE754.fma binary32 .rn nan (bits true i) i 0xc1880000) := by
  have lt := Nat.lt_trans hf binary32.room
  have hm : units i = a i*scale32 := TailInput.exact hi hf false
  obtain ⟨hl,hq⟩ := argument hi
  rw [← hm] at hl hq
  have hge : 3*scale32 ≤ units i := by omega
  have q : 3*(scale32*scale32) ≤ 2*(units i*units i) := by omega
  refine combine (i := i) (n := units i*units i) (d := scale32*scale32) hi hf (by omega)
    (Nat.mod_eq_of_lt lt) hm (.inl rfl) q ?_ (by decide) (.inr rfl) ?_ ?_
  · simp only [ShiftedLog.formulaOf,Nat.not_le_of_gt lt,hge,↓reduceIte]
    rfl
  · rw [hm]
    exact (twice _ _).2
  · apply fused hi hf (.inr rfl) (read_neg hf) (read_pos hf)
    rw [decoded hi]
    simp only [Int.natCast_mul,Int.neg_mul]
    exact full _ _ _ _ (by decide +kernel)

end AsIf.TailFMA
