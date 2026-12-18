import AsIf.Optimizations.BFOne.Census
import AsIf.Optimizations.BFOne.Examples

/-!
Two sharp boundaries. At fewer than 24 significant bits a product
off the BF16 midpoint can still cause double rounding. Ordinary RN
promotion first works for every finite triple at 261 significant bits.
-/

namespace AsIf.BFOne.Precision
open Grid Fused Census

variable {g : Format} {h : Odd.Extension .bfloat16 g} {t d : Nat}

private theorem increasing_mid {i j : Nat} (lt : i < j) : mid i < mid j := by
  have := increasing (n := 128) (by decide) lt
  have := increasing (n := 128) (by decide) (show i+1 < j+1 by omega)
  have := mid_sum i
  have := mid_sum j
  omega

/-- `177·(209/128)` is exactly `289 + 1/128`, strictly between
successive BF16 midpoints. The negative addend moves it to
`289 + 1/32768`, a wide rounding tie at 23 significant bits. -/
theorem cancellation :
    value 128 0x4331 * value 128 0x3fd1 = mid 0x4390 + 2^259 ∧
    (∀ i, value 128 0x4331 * value 128 0x3fd1 ≠ mid i) ∧
    2 * distance (mid 0x4390 + 2^251) (mid 0x4390) * 2^15 = 65536 * ulp 0x4390 ∧
    fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 0x4331)
      (read .bfloat16 0x3fd1) (read .bfloat16 0xbbff) = 0x4391 := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  intro i
  have below : mid 0x4390 < value 128 0x4331 * value 128 0x3fd1 := by decide +kernel
  have above : value 128 0x4331 * value 128 0x3fd1 < mid 0x4391 := by decide +kernel
  by_cases lt : i < 0x4390
  · have := increasing_mid lt; omega
  by_cases gt : 0x4391 < i
  · have := increasing_mid gt; omega
  rcases show i = 0x4390 ∨ i = 0x4391 by omega with rfl|rfl <;> omega

private def closeSum := mid 0x4390 + 2^251

private theorem closeExact :
    ((read .bfloat16 0x4331).mul (read .bfloat16 0x3fd1)).add .nearest
      ((read .bfloat16 0xbbff).scale 133) = .finite (Int.ofNat closeSum) false := by decide +kernel

private theorem low_mag (w : Width h t) (lt : t < 16) :
    twice h closeSum = 0x4390 := by
  obtain ⟨j,b,e,v⟩ := Odd.midpoint h (i := 0x4390) (by decide)
  change center h 0x4390 j at v
  have near : hidden t 0x4390 closeSum :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show t ≤ 15 by omega))) (Nat.le_of_eq cancellation.2.2.1)
  have eq := (window w v b e closeSum).2 (by decide) near
  exact (at_center v eq).trans (show direct (mid 0x4390) = 0x4390 by decide +kernel)

theorem low (w : Width h t) (lt : t < 16) :
    Odd.viaNearest h 0x4331 0x3fd1 0xbbff = 0x4390 := by
  have eq : Odd.viaNearest h 0x4331 0x3fd1 0xbbff =
      Format.bfloat16.pack false (twice h closeSum) := through h closeExact
  exact eq.trans (congrArg (Format.bfloat16.pack false) (low_mag w lt))

theorem cancellation_single : Odd.viaNearest Odd.bfloat 0x4331 0x3fd1 0xbbff = 0x4391 :=
  by decide +kernel

private def topSum := mid 0x7f41 - 2^133

private theorem topExact :
    ((read .bfloat16 0x7f40).mul (read .bfloat16 0x3f81)).add .nearest
      ((read .bfloat16 0x8001).scale 133) = .finite (Int.ofNat topSum) false := by decide +kernel

private theorem topMag (w : Width h t) (lt : t < 253) :
    twice h topSum = 0x7f42 := by
  obtain ⟨j,b,e,v⟩ := Odd.midpoint h (i := 0x7f41) (by decide)
  change center h 0x7f41 j at v
  have tie : 2 * distance topSum (mid 0x7f41) * 2^252 = 65536 * ulp 0x7f41 := by decide +kernel
  have near : hidden t 0x7f41 topSum :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (show t ≤ 252 by omega))) (Nat.le_of_eq tie)
  have centerEq := (window w v b e topSum).2 (by decide) near
  exact (at_center v centerEq).trans (show direct (mid 0x7f41) = 0x7f42 by decide +kernel)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 512 in
/-- One witness throughout the entire failing range. Both outputs are
finite and normal; minus the smallest subnormal breaks the tie. -/
theorem interior (w : Width h t) (lt : t < 253) :
    Odd.viaNearest h 0x7f40 0x3f81 0x8001 = 0x7f42 ∧
    fma .bfloat16 .nearest 0x7fc0 (read .bfloat16 0x7f40) (read .bfloat16 0x3f81)
      (read .bfloat16 0x8001) = 0x7f41 := by
  refine ⟨?_,by decide +kernel⟩
  have eq : Odd.viaNearest h 0x7f40 0x3f81 0x8001 =
      Format.bfloat16.pack false (twice h topSum) := through h topExact
  exact eq.trans (congrArg (Format.bfloat16.pack false) (topMag w lt))

/-- One fixed false overflow works all the way from 24 to 260 bits. -/
theorem high (w : Width h (16+d)) (le : d ≤ 236) : wrongAt h 0x7f60 0x3f92 0x8001 := by
  apply (mismatchAt w false false true (x := 0x7f60) (y := 0x3f92) (c := 1)
    (by decide) (by decide) (by decide)).mpr
  refine ⟨0x7f7f, by decide, by decide +kernel, by decide, ?_, by decide⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
    (by decide +kernel)

/-- Two-stage RN-even agrees bit for bit with the single BF16 FMA on
all ordered finite BF16 words iff the intermediate precision is at
least 261 (253 bits beyond BF16). Both signs of zero are observable. -/
theorem exact_iff (w : Width h t) :
    (∀ r, domain r → ¬wrongAt h r.1 r.2.1 r.2.2) ↔ 253 ≤ t := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro lt
    have ⟨via,once⟩ := interior w lt
    apply all (0x7f40,0x3f81,0x8001) (by simp only [domain, finite]; decide)
    change wrongAt h 0x7f40 0x3f81 0x8001
    rw [wrongAt, via, once]
    decide
  · intro big r good bad
    have wide : Width h (16+(t-16)) := by rw [Nat.add_sub_of_le (by omega)]; exact w
    obtain ⟨xs,_,len,mem⟩ := errorsAt wide
    rw [empty (by omega), List.length_eq_zero_iff] at len
    have found := (mem r).mpr ⟨good,bad⟩
    simp [len] at found

theorem interchange {bias : Nat} (b : Format.Binary g (7+t) bias) (lo : 127 ≤ bias)
    (spare : 2 ≤ t) :
    (∀ r, domain r → ¬wrongAt (ofBinary b lo spare) r.1 r.2.1 r.2.2) ↔ 261 ≤ 8+t :=
  (exact_iff (binary _ b lo)).trans (by omega)

theorem sharp (t : Nat) (lo : 2 ≤ t) :
    (∀ x y c, finite x → finite y → finite c →
      Odd.viaNearest (extend t lo) x y c = fma .bfloat16 .nearest 0x7fc0
        (read .bfloat16 x) (read .bfloat16 y) (read .bfloat16 c)) ↔ 261 ≤ 8+t := by
  rw [show 261 ≤ 8+t ↔ 253 ≤ t by omega, ← exact_iff (expanded_width t lo)]
  constructor
  · rintro eq ⟨x,y,c⟩ ⟨hx,hy,hc⟩ ne
    exact ne (eq x y c hx hy hc)
  · intro good x y c hx hy hc
    exact Decidable.byContradiction (good (x,y,c) ⟨hx,hy,hc⟩)

theorem antitone {g' : Format} {h' : Odd.Extension .bfloat16 g'} {d' : Nat}
    (a : Width h (16+d)) (b : Width h' (16+d')) (le : d ≤ d') (r : Triple) :
    errorAt h' r → errorAt h r := by
  rintro ⟨good,bad⟩
  refine ⟨good,?_⟩
  obtain ⟨x,y,c⟩ := r
  obtain ⟨hx,hy,hc⟩ := good
  obtain ⟨s,x',mx,rfl⟩ := unpack hx
  obtain ⟨t,y',my,rfl⟩ := unpack hy
  obtain ⟨u,c',mc,rfl⟩ := unpack hc
  obtain ⟨i,hi,eq,p,small,sign⟩ := (mismatchAt b s t u mx my mc).mp bad
  exact (mismatchAt a s t u mx my mc).mpr ⟨i,hi,eq,p,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) small,sign⟩

set_option maxRecDepth 4096 in
theorem double : HasSize (errorAt Odd.bfloat64) 551752256220 := by
  rw [← show count 29 = 551752256220 by decide +kernel]
  exact errorsAt (via := Odd.bfloat64) ⟨by decide,by decide⟩

set_option maxRecDepth 4096 in
theorem quadruple : HasSize (errorAt throughQuad) 252129758060 := by
  rw [← show count 89 = 252129758060 by decide +kernel]
  exact errorsAt (via := throughQuad) ⟨by decide,by decide⟩

set_option maxRecDepth 4096 in
theorem counts :
    count 0 = 732836715056 ∧ count 8 = 680848031504 ∧
    count 29 = 551752256220 ∧ count 40 = 488730727056 ∧
    count 89 = 252129758060 ∧ count 104 = 195834632096 ∧
    count 213 = 2965283420 ∧ count 232 = 4504136 ∧ count 235 = 434180 ∧
    count 236 = 144352 ∧ count 237 = 0 := by decide +kernel

end AsIf.BFOne.Precision
