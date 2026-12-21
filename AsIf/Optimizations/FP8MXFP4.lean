import AsIf.Float.IEEE754

/-!
Integer dot products of MXFP4 and FP8 (E4M3) values after scaling by 2 and 512.
The laws are over unbounded `Int`, and the block bounds show how many bits a
sum of 32 products needs. The definitions decode the formats from their bit
fields.
-/

namespace AsIf.FP8MXFP4

/-- Twice the value of a 4-bit E2M1 code with fields `s | e : 2 | m : 1`. -/
def mxfp4Int2 (code : Nat) : Int :=
  let mag := match code % 8 with
    | 0 => (0 : Int)
    | 1 => 1
    | 2 => 2
    | 3 => 3
    | 4 => 4
    | 5 => 6
    | 6 => 8
    | _ => 12
  if (code / 8) % 2 = 1 then -mag else mag

/-- The scaled value plus 12. -/
def mxfp4Unsigned (code : Nat) : Int := mxfp4Int2 code + 12

/-- Sum of products, up to the shorter length. -/
def intDot : List Int → List Int → Int
  | w :: ws, x :: xs => w * x + intDot ws xs
  | _, _ => 0

/-- Sum of a list. -/
def intSum : List Int → Int
  | x :: xs => x + intSum xs
  | [] => 0

/-- The scaled value lies in `[-12, 12]`. -/
theorem mxfp4_int2_bound (code : Nat) : -12 ≤ mxfp4Int2 code ∧ mxfp4Int2 code ≤ 12 := by
  unfold mxfp4Int2
  have hm : code % 8 < 8 := Nat.mod_lt _ (by decide)
  have hs : (code / 8) % 2 < 2 := Nat.mod_lt _ (by decide)
  match h1 : code % 8, h2 : (code / 8) % 2 with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 3, 0 | 3, 1
  | 4, 0 | 4, 1 | 5, 0 | 5, 1 | 6, 0 | 6, 1 | 7, 0 | 7, 1 => simp
  | n + 8, _ => omega
  | _, m + 2 => omega

/-- The biased value lies in `[0, 24]`. -/
theorem mxfp4_unsigned_range (code : Nat) : 0 ≤ mxfp4Unsigned code ∧ mxfp4Unsigned code ≤ 24 := by
  unfold mxfp4Unsigned
  have ⟨hlo, hhi⟩ := mxfp4_int2_bound code
  omega

/-- The product splits at any position. -/
theorem intDot_append (w1 w2 x1 x2 : List Int) (hlen : w1.length = x1.length) :
    intDot (w1 ++ w2) (x1 ++ x2) = intDot w1 x1 + intDot w2 x2 := by
  induction w1 generalizing x1 with
  | nil =>
    cases x1 with
    | nil => simp [intDot]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases x1 with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.cons_append, intDot]
      have hlen' : ws.length = xs.length := by simpa using hlen
      rw [ih xs hlen']
      omega

/-- The product is symmetric. -/
theorem intDot_comm (w x : List Int) : intDot w x = intDot x w := by
  induction w generalizing x with
  | nil => cases x <;> rfl
  | cons a as ih =>
    cases x with
    | nil => rfl
    | cons b bs =>
      simp only [intDot, Int.mul_comm a b, ih bs]

/-- Adding 12 to each weight adds 12 times the activation sum. -/
theorem mxfp4_vnni_bias_identity (ws xs : List Int) (hlen : ws.length = xs.length) :
    intDot (ws.map (· + 12)) xs - 12 * intSum xs = intDot ws xs := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [intDot, intSum]
    | cons _ _ => simp at hlen
  | cons w wt ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xt =>
      have hlen' : wt.length = xt.length := by simpa using hlen
      simp only [List.map_cons, intDot, intSum]
      have hsub := ih xt hlen'
      have hmul : (w + 12) * x = w * x + 12 * x := Int.add_mul w 12 x
      have hdist : 12 * (x + intSum xt) = 12 * x + 12 * intSum xt := Int.mul_add 12 x (intSum xt)
      omega

/-- Factors bounded by `B` give at most `B * B` per element. -/
theorem intDot_bound (B : Int) (hB : 0 ≤ B) (ws xs : List Int)
    (hw : ∀ w ∈ ws, -B ≤ w ∧ w ≤ B) (hx : ∀ x ∈ xs, -B ≤ x ∧ x ≤ B) :
    -(ws.length : Int) * (B * B) ≤ intDot ws xs ∧ intDot ws xs ≤ (ws.length : Int) * (B * B) := by
  induction ws generalizing xs with
  | nil => simp [intDot]
  | cons w wt ih =>
    cases xs with
    | nil =>
      simp only [intDot, List.length_cons]
      have hsq : 0 ≤ B * B := Int.mul_nonneg hB hB
      have hlen : (0 : Int) ≤ (wt.length + 1 : Nat) := Int.natCast_nonneg _
      have hprod : 0 ≤ ((wt.length + 1 : Nat) : Int) * (B * B) := Int.mul_nonneg hlen hsq
      have hneg : -((wt.length + 1 : Nat) : Int) * (B * B) = -(((wt.length + 1 : Nat) : Int) * (B * B)) :=
        Int.neg_mul ..
      omega
    | cons x xt =>
      simp only [intDot, List.length_cons]
      have ⟨hw1, hw2⟩ := hw w (List.mem_cons_self ..)
      have ⟨hx1, hx2⟩ := hx x (List.mem_cons_self ..)
      have ⟨ht1, ht2⟩ := ih xt (fun a ha => hw a (List.mem_cons_of_mem _ ha))
                               (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      have hwx_hi : w * x ≤ B * B := by
        by_cases hwn : 0 ≤ w
        · have h1 : w * x ≤ w * B := Int.mul_le_mul_of_nonneg_left hx2 hwn
          have h2 : w * B ≤ B * B := Int.mul_le_mul_of_nonneg_right hw2 hB
          omega
        · have hwn' : 0 ≤ -w := by omega
          have h1 : (-w) * (-x) ≤ (-w) * B := Int.mul_le_mul_of_nonneg_left (by omega) hwn'
          have h2 : (-w) * B ≤ B * B := Int.mul_le_mul_of_nonneg_right (by omega) hB
          have hneg : (-w) * (-x) = w * x := Int.neg_mul_neg w x
          omega
      have hwx_lo : -(B * B) ≤ w * x := by
        by_cases hwn : 0 ≤ w
        · have h1 : w * (-B) ≤ w * x := Int.mul_le_mul_of_nonneg_left (by omega) hwn
          have h2 : B * (-B) ≤ w * (-B) := by
            have h3 : w * B ≤ B * B := Int.mul_le_mul_of_nonneg_right hw2 hB
            have h4 : w * (-B) = -(w * B) := Int.mul_neg w B
            have h5 : B * (-B) = -(B * B) := Int.mul_neg B B
            omega
          have h5 : B * (-B) = -(B * B) := Int.mul_neg B B
          omega
        · have hwn' : 0 ≤ -w := by omega
          have h1 : (-w) * x ≤ (-w) * B := Int.mul_le_mul_of_nonneg_left hx2 hwn'
          have h2 : (-w) * B ≤ B * B := Int.mul_le_mul_of_nonneg_right (by omega) hB
          have h3 : (-w) * x = -(w * x) := Int.neg_mul w x
          omega
      have hcast : ((wt.length + 1 : Nat) : Int) * (B * B) =
          (wt.length : Int) * (B * B) + B * B := by
        rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]
      have hnegcast : -((wt.length + 1 : Nat) : Int) * (B * B) =
          -(wt.length : Int) * (B * B) - B * B := by
        have h1 : -((wt.length + 1 : Nat) : Int) * (B * B) =
            -(((wt.length + 1 : Nat) : Int) * (B * B)) := Int.neg_mul ..
        have h2 : -(wt.length : Int) * (B * B) = -((wt.length : Int) * (B * B)) := Int.neg_mul ..
        rw [h1, h2, hcast]
        omega
      omega

/-- The magnitude for 32 products is at most 4608. -/
theorem mxfp4_block32_bound (wc xc : List Nat) (hlen : wc.length = 32) :
    -4608 ≤ intDot (wc.map mxfp4Int2) (xc.map mxfp4Int2) ∧
    intDot (wc.map mxfp4Int2) (xc.map mxfp4Int2) ≤ 4608 := by
  have hb := intDot_bound 12 (by omega) (wc.map mxfp4Int2) (xc.map mxfp4Int2)
    (fun w hw => by rcases List.mem_map.mp hw with ⟨c, _, rfl⟩; exact mxfp4_int2_bound c)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact mxfp4_int2_bound c)
  simp only [List.length_map, hlen] at hb
  have ⟨h1, h2⟩ := hb
  exact ⟨by omega, by omega⟩

/-- 512 times the value of an E4M3 byte with fields `s | e : 4 | m : 3` and bias
7. The largest value is 448 and the smallest positive one `2^-9`. NaN codes
give 0 here. -/
def e4m3Int512 (byte : Nat) : Int :=
  let s := (byte / 128) % 2
  let e := (byte / 8) % 16
  let m := byte % 8
  let mag : Nat :=
    if e = 0 then m
    else if e = 15 ∧ m = 7 then 0
    else (8 + m) * 2 ^ (e - 1)
  if s = 1 then -(mag : Int) else (mag : Int)

/-- The scaled value lies in `[-229376, 229376]`. -/
theorem e4m3_int512_bound (byte : Nat) :
    -229376 ≤ e4m3Int512 byte ∧ e4m3Int512 byte ≤ 229376 := by
  unfold e4m3Int512
  have he : (byte / 8) % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : byte % 8 < 8 := Nat.mod_lt _ (by decide)
  have hmag : (if (byte / 8) % 16 = 0 then byte % 8
      else if (byte / 8) % 16 = 15 ∧ byte % 8 = 7 then 0
      else (8 + byte % 8) * 2 ^ ((byte / 8) % 16 - 1)) ≤ 229376 := by
    split
    · omega
    · split
      · omega
      · have he1 : (byte / 8) % 16 ≤ 15 := by omega
        by_cases h15 : (byte / 8) % 16 = 15
        · have hm6 : byte % 8 ≤ 6 := by omega
          rw [h15]
          have hpow : 2 ^ (15 - 1) = 16384 := by decide
          rw [hpow]; omega
        · have he14 : (byte / 8) % 16 - 1 ≤ 13 := by omega
          have hpow : 2 ^ ((byte / 8) % 16 - 1) ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) he14
          have h213 : 2 ^ 13 = 8192 := by decide
          have h1 : (8 + byte % 8) * 2 ^ ((byte / 8) % 16 - 1) ≤ 15 * 8192 := by
            have hle1 : 8 + byte % 8 ≤ 15 := by omega
            have hle2 : 2 ^ ((byte / 8) % 16 - 1) ≤ 8192 := by omega
            exact Nat.mul_le_mul hle1 hle2
          omega
  dsimp only
  split <;> omega

/-- The magnitude for 32 products is at most 1683627180032, below `2^41`. -/
theorem e4m3_block32_bound (wb xb : List Nat) (hlen : wb.length = 32) :
    -1683627180032 ≤ intDot (wb.map e4m3Int512) (xb.map e4m3Int512) ∧
    intDot (wb.map e4m3Int512) (xb.map e4m3Int512) ≤ 1683627180032 := by
  have hb := intDot_bound 229376 (by omega) (wb.map e4m3Int512) (xb.map e4m3Int512)
    (fun w hw => by rcases List.mem_map.mp hw with ⟨c, _, rfl⟩; exact e4m3_int512_bound c)
    (fun x hx => by rcases List.mem_map.mp hx with ⟨c, _, rfl⟩; exact e4m3_int512_bound c)
  simp only [List.length_map, hlen] at hb
  have ⟨h1, h2⟩ := hb
  exact ⟨by omega, by omega⟩

end AsIf.FP8MXFP4
