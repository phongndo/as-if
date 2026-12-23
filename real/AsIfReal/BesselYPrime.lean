import Mathlib.NumberTheory.LucasPrimality
import AsIf.Float.Sweep

/-!
The products of a 24-bit number and an odd number that are close to `2/π*2^48` or `2/π*2^49`. They decide which quotients `2/π/x`
are close to a midpoint. All prime factors have a certificate for Lucas's test.
-/

namespace AsIfReal.BesselY
open AsIf.Sweep (forceNat forceNat_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-! ### Lucas's test -/

/-- `a^n % p` for `n < 2^f`. -/
noncomputable def powm (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 p
  | f+1, a, n => forceNat (Nat.mod (Nat.mul a a) p) fun b => forceNat (powm p f b (Nat.div n 2)) fun h =>
    cond (Nat.beq (Nat.mod n 2) 1) (Nat.mod (Nat.mul a h) p) h

theorem powm_eq (p : ℕ) : ∀ f a n, n < 2^f → powm p f a n = a^n % p
  | 0, a, n, h => by
    rw [show n = 0 by omega, pow_zero]; rfl
  | f+1, a, n, h => by
    unfold powm
    rw [forceNat_eq, forceNat_eq, powm_eq p f _ _ (by change n/2 < 2^f; rw [pow_succ] at h; omega)]
    change cond (Nat.beq (n%2) 1) (a*((a*a%p)^(n/2)%p)%p) ((a*a%p)^(n/2)%p) = _
    have e : (a*a%p)^(n/2) % p = a^(2*(n/2)) % p := by rw [← Nat.pow_mod, pow_mul, pow_two]
    rw [e]
    rcases Nat.mod_two_eq_zero_or_one n with c | c
    · rw [c, show Nat.beq 0 1 = false from rfl, Bool.cond_false, show 2*(n/2) = n by omega]
    · rw [c, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Nat.mul_mod_mod, ← pow_succ', show 2*(n/2)+1 = n by omega]

/-- The numbers `(p, a, factors of p-1)`, where the factors are known primes. -/
noncomputable def certOk : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (p, a, l)::r, known => Nat.blt 1 p && Nat.blt p (2^60) && Nat.beq l.prod (p-1) &&
    l.all (fun q => known.any (Nat.beq q) && !Nat.beq (powm p 60 a ((p-1)/q)) 1) && Nat.beq (powm p 60 a (p-1)) 1 && certOk r (p::known)

theorem known_mem {q : ℕ} {l : List ℕ} (h : l.any (Nat.beq q) = true) : q ∈ l := by
  obtain ⟨r, hr, e⟩ := List.any_eq_true.mp h
  rwa [Nat.beq_eq.mp e]

theorem lucas_ok {p a : ℕ} {l : List ℕ} (p1 : 1 < p) (big : p < 2^60) (e : l.prod = p-1) (pr : ∀ q ∈ l, q.Prime)
    (ne : ∀ q ∈ l, powm p 60 a ((p-1)/q) ≠ 1) (one : powm p 60 a (p-1) = 1) : p.Prime := by
  have key (n : ℕ) (hn : n < 2^60) : (a : ZMod p)^n = 1 ↔ powm p 60 a n = 1 := by
    rw [powm_eq p 60 a n hn, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt p1]
  refine lucas_primality p a ((key _ (by omega)).mpr one) fun q hq d h => ?_
  rw [← e] at d
  obtain ⟨r, hr, d⟩ := (Prime.dvd_prod_iff hq.prime).mp d
  rw [(Nat.prime_dvd_prime_iff_eq hq (pr r hr)).mp d] at h
  exact ne r hr ((key _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))).mp h)

theorem certOk_sound : ∀ (c : List (ℕ × ℕ × List ℕ)) (known : List ℕ), certOk c known = true → (∀ q ∈ known, q.Prime) →
    ∀ t ∈ c, t.1.Prime
  | [], _, _, _, _, ht => absurd ht List.not_mem_nil
  | (p, a, l)::r, known, h, hk, t, ht => by
    unfold certOk at h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨p1, big⟩, e⟩, f⟩, one⟩, rest⟩ := h
    have pp : p.Prime := lucas_ok p1 big e (fun q hq => hk q (known_mem (f q hq).1)) (fun q hq => (f q hq).2) one
    rcases List.mem_cons.mp ht with rfl | ht
    · exact pp
    · exact certOk_sound r (p::known) rest (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exacts [pp, hk q hq]) t ht

/-! ### Divisors from the prime factors -/

def divs : List ℕ → List ℕ
  | [] => [1]
  | p::l => divs l ++ (divs l).map (p*·)

theorem divs_spec : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → ∀ m, m ∣ l.prod → m ∈ divs l
  | [], _, m, h => by rw [List.prod_nil, Nat.dvd_one] at h; rw [h]; exact List.mem_cons_self
  | p::l, hp, m, h => by
    rw [List.prod_cons] at h
    have pp := hp p List.mem_cons_self
    have hl := fun q hq => hp q (List.mem_cons_of_mem p hq)
    unfold divs
    rw [List.mem_append, List.mem_map]
    by_cases d : p ∣ m
    · obtain ⟨k, rfl⟩ := d
      exact .inr ⟨k, divs_spec l hl k (Nat.dvd_of_mul_dvd_mul_left pp.pos h), rfl⟩
    · exact .inl (divs_spec l hl m (((Nat.Prime.coprime_iff_not_dvd pp).mpr d).symm.dvd_of_dvd_mul_left h))

/-! ### The numbers near `2/π` -/

/-- Primes. -/
def certs : List (ℕ × ℕ × List ℕ) :=
  [(3, 2, [2]), (5, 2, [2, 2]), (7, 3, [2, 3]), (11, 2, [2, 5]), (13, 2, [2, 2, 3]), (17, 3, [2, 2, 2, 2]), (19, 2, [2, 3, 3]),
   (23, 5, [2, 11]), (29, 2, [2, 2, 7]), (31, 3, [2, 3, 5]), (41, 6, [2, 2, 2, 5]), (43, 3, [2, 3, 7]), (47, 5, [2, 23]),
   (53, 2, [2, 2, 13]), (59, 2, [2, 29]), (61, 2, [2, 2, 3, 5]), (67, 2, [2, 3, 11]), (71, 7, [2, 5, 7]), (73, 5, [2, 2, 2, 3, 3]),
   (83, 2, [2, 41]), (89, 3, [2, 2, 2, 11]), (97, 5, [2, 2, 2, 2, 2, 3]), (101, 2, [2, 2, 5, 5]), (103, 5, [2, 3, 17]),
   (137, 3, [2, 2, 2, 17]), (139, 2, [2, 3, 23]), (151, 6, [2, 3, 5, 5]), (157, 5, [2, 2, 3, 13]), (167, 5, [2, 83]), (173, 2, [2, 2, 43]),
   (181, 2, [2, 2, 3, 3, 5]), (199, 3, [2, 3, 3, 11]), (233, 3, [2, 2, 2, 29]), (277, 5, [2, 2, 3, 23]), (313, 10, [2, 2, 2, 3, 13]),
   (337, 10, [2, 2, 2, 2, 3, 7]), (367, 6, [2, 3, 61]), (431, 7, [2, 5, 43]), (439, 15, [2, 3, 73]), (463, 3, [2, 3, 7, 11]),
   (467, 2, [2, 233]), (499, 7, [2, 3, 83]), (569, 3, [2, 2, 2, 71]), (797, 2, [2, 2, 199]), (907, 2, [2, 3, 151]),
   (1061, 2, [2, 2, 5, 53]), (1063, 3, [2, 3, 3, 59]), (1087, 3, [2, 3, 181]), (1129, 11, [2, 2, 2, 3, 47]), (1753, 7, [2, 2, 2, 3, 73]),
   (1997, 2, [2, 2, 499]), (2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]), (2473, 5, [2, 2, 2, 3, 103]), (2803, 2, [2, 3, 467]),
   (2953, 13, [2, 2, 2, 3, 3, 41]), (3037, 2, [2, 2, 3, 11, 23]), (3067, 2, [2, 3, 7, 73]), (3449, 3, [2, 2, 2, 431]),
   (3671, 13, [2, 5, 367]), (4273, 5, [2, 2, 2, 2, 3, 89]), (8389, 6, [2, 2, 3, 3, 233]), (17093, 2, [2, 2, 4273]),
   (20939, 2, [2, 19, 19, 29]), (32369, 6, [2, 2, 2, 2, 7, 17, 17]), (32429, 3, [2, 2, 11, 11, 67]), (33563, 2, [2, 97, 173]),
   (36877, 2, [2, 2, 3, 7, 439]), (41879, 13, [2, 20939]), (58451, 10, [2, 5, 5, 7, 167]), (99529, 7, [2, 2, 2, 3, 11, 13, 29]),
   (145777, 5, [2, 2, 2, 2, 3, 3037]), (160591, 7, [2, 3, 5, 53, 101]), (184559, 7, [2, 11, 8389]),
   (216649, 7, [2, 2, 2, 3, 3, 3, 17, 59]), (306653, 2, [2, 2, 31, 2473]), (310397, 2, [2, 2, 73, 1063]), (381209, 6, [2, 2, 2, 17, 2803]),
   (816859, 2, [2, 3, 3, 3, 7, 2161]), (923977, 5, [2, 2, 2, 3, 3, 41, 313]), (1451969, 3, [2, 2, 2, 2, 2, 2, 7, 7, 463]),
   (1743487, 7, [2, 3, 17, 17093]), (2901487, 3, [2, 3, 7, 7, 71, 139]), (3087943, 5, [2, 3, 11, 13, 59, 61]),
   (4055143, 3, [2, 3, 7, 7, 13, 1061]), (6092269, 2, [2, 2, 3, 7, 7, 13, 797]), (17434871, 11, [2, 5, 1743487]),
   (26239861, 6, [2, 2, 3, 3, 5, 145777]), (28142689, 19, [2, 2, 2, 2, 2, 3, 7, 41879]), (29014871, 7, [2, 5, 2901487]),
   (72855229, 2, [2, 2, 3, 61, 99529]), (110550611, 2, [2, 5, 29, 381209]), (127262771, 2, [2, 5, 41, 310397]),
   (128858017, 5, [2, 2, 2, 2, 2, 3, 7, 337, 569]), (156853877, 2, [2, 2, 181, 216649]), (252068767, 3, [2, 3, 137, 306653]),
   (2413172479, 3, [2, 3, 277, 1451969]), (5195492479, 6, [2, 3, 3, 11, 26239861]), (16314702563, 2, [2, 17, 17, 23, 1087, 1129]),
   (19525201373, 2, [2, 2, 67, 72855229]), (235934872417, 5, [2, 2, 2, 2, 2, 3, 3, 3, 19, 31, 157, 2953]),
   (1086015367277, 2, [2, 2, 7, 7, 43, 128858017]), (2297340200009, 3, [2, 2, 2, 7, 17, 2413172479]),
   (27568082400109, 6, [2, 2, 3, 2297340200009]), (358385071201411, 13, [2, 3, 5, 11, 1086015367277])]

/-- The factors of the nine numbers from `low 48` on and of the 18 numbers from `low 49` on. -/
def rows : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 160591, 17434871], [3, 5, 11, 1086015367277], [2, 3087943, 29014871], [907, 32429, 6092269],
   [2, 2, 3, 3, 3, 7, 58451, 4055143], [17, 17, 59, 67, 156853877], [2, 5, 3449, 5195492479], [3, 1753, 36877, 923977],
   [2, 2, 2, 19, 43, 33563, 816859], [2, 2, 2, 2, 2, 2, 2, 160591, 17434871], [7, 151, 3067, 110550611], [2, 3, 5, 11, 1086015367277],
   [358385071201411], [2, 2, 3087943, 29014871], [3, 29, 32369, 127262771], [2, 907, 32429, 6092269], [5, 3671, 19525201373],
   [2, 2, 2, 3, 3, 3, 7, 58451, 4055143], [13, 27568082400109], [2, 17, 17, 59, 67, 156853877], [3, 23, 184559, 28142689],
   [2, 2, 5, 3449, 5195492479], [11, 1997, 16314702563], [2, 3, 1753, 36877, 923977], [7, 7, 31, 235934872417],
   [2, 2, 2, 2, 19, 43, 33563, 816859], [3, 3, 5, 5, 71, 89, 252068767]]

theorem certs_ok : certOk certs [2] = true := by decide +kernel

def numbers : List ℕ := (List.range 9).map (179192535600704 + ·) ++ (List.range 18).map (358385071201408 + ·)

/-- The factors `m` of 24 bits with an odd cofactor of 25 bits. -/
def special : List ℕ := [0x9cd3c0, 0xbc791c, 0xb9ebda, 0xc0a608, 0xc2506b, 0xc76db0]

noncomputable def rowOk (l : List ℕ) : Bool := l.all (fun p => Nat.beq p 2 || certs.any fun c => Nat.beq p c.1) &&
  (divs l).all fun m => Nat.blt m (2^23) || Nat.ble (2^24) m || Nat.beq (l.prod/m%2) 0 || Nat.blt (l.prod/m) (2^24) || Nat.ble (2^25) (l.prod/m) || special.any (Nat.beq m)

theorem rows_ok : rows.all rowOk = true := by decide +kernel
theorem rows_prod : rows.map List.prod = numbers := by decide +kernel

theorem special_of {N m k : ℕ} (hN : N ∈ numbers) (e : m*k = N) (odd : k%2 = 1) (k1 : 2^24 ≤ k) (k2 : k < 2^25) (m1 : 2^23 ≤ m) (m2 : m < 2^24) : m ∈ special := by
  rw [← rows_prod] at hN
  obtain ⟨l, hl, p⟩ := List.mem_map.mp hN
  have ok := List.all_eq_true.mp rows_ok l hl
  simp only [rowOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at ok
  obtain ⟨pr, ok⟩ := ok
  have pr : ∀ q ∈ l, q.Prime := fun q hq => by
    rcases pr q hq with h | h
    · rw [h]; exact Nat.prime_two
    · obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
      rw [Nat.beq_eq.mp h]
      exact certOk_sound certs [2] certs_ok (fun q hq => by rw [List.mem_singleton.mp hq]; exact Nat.prime_two) c hc
  have d := ok m (divs_spec l pr m (by rw [p, ← e]; exact Nat.dvd_mul_right m k))
  have q : l.prod/m = k := by rw [p, ← e]; exact Nat.mul_div_cancel_left k (by omega)
  rw [q] at d
  rcases d with ((((d | d) | d) | d) | d) | d
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact known_mem d

end AsIfReal.BesselY
