import AsIf.MathCore.AlgTools

/-!
Softsign, `x/(1+|x|)`. The inputs with `2^-25 ≤ |x| < 2^25` are swept: for a word with exponent
field `b` and significand `X`, the result is `X*U/(C + X*U)`. Its Taylor cubic at the start of
each block stays away from the midpoints, except at listed inputs. The kernel runs the
arithmetic on those.
-/

namespace AsIf.Softsign
open Packed Sweep Alg Grid EFT EFT.Lane MathCore

/-- `|x| = X*U/C`. -/
def unitOf (b : Nat) : Nat := 2^(b-126)
def baseOf (b : Nat) : Nat := 2^(max 24 (150-b))

/-- The significands `2^23 + j*2^k + i` with `i < n*2^k`, except those in `skip`. Midpoints are
the odd multiples of `2^-h`, and `D` is the required distance, in units of `2^-(26+3*k+h)`. -/
structure Run where
  b : Nat
  h : Nat
  k : Nat
  j : Nat
  n : Nat
  D : Nat
  skip : List Nat

/-- The Taylor cubic of `X*U/(C+X*U)` in units of `1/one`. -/
noncomputable def coef (one C U M X _g : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  forceNat (Nat.add C (Nat.mul U X)) fun d => forceNat (Nat.div (Nat.mul C one) d) fun q0 =>
  forceNat (Nat.div (Nat.mul U q0) d) fun q1 => forceNat (Nat.div (Nat.mul U q1) d) fun q2 =>
  f (Nat.mod (Nat.sub one q0) M) (Nat.mod q1 M) (Nat.mod (Nat.sub M (Nat.mod q2 M)) M)
    (Nat.mod (Nat.div (Nat.mul U q2) d) M) 0

/-- What the cubic is. -/
def Good (one C U X : Nat) (c0 c1 c2 c3 : Int) : Prop :=
  ∃ q0 q1 q2 q3 : Nat, q0 = C*one/(C+U*X) ∧ q1 = U*q0/(C+U*X) ∧ q2 = U*q1/(C+U*X) ∧
    q3 = U*q2/(C+U*X) ∧ c0 = one - q0 ∧ c1 = q1 ∧ c2 = -q2 ∧ c3 = q3

theorem coef_spec {one C U M X g : Nat} (hM : 0 < M)
    {f : Nat → Nat → Nat → Nat → Nat → Bool} (h : coef one C U M X g f = true) :
    ∃ c0 c1 c2 c3 g', Good one C U X c0 c1 c2 c3 ∧
      f (residue M c0) (residue M c1) (residue M c2) (residue M c3) g' = true := by
  simp only [coef, forceNat_eq] at h
  change f ((one - C*one/(C+U*X)) % M) (U*(C*one/(C+U*X))/(C+U*X) % M)
    ((M - U*(U*(C*one/(C+U*X))/(C+U*X))/(C+U*X) % M) % M)
    (U*(U*(U*(C*one/(C+U*X))/(C+U*X))/(C+U*X))/(C+U*X) % M) 0 = true at h
  refine ⟨_, _, _, _, 0, ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  have le : C*one/(C+U*X) ≤ one := by
    by_cases z : C+U*X = 0
    · rw [z, Nat.div_zero]; omega
    · apply Nat.div_le_of_le_mul
      rw [Nat.add_mul]; omega
  generalize C*one/(C+U*X) = q0 at *
  generalize U*q0/(C+U*X) = q1 at *
  generalize U*q1/(C+U*X) = q2 at *
  generalize U*q2/(C+U*X) = q3 at *
  have nat (n : Nat) : residue M n = n % M := by unfold residue; omega
  have r0 : residue M (one - q0) = (one - q0) % M := by
    rw [← nat, Int.natCast_sub le]
  have r2 : residue M (-(q2:Int)) = (M - q2 % M) % M := by
    apply Int.ofNat.inj
    change ((residue M (-(q2:Int)) : Nat) : Int) = (((M - q2 % M) % M : Nat) : Int)
    have l := Nat.mod_lt q2 hM
    rw [residue_cast hM, Int.natCast_emod, Int.natCast_sub (Nat.le_of_lt l), Int.natCast_emod,
      Int.sub_emod, Int.emod_self, Int.emod_emod_of_dvd _ (Int.dvd_refl _), ← Int.zero_emod M,
      ← Int.sub_emod, Int.zero_sub]
  rwa [r0, nat, r2, nat]

noncomputable def Run.clear (s : Moments) (u : Run) : Bool :=
  forceNat (2^(26+3*u.k+u.h)) fun one => forceNat (baseOf u.b) fun C => forceNat (unitOf u.b) fun U =>
  sweep s (28+6*u.k) u.k (26+3*u.k) u.D (coef one C U) u.n (2^23 + u.j*2^u.k) 0 u.skip

/-- The distance leaves room for the arithmetic error `31/10 * 2^-48`, for the rounding of the
coefficients and for the rest of the Taylor series. -/
def Run.room (u : Run) : Bool :=
  let d := baseOf u.b + unitOf u.b * (2^23 + u.j*2^u.k)
  decide (31*2^(3*u.k+3) + 10*(2*powers (2^u.k)) ≤ 10*u.D) &&
  decide (10*(2^(26+3*u.k+u.h)*baseOf u.b*(unitOf u.b*2^u.k)^4) ≤
    (10*u.D - 31*2^(3*u.k+3) - 10*(2*powers (2^u.k)))*d^5)

/-- All runs of a binade. The kernel keeps every packed number until a theorem is checked, so each
binade gets its own theorem, in `SoftsignSweep.lean`. -/
noncomputable def binadeClear (b k : Nat) (l : List Run) : Bool :=
  forceMoments (moments (28+6*k) k) fun s =>
  l.all fun u => !(Nat.beq u.b b) || (Nat.beq u.k k && u.clear s)

def runs : List Run := [
  ⟨102, 50, 15, 0, 1, 943644859422475, [8388608, 8388609, 8388610]⟩,
  ⟨102, 49, 15, 0, 256, 943644859422475, [11863281, 11863282, 11863283, 11863284, 11863285,
    11863286]⟩,
  ⟨103, 49, 15, 0, 1, 943644859422475, []⟩,
  ⟨103, 48, 15, 0, 256, 943644859422475, [8388608, 8388609, 8388610, 14529495, 14529496,
    14529497]⟩,
  ⟨104, 48, 15, 0, 1, 943644859422475, []⟩,
  ⟨104, 47, 15, 0, 256, 943644859422475, [10273905, 10273906, 13263555, 15693650]⟩,
  ⟨105, 47, 15, 0, 1, 943644859422475, []⟩,
  ⟨105, 46, 15, 0, 256, 943644859422475, [9378750, 11097087, 12582914]⟩,
  ⟨106, 46, 15, 0, 1, 943644859422477, []⟩,
  ⟨106, 45, 15, 0, 256, 943644859422476, [12927718, 15971441, 16512999]⟩,
  ⟨107, 45, 15, 0, 1, 943644859422491, []⟩,
  ⟨107, 44, 15, 0, 256, 943644859422483, [9610363, 11676456, 13428335, 13751956, 16379296]⟩,
  ⟨108, 44, 15, 0, 1, 943644859422603, []⟩,
  ⟨108, 43, 15, 0, 256, 943644859422539, [8518680, 8773025, 13989771]⟩,
  ⟨109, 43, 15, 0, 1, 943644859423499, []⟩,
  ⟨109, 42, 15, 0, 256, 943644859422987, [10112124, 13222080, 13550630]⟩,
  ⟨110, 42, 15, 0, 1, 943644859430666, []⟩,
  ⟨110, 41, 15, 0, 256, 943644859426571, [10193371, 14434687]⟩,
  ⟨111, 41, 15, 0, 1, 943644859488006, []⟩,
  ⟨111, 40, 15, 0, 256, 943644859455240, [11084805, 11183559, 11257056, 11354312, 13023198]⟩,
  ⟨112, 40, 15, 0, 1, 943644859946683, []⟩,
  ⟨112, 39, 15, 0, 256, 943644859684579, [10400411]⟩,
  ⟨113, 39, 15, 0, 1, 943644863615499, []⟩,
  ⟨113, 38, 15, 0, 256, 943644861518987, [8955493, 11826080, 12039189, 12426851, 12984021,
    13899280, 15189364, 15239057]⟩,
  ⟨114, 38, 15, 0, 1, 943644892956434, []⟩,
  ⟨114, 37, 15, 0, 256, 943644876189454, [9887746, 16111485]⟩,
  ⟨115, 37, 15, 0, 1, 943645127530491, []⟩,
  ⟨115, 36, 15, 0, 256, 943644993476483, [8947729, 12366838, 12811952, 13976002]⟩,
  ⟨116, 36, 15, 0, 1, 943647001670914, []⟩,
  ⟨116, 35, 15, 0, 256, 943645930546694, [8702956, 9856355, 10032720, 10228760, 10359054,
    10607557, 15845606, 16252416]⟩,
  ⟨117, 35, 15, 0, 1, 943661955650780, []⟩,
  ⟨117, 34, 15, 0, 256, 943653407536627, [11168209, 11683466, 15015412, 15774339]⟩,
  ⟨118, 34, 15, 0, 1, 943780964027286, []⟩,
  ⟨118, 33, 15, 0, 256, 943712911724880, [9705070, 11252655, 11358683, 11759176, 12572826,
    14924388]⟩,
  ⟨119, 33, 15, 0, 2, 944723145596046, []⟩,
  ⟨119, 32, 15, 1, 255, 944184002509260, [11227119, 11379068, 11590456, 12680072, 15288717]⟩,
  ⟨120, 32, 15, 0, 3, 952105263585962, []⟩,
  ⟨120, 31, 15, 2, 254, 947875061504218, [9142550, 12127314, 12801843, 12825471, 13825000,
    14777663, 16263629, 16519106]⟩,
  ⟨121, 31, 15, 0, 5, 1008764633811684, []⟩,
  ⟨121, 30, 15, 4, 252, 976204746617079, [14814373, 15185954]⟩,
  ⟨122, 30, 14, 0, 17, 121726463966536, []⟩,
  ⟨122, 29, 14, 16, 496, 119841035697173, [9364482, 9942056, 11031592, 12126331, 13129182,
    14868338]⟩,
  ⟨123, 29, 14, 0, 35, 143939553802282, []⟩,
  ⟨123, 28, 14, 34, 478, 130947580615046, [9780465, 11699572, 12168286, 12519745, 14825601,
    15426464, 16019890]⟩,
  ⟨124, 28, 13, 0, 147, 15964752610773, []⟩,
  ⟨124, 27, 13, 146, 878, 15354601769625, [9586976, 10188512, 10743776, 11437856, 12163634,
    13421774, 14361824, 14678816, 15912416, 16118424, 16652576]⟩,
  ⟨125, 27, 12, 0, 683, 1888092362334, [10117477, 10207312, 10479732, 10540528, 10562064,
    10641349, 10955376, 11040208, 11184812]⟩,
  ⟨125, 26, 12, 682, 1366, 1865574364197, [11184808, 11535704, 11853410, 11859608, 12898556,
    13970136, 14134648, 14155048, 14508680, 14549526, 14874648]⟩,
  ⟨126, 26, 12, 0, 2048, 1987848020747, [8524892, 8650364, 8750468, 9236324, 9340639, 9875213,
    9994724, 10003945, 10204700, 10233404, 10341385, 10445252, 10640804, 12209300, 12417524,
    12677804, 12704796, 13774292, 14296540, 14355764, 14633324, 14743615, 16310156, 16605140,
    16769025, 16777213, 16777215]⟩,
  ⟨127, 25, 12, 0, 2048, 2117934273004, [8388609, 8388611, 8520193, 8641657, 9433105, 9494797,
    9502447, 9635059, 9772297, 10587973, 10682077, 10747320, 10757155, 10912359, 11121547,
    11847829, 12028243, 12174907, 12193751, 12831518, 13722901, 13864769, 14916709, 15241080,
    16426921, 16648159, 16673858]⟩,
  ⟨128, 25, 12, 0, 2048, 2422222984806, [9070225, 9885540, 10823851, 11424291, 12574722,
    12582910, 12582914, 12591106, 12630923, 15309512, 15938360, 16039644]⟩,
  ⟨129, 25, 12, 0, 2048, 2563632306439, [9186268, 9646895, 11813874, 13987239, 14156028,
    14171908, 14680060, 14680068, 14701752, 15204092, 15220996, 16357779]⟩,
  ⟨130, 25, 12, 0, 2048, 2453207207208, [8947095, 10863345, 11424370, 12000376, 12013320,
    12932434, 13383214, 13561048, 13660665, 13674280, 15468536, 15706980, 15712264, 15728632,
    15728648, 15745032, 15992840]⟩,
  ⟨131, 25, 12, 0, 2048, 2249055528161, [9034828, 9108916, 10250372, 10261060, 11665597,
    12058627, 12451645, 15094593]⟩,
  ⟨132, 25, 12, 0, 2048, 2078734899730, [9103522, 9372838, 9524570, 10632402, 10695074, 10779998,
    12125690, 12320762, 12518918, 15034744, 16021640, 16065226]⟩,
  ⟨133, 25, 12, 0, 2048, 1970243425414, [9984612, 10364933, 11286761, 12451852, 12652349,
    12751427, 13438748, 14129548, 14321401, 14548999, 16304755, 16432141]⟩,
  ⟨134, 25, 12, 0, 2048, 1909153273587, [9186614, 10420234, 11407130, 11818314, 15107990]⟩,
  ⟨135, 25, 13, 0, 1024, 19057595622760, [9026478, 9527787, 10144597, 10473492, 11501579,
    12611837, 13416751, 15695887]⟩,
  ⟨136, 25, 13, 0, 1024, 16922124605461, [8610349, 9571767, 14175624, 14352936, 14663736,
    15129656, 15640376, 15706648, 15995144, 16470520, 16535048]⟩,
  ⟨137, 25, 13, 0, 1024, 15838609540003, [8680852, 8840284, 9062788, 9229228, 9429028, 9728548,
    10017628, 10201588, 10590532, 10719588, 11163436, 11299468, 11506948, 11945620, 12691180,
    12924196, 13203916, 13334748, 13623244, 13784668, 14473548, 14530228, 14739268, 15236548,
    15301076, 16319572]⟩,
  ⟨138, 25, 13, 0, 1024, 15292866528927, [8828174, 9305594, 9335962, 9476414, 9650906, 9957414,
    10172798, 10578714, 10772894, 11005994, 11183446, 11355434, 11370476, 11788178, 12004550,
    12361082, 13029470, 13268618, 13602374, 13852034, 13942018, 14151734, 14817316, 15034634,
    15238108, 15893990, 16087574]⟩,
  ⟨139, 25, 14, 0, 512, 153097061283051, [8478697, 8634307, 8963311, 9333569, 9522481, 9697243,
    9824847, 9907033, 10005157, 10302267, 10342597, 10859257, 11058547, 11479903, 13246357,
    13755605, 13962487, 14008039, 14419668, 14480455, 14940217, 15872167, 16163437, 16513087,
    16771073]⟩,
  ⟨140, 25, 14, 0, 512, 135537059985026, [8726367, 10228133, 11115035, 14121351, 15609943,
    16768004]⟩,
  ⟨141, 25, 14, 0, 512, 126749016586908, [8392194, 12906978, 13369036]⟩,
  ⟨142, 25, 14, 0, 512, 122352982911709, [11141034, 12576515, 13400578, 13787761, 14197983,
    14245075, 14886979]⟩,
  ⟨143, 25, 15, 0, 256, 1225098362279656, [9481036, 10153459, 12595084, 12975604, 13215156,
    14081732, 15394020, 16711807]⟩,
  ⟨144, 25, 15, 0, 256, 1084376979191560, [9216604, 9296402, 9896174, 10475466, 12132612,
    14221682, 14810168, 16392941, 16647096]⟩,
  ⟨145, 25, 15, 0, 256, 1014012261438219, [8454628, 9502108, 10845845, 11545579, 12341828,
    13944667, 16519073]⟩,
  ⟨146, 25, 15, 0, 256, 978828895968907, [9099491, 9418772, 12485354, 15339153]⟩,
  ⟨147, 25, 15, 0, 256, 961236961581051, [9256387, 9942046, 11671099, 12782633, 14128174,
    15790313]⟩,
  ⟨148, 25, 15, 0, 256, 952440931473193, [12201608, 14913077]⟩,
  ⟨149, 25, 15, 0, 256, 948042900690702, [9586978, 9586979, 13421770, 13421771, 13421772]⟩,
  ⟨150, 25, 15, 0, 256, 945843881367307, [11184808, 11184809, 11184810, 11184811]⟩,
  ⟨151, 25, 15, 0, 256, 944744370722571, [16777208, 16777209, 16777210, 16777211, 16777212,
    16777213, 16777214, 16777215]⟩]

theorem runs_room : runs.all Run.room = true := by decide +kernel

theorem Run.clear_of {u : Run} {k : Nat} (hu : u ∈ runs) (h : binadeClear u.b k runs = true) :
    u.clear (moments (28+6*u.k) u.k) = true := by
  rw [binadeClear, forceMoments_eq] at h
  have := List.all_eq_true.mp h u hu
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.beq_eq] at this
  rcases this with n | ⟨e, c⟩
  · rw [show Nat.beq u.b u.b = true from Nat.beq_refl _] at n; cases n
  · rwa [e]

/-- The first significand of a run, and the end of the run. -/
def Run.start (u : Run) : Nat := 2^23 + u.j*2^u.k
def Run.stop (u : Run) : Nat := u.start + u.n*2^u.k

/-- The result is at least `2^(24-h)`, and at most `2^(25-h)`. -/
def Run.low (u : Run) (m : Nat) : Bool :=
  decide (baseOf u.b ≤ m*(unitOf u.b*(2^(u.h-24)-1)))
def Run.high (u : Run) (m : Nat) : Bool :=
  decide (m*(unitOf u.b*(2^(u.h-24)-2)) ≤ 2*baseOf u.b)

theorem Run.low_mono {u : Run} {m n : Nat} (h : u.low m = true) (le : m ≤ n) : u.low n = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) (Nat.mul_le_mul_right _ le))

theorem Run.high_mono {u : Run} {m n : Nat} (h : u.high n = true) (le : m ≤ n) : u.high m = true :=
  decide_eq_true (Nat.le_trans (Nat.mul_le_mul_right _ le) (of_decide_eq_true h))

/-- The least significand whose result is at least `2^(25-h)`. -/
def Run.next (u : Run) : Nat :=
  let s := unitOf u.b*(2^(u.h-24)-2)
  (2*baseOf u.b + s - 1)/s

/-- `u` holds the significands from `a` up to `b`, and their results have its exponent. -/
def Run.holds (u : Run) (a b : Nat) : Bool :=
  decide (u.start ≤ a) && u.low a && decide (b ≤ u.stop) && u.high (b-1)

theorem Run.holds_iff {u : Run} {a b m : Nat} (h : u.holds a b = true) (lo : a ≤ m) (hi : m < b) :
    u.start ≤ m ∧ m < u.stop ∧ u.low m = true ∧ u.high m = true := by
  unfold holds at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h
  exact ⟨by omega, by omega, low_mono h.1.1.2 lo, high_mono h.2 (by omega)⟩

/-- The runs of one binade cover it, each where the result has the exponent of the run. -/
def covered (l : List Run) : Bool :=
  match l with
  | [u] => u.holds (2^23) (2^24)
  | [u, v] => u.holds (2^23) u.next && v.holds u.next (2^24)
  | _ => false

theorem covered_spec {l : List Run} (h : covered l = true) {m : Nat} (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ l, u.start ≤ m ∧ m < u.stop ∧ u.low m = true ∧ u.high m = true := by
  unfold covered at h
  split at h
  · rename_i u
    exact ⟨u, List.mem_singleton.mpr rfl, Run.holds_iff h lo hi⟩
  · rename_i u v
    rw [Bool.and_eq_true] at h
    by_cases c : m < u.next
    · exact ⟨u, List.mem_cons_self, Run.holds_iff h.1 lo c⟩
    · exact ⟨v, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl),
        Run.holds_iff h.2 (by omega) hi⟩
  · cases h

theorem runs_cover : ((List.range 50).all fun n =>
    covered (runs.filter fun u => Nat.beq u.b (n+102))) = true := by decide +kernel

theorem runs_h : runs.all (fun u => Nat.ble 25 u.h && Nat.ble u.h 150) = true := by decide +kernel

/-- Every significand of the binades with exponent field from 102 to 151 is in a run. -/
theorem run_of {b m : Nat} (b0 : 102 ≤ b) (b1 : b < 152) (lo : 2^23 ≤ m) (hi : m < 2^24) :
    ∃ u ∈ runs, u.b = b ∧ u.start ≤ m ∧ m < u.stop ∧ u.low m = true ∧ u.high m = true := by
  have c := List.all_eq_true.mp runs_cover (b-102) (List.mem_range.mpr (by omega))
  rw [show b-102+102 = b by omega] at c
  obtain ⟨u, mem, r⟩ := covered_spec c lo hi
  obtain ⟨mem, e⟩ := List.mem_filter.mp mem
  exact ⟨u, mem, Nat.beq_eq.mp e, r⟩

/-- What the sweep says about one significand. -/
theorem run_far {u : Run} (clear : u.clear (moments (28+6*u.k) u.k) = true)
    {m : Nat} (lo : u.start ≤ m) (hi : m < u.stop) (hl : m ∉ u.skip) :
    ∃ Z c0 c1 c2 c3, u.start ≤ Z ∧ Z ≤ m ∧ m < Z+2^u.k ∧
      Good (2^(26+3*u.k+u.h)) (baseOf u.b) (unitOf u.b) Z c0 c1 c2 c3 ∧
      ∀ z : Int, z % 2 = 1 → u.D ≤ (cubicAt c0 c1 c2 c3 (m-Z) - z*2^(26+3*u.k)).natAbs := by
  simp only [Run.clear, forceNat_eq] at clear
  exact sweep_sound (moments_of _ _)
    (fun X g f h => coef_spec (X := X) (g := g) (f := f) (Nat.two_pow_pos _) h) clear lo hi hl

theorem run_room {u : Run} (hu : u ∈ runs) :
    31*2^(3*u.k+3) + 10*(2*powers (2^u.k)) ≤ 10*u.D ∧
    10*(2^(26+3*u.k+u.h)*baseOf u.b*(unitOf u.b*2^u.k)^4) ≤
      (10*u.D - 31*2^(3*u.k+3) - 10*(2*powers (2^u.k)))*(baseOf u.b + unitOf u.b*u.start)^5 := by
  have := List.all_eq_true.mp runs_room u hu
  unfold Run.room at this
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
  exact this

end AsIf.Softsign
