import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB299

/-! The point checks of the binade `2^(-8)` of `sinf` and `cosf`: 105 sines and 30 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB299
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3b80551f#32, 0x3b805509#32),
  (0x3b824ac5#32, 0x3b824aaf#32),
  (0x3b824ac6#32, 0x3b824aaf#32),
  (0x3b8431c5#32, 0x3b8431ae#32),
  (0x3b8431c6#32, 0x3b8431ae#32),
  (0x3b860b25#32, 0x3b860b0d#32),
  (0x3b87d7ce#32, 0x3b87d7b5#32),
  (0x3b87d7cf#32, 0x3b87d7b5#32),
  (0x3b899893#32, 0x3b899879#32),
  (0x3b899894#32, 0x3b899879#32),
  (0x3b8b4e31#32, 0x3b8b4e16#32),
  (0x3b8b4e32#32, 0x3b8b4e16#32),
  (0x3b8cf954#32, 0x3b8cf937#32),
  (0x3b8e9a95#32, 0x3b8e9a77#32),
  (0x3b903283#32, 0x3b903264#32),
  (0x3b91c19e#32, 0x3b91c17f#32),
  (0x3b93485d#32, 0x3b93483d#32),
  (0x3b93485e#32, 0x3b93483d#32),
  (0x3b94c72d#32, 0x3b94c70c#32),
  (0x3b963e72#32, 0x3b963e4f#32),
  (0x3b97ae87#32, 0x3b97ae64#32),
  (0x3b9917c3#32, 0x3b99179f#32),
  (0x3b9917c4#32, 0x3b99179f#32),
  (0x3b9a7a76#32, 0x3b9a7a50#32),
  (0x3b9bd6e8#32, 0x3b9bd6c1#32),
  (0x3b9d2d5e#32, 0x3b9d2d37#32),
  (0x3b9e7e19#32, 0x3b9e7df1#32),
  (0x3b9fc954#32, 0x3b9fc92b#32),
  (0x3ba10f48#32, 0x3ba10f1e#32),
  (0x3ba25029#32, 0x3ba24ffe#32),
  (0x3ba38c29#32, 0x3ba38bfd#32),
  (0x3ba4c376#32, 0x3ba4c348#32),
  (0x3ba5f63b#32, 0x3ba5f60c#32),
  (0x3ba724a2#32, 0x3ba72473#32),
  (0x3ba974f1#32, 0x3ba974bf#32),
  (0x3baa971f#32, 0x3baa96ed#32),
  (0x3babb580#32, 0x3babb54c#32),
  (0x3bacd031#32, 0x3baccffd#32),
  (0x3bade751#32, 0x3bade71c#32),
  (0x3baefafc#32, 0x3baefac6#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3bb1185e#32, 0x3bb11826#32),
  (0x3bb22247#32, 0x3bb2220d#32),
  (0x3bb3291f#32, 0x3bb328e4#32),
  (0x3bb42cfc#32, 0x3bb42cc1#32),
  (0x3bb52df4#32, 0x3bb52db8#32),
  (0x3bb72785#32, 0x3bb72747#32),
  (0x3bb82044#32, 0x3bb82004#32),
  (0x3bba0a07#32, 0x3bba09c6#32),
  (0x3bbafb2d#32, 0x3bbafaeb#32),
  (0x3bbcd651#32, 0x3bbcd60d#32),
  (0x3bbea84c#32, 0x3bbea805#32),
  (0x3bbf8dfc#32, 0x3bbf8db5#32),
  (0x3bc0718b#32, 0x3bc07143#32),
  (0x3bc15305#32, 0x3bc152bb#32),
  (0x3bc23275#32, 0x3bc2322b#32),
  (0x3bc30fe8#32, 0x3bc30f9c#32),
  (0x3bc4c501#32, 0x3bc4c4b4#32),
  (0x3bc59cbd#32, 0x3bc59c6e#32),
  (0x3bc746c5#32, 0x3bc74674#32),
  (0x3bc81924#32, 0x3bc818d3#32),
  (0x3bc8e9cd#32, 0x3bc8e97a#32),
  (0x3bc9b8c8#32, 0x3bc9b874#32),
  (0x3bca861d#32, 0x3bca85c9#32),
  (0x3bcdab9f#32, 0x3bcdab46#32),
  (0x3bcf354b#32, 0x3bcf34f0#32),
  (0x3bd0b935#32, 0x3bd0b8d8#32),
  (0x3bd52467#32, 0x3bd52405#32),
  (0x3bd5dc6f#32, 0x3bd5dc0b#32),
  (0x3bd6933c#32, 0x3bd692d8#32),
  (0x3bd7fd3b#32, 0x3bd7fcd5#32),
  (0x3bd8b077#32, 0x3bd8b00f#32),
  (0x3bd9628c#32, 0x3bd96224#32),
  (0x3bdb7213#32, 0x3bdb71a7#32),
  (0x3bdecbe3#32, 0x3bdecb73#32),
  (0x3be01be5#32, 0x3be01b73#32),
  (0x3be0c26f#32, 0x3be0c1fb#32),
  (0x3be16803#32, 0x3be1678f#32),
  (0x3be49600#32, 0x3be49586#32),
  (0x3be5361b#32, 0x3be535a0#32),
  (0x3be673b8#32, 0x3be6733c#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3be8e4e3#32, 0x3be8e463#32),
  (0x3bea189d#32, 0x3bea181b#32),
  (0x3bebe05d#32, 0x3bebdfd8#32),
  (0x3bec76c3#32, 0x3bec763c#32),
  (0x3beda156#32, 0x3beda0cd#32),
  (0x3bf07f39#32, 0x3bf07eac#32),
  (0x3bf10feb#32, 0x3bf10f5c#32),
  (0x3bf19ff0#32, 0x3bf19f60#32),
  (0x3bf22f4a#32, 0x3bf22eb9#32),
  (0x3bf2bdfb#32, 0x3bf2bd6a#32),
  (0x3bf34c05#32, 0x3bf34b73#32),
  (0x3bf3d96a#32, 0x3bf3d8d7#32),
  (0x3bf4662c#32, 0x3bf46597#32),
  (0x3bf57dcd#32, 0x3bf57d37#32),
  (0x3bf608b0#32, 0x3bf60819#32),
  (0x3bf692f7#32, 0x3bf6925e#32),
  (0x3bf7a5b7#32, 0x3bf7a51c#32),
  (0x3bf93d6e#32, 0x3bf93cd0#32),
  (0x3bfa4a5f#32, 0x3bfa49bf#32),
  (0x3bfc5d95#32, 0x3bfc5cf2#32),
  (0x3bfde655#32, 0x3bfde5ae#32),
  (0x3bfe6833#32, 0x3bfe678b#32),
  (0x3bfee98d#32, 0x3bfee8e4#32),
  (0x3bff6a64#32, 0x3bff69bb#32),
  (0x3bffeaba#32, 0x3bffea0f#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3b9038e0#32, 0x3f7fff5d#32),
  (0x3b918c20#32, 0x3f7fff5a#32),
  (0x3b926c96#32, 0x3f7fff58#32),
  (0x3b934bb6#32, 0x3f7fff56#32),
  (0x3b986bad#32, 0x3f7fff4a#32),
  (0x3b9fcccf#32, 0x3f7fff38#32),
  (0x3ba35d63#32, 0x3f7fff30#32),
  (0x3ba6da79#32, 0x3f7fff27#32),
  (0x3ba73c8e#32, 0x3f7fff25#32),
  (0x3ba86176#32, 0x3f7fff22#32),
  (0x3bab054a#32, 0x3f7fff1c#32),
  (0x3bad4060#32, 0x3f7fff15#32),
  (0x3bafd17c#32, 0x3f7fff0f#32),
  (0x3bb1a109#32, 0x3f7fff0a#32),
  (0x3bb1fd2e#32, 0x3f7fff08#32),
  (0x3bb5e6bc#32, 0x3f7ffefd#32),
  (0x3bb640b8#32, 0x3f7ffefc#32),
  (0x3bb7a6ef#32, 0x3f7ffef9#32),
  (0x3bbe2879#32, 0x3f7ffee5#32),
  (0x3bc02ab8#32, 0x3f7ffedf#32),
  (0x3bc227a5#32, 0x3f7ffeda#32),
  (0x3bc472e2#32, 0x3f7ffed2#32),
  (0x3bd1af93#32, 0x3f7ffea8#32),
  (0x3bdb3c46#32, 0x3f7ffe88#32),
  (0x3bdf48f6#32, 0x3f7ffe7b#32),
  (0x3be656e0#32, 0x3f7ffe61#32),
  (0x3be7b976#32, 0x3f7ffe5c#32),
  (0x3be846b4#32, 0x3f7ffe5b#32),
  (0x3bf0ee9c#32, 0x3f7ffe3b#32),
  (0x3bf63000#32, 0x3f7ffe26#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 299 0 L0 p0 = true := by decide

theorem cov0 : coverOk 119 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 299 1 L1 p1 = true := by decide

theorem cov1 : coverOk 119 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 299 2 L2 p2 = true := by decide

theorem cov2 : coverOk 119 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 299 3 L3 p3 = true := by decide

theorem cov3 : coverOk 119 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB299
