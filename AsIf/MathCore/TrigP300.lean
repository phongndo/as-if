import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB300

/-! The point checks of the binade `2^(-7)` of `sinf` and `cosf`: 92 sines and 36 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB300
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3c0094b1#32, 0x3c00945b#32),
  (0x3c028874#32, 0x3c028819#32),
  (0x3c037cd3#32, 0x3c037c76#32),
  (0x3c055b32#32, 0x3c055ad2#32),
  (0x3c05d0b7#32, 0x3c05d056#32),
  (0x3c072c86#32, 0x3c072c22#32),
  (0x3c08f1aa#32, 0x3c08f141#32),
  (0x3c0a3dfc#32, 0x3c0a3d90#32),
  (0x3c0aab62#32, 0x3c0aaaf5#32),
  (0x3c0e66fb#32, 0x3c0e6685#32),
  (0x3c0f9aa2#32, 0x3c0f9a29#32),
  (0x3c10000c#32, 0x3c0fff93#32),
  (0x3c112cfe#32, 0x3c112c82#32),
  (0x3c125524#32, 0x3c1254a5#32),
  (0x3c12b6d3#32, 0x3c12b652#32),
  (0x3c1378ae#32, 0x3c13782c#32),
  (0x3c1497c9#32, 0x3c149743#32),
  (0x3c160ffa#32, 0x3c160f70#32),
  (0x3c16c957#32, 0x3c16c8cc#32),
  (0x3c189120#32, 0x3c189090#32),
  (0x3c18eb04#32, 0x3c18ea73#32),
  (0x3c1babba#32, 0x3c1bab21#32),
  (0x3c1e0087#32, 0x3c1dffe7#32),
  (0x3c1e545c#32, 0x3c1e53ba#32),
  (0x3c204438#32, 0x3c204390#32),
  (0x3c21d877#32, 0x3c21d7cb#32),
  (0x3c23b361#32, 0x3c23b2ae#32),
  (0x3c249cda#32, 0x3c249c24#32),
  (0x3c253713#32, 0x3c25365b#32),
  (0x3c2583c4#32, 0x3c25830b#32),
  (0x3c27df8b#32, 0x3c27deca#32),
  (0x3c2873dd#32, 0x3c28731b#32),
  (0x3c29072c#32, 0x3c290667#32),
  (0x3c2abb2f#32, 0x3c2aba65#32),
  (0x3c2b0303#32, 0x3c2b0238#32),
  (0x3c2b4a9b#32, 0x3c2b49ce#32),
  (0x3c2cad1d#32, 0x3c2cac4c#32),
  (0x3c2fe982#32, 0x3c2fe8a4#32),
  (0x3c3139d8#32, 0x3c3138f5#32),
  (0x3c364bc1#32, 0x3c364acb#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3c36c9a1#32, 0x3c36c8a9#32),
  (0x3c37c35e#32, 0x3c37c262#32),
  (0x3c387cf2#32, 0x3c387bf3#32),
  (0x3c397223#32, 0x3c397120#32),
  (0x3c39ebca#32, 0x3c39eac4#32),
  (0x3c3b5510#32, 0x3c3b5404#32),
  (0x3c3bcc49#32, 0x3c3bcb3c#32),
  (0x3c3c07ad#32, 0x3c3c069f#32),
  (0x3c3d2e74#32, 0x3c3d2d60#32),
  (0x3c3efec4#32, 0x3c3efda9#32),
  (0x3c4406cd#32, 0x3c44059a#32),
  (0x3c45ed42#32, 0x3c45ec06#32),
  (0x3c47ff09#32, 0x3c47fdc3#32),
  (0x3c4867af#32, 0x3c486668#32),
  (0x3c4a9fc4#32, 0x3c4a9e71#32),
  (0x3c4c02e4#32, 0x3c4c018b#32),
  (0x3c4c6779#32, 0x3c4c661e#32),
  (0x3c4cfda0#32, 0x3c4cfc42#32),
  (0x3c4e89e3#32, 0x3c4e887c#32),
  (0x3c4faf3b#32, 0x3c4fadcf#32),
  (0x3c50a13c#32, 0x3c509fcb#32),
  (0x3c513164#32, 0x3c512fef#32),
  (0x3c53f6cb#32, 0x3c53f548#32),
  (0x3c5569ad#32, 0x3c556822#32),
  (0x3c5597af#32, 0x3c559622#32),
  (0x3c56aa1e#32, 0x3c56a88c#32),
  (0x3c5eb6e3#32, 0x3c5eb522#32),
  (0x3c5fb373#32, 0x3c5fb1ac#32),
  (0x3c61cf28#32, 0x3c61cd53#32),
  (0x3c62eda4#32, 0x3c62ebc8#32),
  (0x3c633efa#32, 0x3c633d1c#32),
  (0x3c66fdc1#32, 0x3c66fbcb#32),
  (0x3c67e8a6#32, 0x3c67e6ab#32),
  (0x3c683689#32, 0x3c68348c#32),
  (0x3c685d67#32, 0x3c685b68#32),
  (0x3c68d1b3#32, 0x3c68cfb2#32),
  (0x3c69b8f1#32, 0x3c69b6ea#32),
  (0x3c69df4f#32, 0x3c69dd47#32),
  (0x3c6a9e69#32, 0x3c6a9c5c#32),
  (0x3c6e482a#32, 0x3c6e4604#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3c6e6d14#32, 0x3c6e6aed#32),
  (0x3c6fdbca#32, 0x3c6fd998#32),
  (0x3c706d41#32, 0x3c706b0c#32),
  (0x3c72cff1#32, 0x3c72cdab#32),
  (0x3c72f37e#32, 0x3c72f137#32),
  (0x3c7503f2#32, 0x3c75019c#32),
  (0x3c77fb45#32, 0x3c77f8d8#32),
  (0x3c790aef#32, 0x3c79087b#32),
  (0x3c7a9e24#32, 0x3c7a9ba4#32),
  (0x3c7b8706#32, 0x3c7b847f#32),
  (0x3c7d331b#32, 0x3c7d3087#32),
  (0x3c7eb94d#32, 0x3c7eb6ad#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3c03a2df#32, 0x3f7ffde3#32),
  (0x3c06a401#32, 0x3f7ffdca#32),
  (0x3c0958c0#32, 0x3f7ffdb3#32),
  (0x3c107fe6#32, 0x3f7ffd74#32),
  (0x3c16ff4a#32, 0x3f7ffd38#32),
  (0x3c200cf6#32, 0x3f7ffcdf#32),
  (0x3c21f05d#32, 0x3f7ffccc#32),
  (0x3c22d363#32, 0x3f7ffcc4#32),
  (0x3c23831c#32, 0x3f7ffcbd#32),
  (0x3c252ad3#32, 0x3f7ffcab#32),
  (0x3c27f3ff#32, 0x3f7ffc8e#32),
  (0x3c2a2150#32, 0x3f7ffc77#32),
  (0x3c3292b0#32, 0x3f7ffc1c#32),
  (0x3c3471df#32, 0x3f7ffc07#32),
  (0x3c3715ec#32, 0x3f7ffbe9#32),
  (0x3c372c4a#32, 0x3f7ffbe8#32),
  (0x3c396e23#32, 0x3f7ffbcd#32),
  (0x3c3ff59d#32, 0x3f7ffb80#32),
  (0x3c418962#32, 0x3f7ffb6e#32),
  (0x3c432ee1#32, 0x3f7ffb59#32),
  (0x3c4abe15#32, 0x3f7ffafb#32),
  (0x3c531807#32, 0x3f7ffa90#32),
  (0x3c57f6eb#32, 0x3f7ffa4e#32),
  (0x3c60772f#32, 0x3f7ff9da#32),
  (0x3c64126f#32, 0x3f7ff9a6#32),
  (0x3c642464#32, 0x3f7ff9a5#32),
  (0x3c650d55#32, 0x3f7ff998#32),
  (0x3c6554d2#32, 0x3f7ff995#32),
  (0x3c6683ae#32, 0x3f7ff984#32),
  (0x3c6afb9d#32, 0x3f7ff942#32),
  (0x3c6e9081#32, 0x3f7ff90d#32),
  (0x3c6fb3b3#32, 0x3f7ff8fc#32),
  (0x3c7206e9#32, 0x3f7ff8d9#32),
  (0x3c762820#32, 0x3f7ff89a#32),
  (0x3c797326#32, 0x3f7ff867#32),
  (0x3c7db606#32, 0x3f7ff825#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 300 0 L0 p0 = true := by decide

theorem cov0 : coverOk 120 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 300 1 L1 p1 = true := by decide

theorem cov1 : coverOk 120 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 300 2 L2 p2 = true := by decide

theorem cov2 : coverOk 120 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 300 3 L3 p3 = true := by decide

theorem cov3 : coverOk 120 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB300
