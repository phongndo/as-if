import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB298

/-! The point checks of the binade `2^(-9)` of `sinf` and `cosf`: 108 sines and 40 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB298
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3b0151d4#32, 0x3b0151cf#32),
  (0x3b0151d5#32, 0x3b0151d0#32),
  (0x3b0151d6#32, 0x3b0151d1#32),
  (0x3b0151d7#32, 0x3b0151d2#32),
  (0x3b0151d8#32, 0x3b0151d2#32),
  (0x3b0151d9#32, 0x3b0151d3#32),
  (0x3b0151da#32, 0x3b0151d4#32),
  (0x3b08b99d#32, 0x3b08b997#32),
  (0x3b08b99e#32, 0x3b08b998#32),
  (0x3b08b99f#32, 0x3b08b999#32),
  (0x3b08b9a0#32, 0x3b08b999#32),
  (0x3b08b9a1#32, 0x3b08b99a#32),
  (0x3b08b9a2#32, 0x3b08b99b#32),
  (0x3b0f67aa#32, 0x3b0f67a3#32),
  (0x3b0f67ab#32, 0x3b0f67a4#32),
  (0x3b0f67ac#32, 0x3b0f67a4#32),
  (0x3b0f67ad#32, 0x3b0f67a5#32),
  (0x3b0f67ae#32, 0x3b0f67a6#32),
  (0x3b1583b6#32, 0x3b1583ae#32),
  (0x3b1583b7#32, 0x3b1583af#32),
  (0x3b1583b8#32, 0x3b1583b0#32),
  (0x3b1583b9#32, 0x3b1583b0#32),
  (0x3b1583ba#32, 0x3b1583b1#32),
  (0x3b1b296e#32, 0x3b1b2965#32),
  (0x3b1b296f#32, 0x3b1b2966#32),
  (0x3b1b2970#32, 0x3b1b2966#32),
  (0x3b1b2971#32, 0x3b1b2967#32),
  (0x3b206cef#32, 0x3b206ce5#32),
  (0x3b206cf0#32, 0x3b206ce6#32),
  (0x3b206cf1#32, 0x3b206ce6#32),
  (0x3b206cf2#32, 0x3b206ce7#32),
  (0x3b255d62#32, 0x3b255d57#32),
  (0x3b255d63#32, 0x3b255d58#32),
  (0x3b255d64#32, 0x3b255d58#32),
  (0x3b255d65#32, 0x3b255d59#32),
  (0x3b2a067f#32, 0x3b2a0673#32),
  (0x3b2a0680#32, 0x3b2a0673#32),
  (0x3b2a0681#32, 0x3b2a0674#32),
  (0x3b2e718e#32, 0x3b2e7181#32),
  (0x3b2e718f#32, 0x3b2e7182#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3b2e7190#32, 0x3b2e7182#32),
  (0x3b2e7191#32, 0x3b2e7183#32),
  (0x3b32a60e#32, 0x3b32a600#32),
  (0x3b32a60f#32, 0x3b32a601#32),
  (0x3b32a610#32, 0x3b32a601#32),
  (0x3b36aa21#32, 0x3b36aa12#32),
  (0x3b36aa22#32, 0x3b36aa13#32),
  (0x3b36aa23#32, 0x3b36aa13#32),
  (0x3b3a82e2#32, 0x3b3a82d2#32),
  (0x3b3a82e3#32, 0x3b3a82d3#32),
  (0x3b3a82e4#32, 0x3b3a82d3#32),
  (0x3b3e349d#32, 0x3b3e348c#32),
  (0x3b3e349e#32, 0x3b3e348c#32),
  (0x3b3e349f#32, 0x3b3e348d#32),
  (0x3b41c2f7#32, 0x3b41c2e5#32),
  (0x3b41c2f8#32, 0x3b41c2e5#32),
  (0x3b41c2f9#32, 0x3b41c2e6#32),
  (0x3b453113#32, 0x3b453100#32),
  (0x3b453114#32, 0x3b453101#32),
  (0x3b453115#32, 0x3b453101#32),
  (0x3b4881a8#32, 0x3b488194#32),
  (0x3b4881a9#32, 0x3b488194#32),
  (0x3b4881aa#32, 0x3b488195#32),
  (0x3b4bb712#32, 0x3b4bb6fd#32),
  (0x3b4bb713#32, 0x3b4bb6fd#32),
  (0x3b4bb714#32, 0x3b4bb6fe#32),
  (0x3b4ed365#32, 0x3b4ed34f#32),
  (0x3b4ed366#32, 0x3b4ed34f#32),
  (0x3b51d875#32, 0x3b51d85e#32),
  (0x3b51d876#32, 0x3b51d85e#32),
  (0x3b54c7e4#32, 0x3b54c7cc#32),
  (0x3b54c7e5#32, 0x3b54c7cc#32),
  (0x3b57a325#32, 0x3b57a30c#32),
  (0x3b57a326#32, 0x3b57a30c#32),
  (0x3b5a6b85#32, 0x3b5a6b6b#32),
  (0x3b5a6b86#32, 0x3b5a6b6c#32),
  (0x3b5a6b87#32, 0x3b5a6b6c#32),
  (0x3b5d2232#32, 0x3b5d2217#32),
  (0x3b5d2233#32, 0x3b5d2217#32),
  (0x3b5fc83a#32, 0x3b5fc81e#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3b5fc83b#32, 0x3b5fc81e#32),
  (0x3b625e94#32, 0x3b625e77#32),
  (0x3b625e95#32, 0x3b625e77#32),
  (0x3b64e620#32, 0x3b64e602#32),
  (0x3b64e621#32, 0x3b64e602#32),
  (0x3b675fab#32, 0x3b675f8c#32),
  (0x3b675fac#32, 0x3b675f8c#32),
  (0x3b69cbf0#32, 0x3b69cbd0#32),
  (0x3b69cbf1#32, 0x3b69cbd0#32),
  (0x3b6c2b9d#32, 0x3b6c2b7c#32),
  (0x3b6c2b9e#32, 0x3b6c2b7c#32),
  (0x3b6e7f51#32, 0x3b6e7f2f#32),
  (0x3b70c79d#32, 0x3b70c77a#32),
  (0x3b70c79e#32, 0x3b70c77a#32),
  (0x3b730509#32, 0x3b7304e5#32),
  (0x3b73050a#32, 0x3b7304e5#32),
  (0x3b753815#32, 0x3b7537f0#32),
  (0x3b753816#32, 0x3b7537f0#32),
  (0x3b776134#32, 0x3b77610e#32),
  (0x3b776135#32, 0x3b77610e#32),
  (0x3b7980d4#32, 0x3b7980ad#32),
  (0x3b7980d5#32, 0x3b7980ad#32),
  (0x3b7b975b#32, 0x3b7b9733#32),
  (0x3b7b975c#32, 0x3b7b9733#32),
  (0x3b7da527#32, 0x3b7da4fe#32),
  (0x3b7da528#32, 0x3b7da4fe#32),
  (0x3b7faa92#32, 0x3b7faa68#32),
  (0x3b7faa93#32, 0x3b7faa68#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3b02f736#32, 0x3f7fffde#32),
  (0x3b04e7f0#32, 0x3f7fffdd#32),
  (0x3b06d184#32, 0x3f7fffdc#32),
  (0x3b08b43f#32, 0x3f7fffdb#32),
  (0x3b0a9068#32, 0x3f7fffdb#32),
  (0x3b0c6643#32, 0x3f7fffd9#32),
  (0x3b0e360d#32, 0x3f7fffd9#32),
  (0x3b100002#32, 0x3f7fffd7#32),
  (0x3b11c458#32, 0x3f7fffd6#32),
  (0x3b138343#32, 0x3f7fffd6#32),
  (0x3b153cf4#32, 0x3f7fffd4#32),
  (0x3b18a15c#32, 0x3f7fffd2#32),
  (0x3b1a4c67#32, 0x3f7fffd2#32),
  (0x3b1bf2e1#32, 0x3f7fffd1#32),
  (0x3b1f32b2#32, 0x3f7fffcf#32),
  (0x3b20cc4d#32, 0x3f7fffce#32),
  (0x3b2261df#32, 0x3f7fffcc#32),
  (0x3b270b82#32, 0x3f7fffc9#32),
  (0x3b2a1517#32, 0x3f7fffc7#32),
  (0x3b2b94b8#32, 0x3f7fffc7#32),
  (0x3b2d1107#32, 0x3f7fffc5#32),
  (0x3b2e8a19#32, 0x3f7fffc5#32),
  (0x3b3172da#32, 0x3f7fffc2#32),
  (0x3b344f97#32, 0x3f7fffc1#32),
  (0x3b35b9a2#32, 0x3f7fffbf#32),
  (0x3b3ca325#32, 0x3f7fffba#32),
  (0x3b41fd61#32, 0x3f7fffb6#32),
  (0x3b4732cf#32, 0x3f7fffb2#32),
  (0x3b4d8618#32, 0x3f7fffae#32),
  (0x3b4ec402#32, 0x3f7fffac#32),
  (0x3b52727e#32, 0x3f7fffa9#32),
  (0x3b5610c5#32, 0x3f7fffa6#32),
  (0x3b599fa6#32, 0x3f7fffa4#32),
  (0x3b5f6d8e#32, 0x3f7fff9f#32),
  (0x3b61b538#32, 0x3f7fff9d#32),
  (0x3b62d6da#32, 0x3f7fff9b#32),
  (0x3b63f70c#32, 0x3f7fff9a#32),
  (0x3b69832f#32, 0x3f7fff95#32),
  (0x3b754687#32, 0x3f7fff8b#32),
  (0x3b796a5c#32, 0x3f7fff87#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 298 0 L0 p0 = true := by decide

theorem cov0 : coverOk 118 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 298 1 L1 p1 = true := by decide

theorem cov1 : coverOk 118 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 298 2 L2 p2 = true := by decide

theorem cov2 : coverOk 118 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 298 3 L3 p3 = true := by decide

theorem cov3 : coverOk 118 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB298
