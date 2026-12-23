import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB295

/-! The point checks of the binade `2^(-12)` of `sinf` and `cosf`: 136 sines and 38 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB295
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x39e89725#32, 0x39e89725#32),
  (0x39e89726#32, 0x39e89726#32),
  (0x39e89727#32, 0x39e89727#32),
  (0x39e89728#32, 0x39e89728#32),
  (0x39e89729#32, 0x39e89729#32),
  (0x39e8972a#32, 0x39e8972a#32),
  (0x39e8972b#32, 0x39e8972b#32),
  (0x39e8972c#32, 0x39e8972c#32),
  (0x39e8972d#32, 0x39e8972d#32),
  (0x39e8972e#32, 0x39e8972e#32),
  (0x39e8972f#32, 0x39e8972f#32),
  (0x39e89730#32, 0x39e89730#32),
  (0x39e89731#32, 0x39e89731#32),
  (0x39e89732#32, 0x39e89732#32),
  (0x39e89733#32, 0x39e89733#32),
  (0x39e89734#32, 0x39e89734#32),
  (0x39e89735#32, 0x39e89735#32),
  (0x39e89736#32, 0x39e89736#32),
  (0x39e89737#32, 0x39e89737#32),
  (0x39e89738#32, 0x39e89738#32),
  (0x39e89739#32, 0x39e89739#32),
  (0x39e8973a#32, 0x39e8973a#32),
  (0x39e8973b#32, 0x39e8973b#32),
  (0x39e8973c#32, 0x39e8973c#32),
  (0x39e8973d#32, 0x39e8973d#32),
  (0x39e8973e#32, 0x39e8973e#32),
  (0x39e8973f#32, 0x39e8973f#32),
  (0x39e89740#32, 0x39e89740#32),
  (0x39e89741#32, 0x39e89741#32),
  (0x39e89742#32, 0x39e89742#32),
  (0x39e89743#32, 0x39e89743#32),
  (0x39e89744#32, 0x39e89744#32),
  (0x39e89745#32, 0x39e89745#32),
  (0x39e89746#32, 0x39e89746#32),
  (0x39e89747#32, 0x39e89747#32),
  (0x39e89748#32, 0x39e89748#32),
  (0x39e89749#32, 0x39e89749#32),
  (0x39e8974a#32, 0x39e8974a#32),
  (0x39e8974b#32, 0x39e8974b#32),
  (0x39e8974c#32, 0x39e8974c#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x39e8974d#32, 0x39e8974d#32),
  (0x39e8974e#32, 0x39e8974e#32),
  (0x39e8974f#32, 0x39e8974f#32),
  (0x39e89750#32, 0x39e89750#32),
  (0x39e89751#32, 0x39e89751#32),
  (0x39e89752#32, 0x39e89752#32),
  (0x39e89753#32, 0x39e89753#32),
  (0x39e89754#32, 0x39e89754#32),
  (0x39e89755#32, 0x39e89755#32),
  (0x39e89756#32, 0x39e89756#32),
  (0x39e89757#32, 0x39e89757#32),
  (0x39e89758#32, 0x39e89758#32),
  (0x39e89759#32, 0x39e89759#32),
  (0x39e8975a#32, 0x39e8975a#32),
  (0x39e8975b#32, 0x39e8975b#32),
  (0x39e8975c#32, 0x39e8975c#32),
  (0x39e8975d#32, 0x39e8975d#32),
  (0x39e8975e#32, 0x39e8975e#32),
  (0x39e8975f#32, 0x39e8975f#32),
  (0x39e89760#32, 0x39e89760#32),
  (0x39e89761#32, 0x39e89761#32),
  (0x39e89762#32, 0x39e89762#32),
  (0x39e89763#32, 0x39e89763#32),
  (0x39e89764#32, 0x39e89764#32),
  (0x39e89765#32, 0x39e89765#32),
  (0x39e89766#32, 0x39e89766#32),
  (0x39e89767#32, 0x39e89767#32),
  (0x39e89768#32, 0x39e89768#32),
  (0x39e89769#32, 0x39e89768#32),
  (0x39e8976a#32, 0x39e89769#32),
  (0x39e8976b#32, 0x39e8976a#32),
  (0x39e8976c#32, 0x39e8976b#32),
  (0x39e8976d#32, 0x39e8976c#32),
  (0x39e8976e#32, 0x39e8976d#32),
  (0x39e8976f#32, 0x39e8976e#32),
  (0x39e89770#32, 0x39e8976f#32),
  (0x39e89771#32, 0x39e89770#32),
  (0x39e89772#32, 0x39e89771#32),
  (0x39e89773#32, 0x39e89772#32),
  (0x39e89774#32, 0x39e89773#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x39e89775#32, 0x39e89774#32),
  (0x39e89776#32, 0x39e89775#32),
  (0x39e89777#32, 0x39e89776#32),
  (0x39e89778#32, 0x39e89777#32),
  (0x39e89779#32, 0x39e89778#32),
  (0x39e8977a#32, 0x39e89779#32),
  (0x39e8977b#32, 0x39e8977a#32),
  (0x39e8977c#32, 0x39e8977b#32),
  (0x39e8977d#32, 0x39e8977c#32),
  (0x39e8977e#32, 0x39e8977d#32),
  (0x39e8977f#32, 0x39e8977e#32),
  (0x39e89780#32, 0x39e8977f#32),
  (0x39e89781#32, 0x39e89780#32),
  (0x39e89782#32, 0x39e89781#32),
  (0x39e89783#32, 0x39e89782#32),
  (0x39e89784#32, 0x39e89783#32),
  (0x39e89785#32, 0x39e89784#32),
  (0x39e89786#32, 0x39e89785#32),
  (0x39e89787#32, 0x39e89786#32),
  (0x39e89788#32, 0x39e89787#32),
  (0x39e89789#32, 0x39e89788#32),
  (0x39e8978a#32, 0x39e89789#32),
  (0x39e8978b#32, 0x39e8978a#32),
  (0x39e8978c#32, 0x39e8978b#32),
  (0x39e8978d#32, 0x39e8978c#32),
  (0x39e8978e#32, 0x39e8978d#32),
  (0x39e8978f#32, 0x39e8978e#32),
  (0x39e89790#32, 0x39e8978f#32),
  (0x39e89791#32, 0x39e89790#32),
  (0x39e89792#32, 0x39e89791#32),
  (0x39e89793#32, 0x39e89792#32),
  (0x39e89794#32, 0x39e89793#32),
  (0x39e89795#32, 0x39e89794#32),
  (0x39e89796#32, 0x39e89795#32),
  (0x39e89797#32, 0x39e89796#32),
  (0x39e89798#32, 0x39e89797#32),
  (0x39e89799#32, 0x39e89798#32),
  (0x39e8979a#32, 0x39e89799#32),
  (0x39e8979b#32, 0x39e8979a#32),
  (0x39e8979c#32, 0x39e8979b#32)]

def sinB3 : List (BitVec 32 × BitVec 32) := [(0x39e8979d#32, 0x39e8979c#32),
  (0x39e8979e#32, 0x39e8979d#32),
  (0x39e8979f#32, 0x39e8979e#32),
  (0x39e897a0#32, 0x39e8979f#32),
  (0x39e897a1#32, 0x39e897a0#32),
  (0x39e897a2#32, 0x39e897a1#32),
  (0x39e897a3#32, 0x39e897a2#32),
  (0x39e897a4#32, 0x39e897a3#32),
  (0x39e897a5#32, 0x39e897a4#32),
  (0x39e897a6#32, 0x39e897a5#32),
  (0x39e897a7#32, 0x39e897a6#32),
  (0x39e897a8#32, 0x39e897a7#32),
  (0x39e897a9#32, 0x39e897a8#32),
  (0x39e897aa#32, 0x39e897a9#32),
  (0x39e897ab#32, 0x39e897aa#32),
  (0x39e897ac#32, 0x39e897ab#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2 ++ sinB3

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk3 : sinB3.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, sinOk3, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x39800000#32, 0x3f800000#32),
  (0x39800001#32, 0x3f7fffff#32),
  (0x39800002#32, 0x3f7fffff#32),
  (0x39800003#32, 0x3f7fffff#32),
  (0x39800004#32, 0x3f7fffff#32),
  (0x39800005#32, 0x3f7fffff#32),
  (0x39800006#32, 0x3f7fffff#32),
  (0x39800007#32, 0x3f7fffff#32),
  (0x39800008#32, 0x3f7fffff#32),
  (0x39800009#32, 0x3f7fffff#32),
  (0x3980000a#32, 0x3f7fffff#32),
  (0x3980000b#32, 0x3f7fffff#32),
  (0x3980000c#32, 0x3f7fffff#32),
  (0x3980000d#32, 0x3f7fffff#32),
  (0x3980000e#32, 0x3f7fffff#32),
  (0x3980000f#32, 0x3f7fffff#32),
  (0x39800010#32, 0x3f7fffff#32),
  (0x39800011#32, 0x3f7fffff#32),
  (0x39ddb3ce#32, 0x3f7fffff#32),
  (0x39ddb3cf#32, 0x3f7fffff#32),
  (0x39ddb3d0#32, 0x3f7fffff#32),
  (0x39ddb3d1#32, 0x3f7fffff#32),
  (0x39ddb3d2#32, 0x3f7fffff#32),
  (0x39ddb3d3#32, 0x3f7fffff#32),
  (0x39ddb3d4#32, 0x3f7fffff#32),
  (0x39ddb3d5#32, 0x3f7fffff#32),
  (0x39ddb3d6#32, 0x3f7fffff#32),
  (0x39ddb3d7#32, 0x3f7fffff#32),
  (0x39ddb3d8#32, 0x3f7ffffe#32),
  (0x39ddb3d9#32, 0x3f7ffffe#32),
  (0x39ddb3da#32, 0x3f7ffffe#32),
  (0x39ddb3db#32, 0x3f7ffffe#32),
  (0x39ddb3dc#32, 0x3f7ffffe#32),
  (0x39ddb3dd#32, 0x3f7ffffe#32),
  (0x39ddb3de#32, 0x3f7ffffe#32),
  (0x39ddb3df#32, 0x3f7ffffe#32),
  (0x39ddb3e0#32, 0x3f7ffffe#32),
  (0x39ddb3e1#32, 0x3f7ffffe#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 295 0 L0 p0 = true := by decide

theorem cov0 : coverOk 115 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 295 1 L1 p1 = true := by decide

theorem cov1 : coverOk 115 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 295 2 L2 p2 = true := by decide

theorem cov2 : coverOk 115 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 295 3 L3 p3 = true := by decide

theorem cov3 : coverOk 115 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB295
