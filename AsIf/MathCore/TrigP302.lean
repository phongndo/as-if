import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB302

/-! The point checks of the binade `2^(-5)` of `sinf` and `cosf`: 113 sines and 30 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB302
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3d0650ea#32, 0x3d064ac0#32),
  (0x3d06af1d#32, 0x3d06a8e6#32),
  (0x3d06d335#32, 0x3d06ccf9#32),
  (0x3d075bae#32, 0x3d075560#32),
  (0x3d07e316#32, 0x3d07dcb4#32),
  (0x3d08a1b6#32, 0x3d089b3a#32),
  (0x3d0aa89c#32, 0x3d0aa1d5#32),
  (0x3d0c7f98#32, 0x3d0c788b#32),
  (0x3d0c9a23#32, 0x3d0c9312#32),
  (0x3d0cb4a4#32, 0x3d0cad8e#32),
  (0x3d0f388d#32, 0x3d0f3114#32),
  (0x3d0f653b#32, 0x3d0f5dbc#32),
  (0x3d0f8514#32, 0x3d0f7d8f#32),
  (0x3d0fcaf3#32, 0x3d0fc363#32),
  (0x3d0ff0f3#32, 0x3d0fe95d#32),
  (0x3d107556#32, 0x3d106dab#32),
  (0x3d112464#32, 0x3d111c9d#32),
  (0x3d11e44c#32, 0x3d11dc66#32),
  (0x3d13523a#32, 0x3d134a19#32),
  (0x3d14068f#32, 0x3d13fe4f#32),
  (0x3d152392#32, 0x3d151b22#32),
  (0x3d15b658#32, 0x3d15adcf#32),
  (0x3d173ffc#32, 0x3d173730#32),
  (0x3d182f2c#32, 0x3d182635#32),
  (0x3d193766#32, 0x3d192e40#32),
  (0x3d197a4b#32, 0x3d19711a#32),
  (0x3d1abfed#32, 0x3d1ab681#32),
  (0x3d1b6378#32, 0x3d1b59ed#32),
  (0x3d1f8a13#32, 0x3d1f7fbf#32),
  (0x3d20ea65#32, 0x3d20dfcd#32),
  (0x3d23d432#32, 0x3d23c904#32),
  (0x3d24615c#32, 0x3d245610#32),
  (0x3d253f5a#32, 0x3d2533e1#32),
  (0x3d25a3ed#32, 0x3d25985e#32),
  (0x3d25a8b4#32, 0x3d259d25#32),
  (0x3d272cd7#32, 0x3d2720f6#32),
  (0x3d2748f7#32, 0x3d273d10#32),
  (0x3d292620#32, 0x3d2919d1#32),
  (0x3d2a1314#32, 0x3d2a0692#32),
  (0x3d2a29ba#32, 0x3d2a1d32#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3d2a8898#32, 0x3d2a7bfc#32),
  (0x3d2af8ff#32, 0x3d2aec4a#32),
  (0x3d2ce53a#32, 0x3d2cd815#32),
  (0x3d2e2765#32, 0x3d2e19f6#32),
  (0x3d2f4b64#32, 0x3d2f3db2#32),
  (0x3d30aaba#32, 0x3d309cb4#32),
  (0x3d33492b#32, 0x3d333a83#32),
  (0x3d335d8d#32, 0x3d334ee1#32),
  (0x3d34fd79#32, 0x3d34ee66#32),
  (0x3d3c9796#32, 0x3d3c8688#32),
  (0x3d3d85fd#32, 0x3d3d74ad#32),
  (0x3d3f17c6#32, 0x3d3f0607#32),
  (0x3d3f3810#32, 0x3d3f2649#32),
  (0x3d3fc37e#32, 0x3d3fb18f#32),
  (0x3d3fca9f#32, 0x3d3fb8af#32),
  (0x3d4113db#32, 0x3d41018d#32),
  (0x3d4121eb#32, 0x3d410f9a#32),
  (0x3d41db7f#32, 0x3d41c8f9#32),
  (0x3d43997b#32, 0x3d438674#32),
  (0x3d44992a#32, 0x3d4485d7#32),
  (0x3d4534b5#32, 0x3d452134#32),
  (0x3d47a9f2#32, 0x3d4795b5#32),
  (0x3d4a066e#32, 0x3d49f177#32),
  (0x3d4a99c4#32, 0x3d4a849f#32),
  (0x3d4b9e5a#32, 0x3d4b88e2#32),
  (0x3d4d3954#32, 0x3d4d235a#32),
  (0x3d4e0c26#32, 0x3d4df5e8#32),
  (0x3d5083c2#32, 0x3d506cb5#32),
  (0x3d5185d3#32, 0x3d516e6f#32),
  (0x3d529d16#32, 0x3d528555#32),
  (0x3d536551#32, 0x3d534d4c#32),
  (0x3d54c318#32, 0x3d54aa9a#32),
  (0x3d5502bc#32, 0x3d54ea29#32),
  (0x3d553c76#32, 0x3d5523ce#32),
  (0x3d55451c#32, 0x3d552c72#32),
  (0x3d55fcf6#32, 0x3d55e40c#32),
  (0x3d568332#32, 0x3d566a18#32),
  (0x3d56de37#32, 0x3d56c4fd#32),
  (0x3d571148#32, 0x3d56f7fd#32),
  (0x3d59c4a9#32, 0x3d59aa66#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3d5a7249#32, 0x3d5a57c7#32),
  (0x3d5b2c7d#32, 0x3d5b11b8#32),
  (0x3d5c9fed#32, 0x3d5c849f#32),
  (0x3d5d93f9#32, 0x3d5d7850#32),
  (0x3d5ecd56#32, 0x3d5eb137#32),
  (0x3d607dd3#32, 0x3d60610f#32),
  (0x3d622f97#32, 0x3d62122b#32),
  (0x3d6246a5#32, 0x3d62292f#32),
  (0x3d63e001#32, 0x3d63c1ea#32),
  (0x3d6555cd#32, 0x3d653721#32),
  (0x3d659191#32, 0x3d6572cd#32),
  (0x3d66a6e1#32, 0x3d6687ae#32),
  (0x3d6737ec#32, 0x3d67187d#32),
  (0x3d676dd3#32, 0x3d674e4e#32),
  (0x3d688d47#32, 0x3d686d4d#32),
  (0x3d6903d5#32, 0x3d68e3a9#32),
  (0x3d6b2c7d#32, 0x3d6b0b6a#32),
  (0x3d6b6554#32, 0x3d6b4429#32),
  (0x3d6b7128#32, 0x3d6b4ff9#32),
  (0x3d6b9bb3#32, 0x3d6b7a71#32),
  (0x3d6da5db#32, 0x3d6d83bb#32),
  (0x3d6f4298#32, 0x3d6f1fc4#32),
  (0x3d70a14a#32, 0x3d707ddc#32),
  (0x3d72073b#32, 0x3d71e32e#32),
  (0x3d730320#32, 0x3d72dea2#32),
  (0x3d74df07#32, 0x3d74b9b1#32),
  (0x3d75a9b9#32, 0x3d758406#32),
  (0x3d76092b#32, 0x3d75e34c#32),
  (0x3d78bf41#32, 0x3d78981f#32),
  (0x3d7a9cad#32, 0x3d7a74a7#32),
  (0x3d7cfca5#32, 0x3d7cd379#32),
  (0x3d7e9be3#32, 0x3d7e71eb#32),
  (0x3d7fe5ea#32, 0x3d7fbb4f#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3d05ccf2#32, 0x3f7fdd0a#32),
  (0x3d0bbd19#32, 0x3f7fd9de#32),
  (0x3d0df7e7#32, 0x3f7fd8a3#32),
  (0x3d0f073b#32, 0x3f7fd80d#32),
  (0x3d1bb605#32, 0x3f7fd0a6#32),
  (0x3d1e082e#32, 0x3f7fcf3b#32),
  (0x3d1fe02f#32, 0x3f7fce16#32),
  (0x3d2302c1#32, 0x3f7fcc1b#32),
  (0x3d23b894#32, 0x3f7fcba8#32),
  (0x3d24dc0b#32, 0x3f7fcaec#32),
  (0x3d2a025f#32, 0x3f7fc78f#32),
  (0x3d2c89c2#32, 0x3f7fc5dd#32),
  (0x3d31d1ee#32, 0x3f7fc241#32),
  (0x3d327b8c#32, 0x3f7fc1cb#32),
  (0x3d3eec4b#32, 0x3f7fb8d2#32),
  (0x3d43ef3a#32, 0x3f7fb509#32),
  (0x3d4601b4#32, 0x3f7fb370#32),
  (0x3d4c84a8#32, 0x3f7fae52#32),
  (0x3d4ee92e#32, 0x3f7fac66#32),
  (0x3d556ea5#32, 0x3f7fa70d#32),
  (0x3d58a0ea#32, 0x3f7fa45e#32),
  (0x3d596602#32, 0x3f7fa3b6#32),
  (0x3d598f3a#32, 0x3f7fa393#32),
  (0x3d5e6981#32, 0x3f7f9f68#32),
  (0x3d63e0c6#32, 0x3f7f9a9b#32),
  (0x3d64403c#32, 0x3f7f9a45#32),
  (0x3d6aa2d1#32, 0x3f7f9480#32),
  (0x3d6c3561#32, 0x3f7f930e#32),
  (0x3d7d9bea#32, 0x3f7f826b#32),
  (0x3d7f25a9#32, 0x3f7f80e4#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 302 0 L0 p0 = true := by decide

theorem cov0 : coverOk 122 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 302 1 L1 p1 = true := by decide

theorem cov1 : coverOk 122 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 302 2 L2 p2 = true := by decide

theorem cov2 : coverOk 122 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 302 3 L3 p3 = true := by decide

theorem cov3 : coverOk 122 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB302
