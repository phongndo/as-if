import AsIf.MathCore.SinfSmall
import AsIf.MathCore.TrigB301

/-! The point checks of the binade `2^(-6)` of `sinf` and `cosf`: 169 sines and 37 cosines, the inputs below `π/4` that the sweep leaves out. -/

namespace AsIf.Trig.TrigB301
open AsIf.Trig AsIf.Sinf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def sinB0 : List (BitVec 32 × BitVec 32) := [(0x3c806528#32, 0x3c8063cf#32),
  (0x3c8084ee#32, 0x3c808394#32),
  (0x3c80e3e2#32, 0x3c80e286#32),
  (0x3c8122e2#32, 0x3c812184#32),
  (0x3c81424b#32, 0x3c8140ec#32),
  (0x3c8297f0#32, 0x3c829685#32),
  (0x3c831275#32, 0x3c831106#32),
  (0x3c834f62#32, 0x3c834df1#32),
  (0x3c83aa5c#32, 0x3c83a8e8#32),
  (0x3c83e6bd#32, 0x3c83e548#32),
  (0x3c8422e7#32, 0x3c842170#32),
  (0x3c856a0b#32, 0x3c856888#32),
  (0x3c85c22f#32, 0x3c85c0a9#32),
  (0x3c87018c#32, 0x3c86fffc#32),
  (0x3c87e628#32, 0x3c87e490#32),
  (0x3c89f964#32, 0x3c89f7b9#32),
  (0x3c8aef8b#32, 0x3c8aedd7#32),
  (0x3c8b0aaf#32, 0x3c8b08fa#32),
  (0x3c8c17d8#32, 0x3c8c1618#32),
  (0x3c8c67cf#32, 0x3c8c660c#32),
  (0x3c8d06ae#32, 0x3c8d04e6#32),
  (0x3c8d5598#32, 0x3c8d53cd#32),
  (0x3c8e8ddc#32, 0x3c8e8c04#32),
  (0x3c8ec163#32, 0x3c8ebf89#32),
  (0x3c8f0e68#32, 0x3c8f0c8c#32),
  (0x3c8f2802#32, 0x3c8f2624#32),
  (0x3c923087#32, 0x3c922e8b#32),
  (0x3c932444#32, 0x3c93223d#32),
  (0x3c93cd06#32, 0x3c93caf8#32),
  (0x3c945c7c#32, 0x3c945a68#32),
  (0x3c957833#32, 0x3c957613#32),
  (0x3c96047e#32, 0x3c960259#32),
  (0x3c9678a0#32, 0x3c967676#32),
  (0x3c96a6e2#32, 0x3c96a4b6#32),
  (0x3c97fe55#32, 0x3c97fc1a#32),
  (0x3c993981#32, 0x3c993738#32),
  (0x3c99661e#32, 0x3c9963d2#32),
  (0x3c9992a1#32, 0x3c999054#32),
  (0x3c99eb5a#32, 0x3c99e909#32),
  (0x3c9b1ec7#32, 0x3c9b1c68#32)]

def sinB1 : List (BitVec 32 × BitVec 32) := [(0x3c9b4a4f#32, 0x3c9b47ee#32),
  (0x3c9ba116#32, 0x3c9b9eb1#32),
  (0x3c9be1ec#32, 0x3c9bdf84#32),
  (0x3c9d6296#32, 0x3c9d601b#32),
  (0x3c9d8ce0#32, 0x3c9d8a64#32),
  (0x3c9f43a8#32, 0x3c9f4117#32),
  (0x3c9f5851#32, 0x3c9f55be#32),
  (0x3ca01152#32, 0x3ca00eb6#32),
  (0x3ca025c6#32, 0x3ca0232a#32),
  (0x3ca08bbc#32, 0x3ca0891a#32),
  (0x3ca16a49#32, 0x3ca1679c#32),
  (0x3ca17e66#32, 0x3ca17bb8#32),
  (0x3ca1927e#32, 0x3ca18fcf#32),
  (0x3ca1a691#32, 0x3ca1a3e1#32),
  (0x3ca1ba9f#32, 0x3ca1b7ef#32),
  (0x3ca2821c#32, 0x3ca27f62#32),
  (0x3ca30c9f#32, 0x3ca309de#32),
  (0x3ca4593c#32, 0x3ca45669#32),
  (0x3ca50737#32, 0x3ca5045b#32),
  (0x3ca87d54#32, 0x3ca87a49#32),
  (0x3ca88fca#32, 0x3ca88cbe#32),
  (0x3ca9eb96#32, 0x3ca9e877#32),
  (0x3caa341a#32, 0x3caa30f7#32),
  (0x3cab65a2#32, 0x3cab626e#32),
  (0x3cac815b#32, 0x3cac7e18#32),
  (0x3cad76a8#32, 0x3cad7357#32),
  (0x3cae12ee#32, 0x3cae0f94#32),
  (0x3caf9d65#32, 0x3caf99f3#32),
  (0x3cb0bc91#32, 0x3cb0b90e#32),
  (0x3cb35243#32, 0x3cb34e98#32),
  (0x3cb38320#32, 0x3cb37f72#32),
  (0x3cb49613#32, 0x3cb49255#32),
  (0x3cb50658#32, 0x3cb50293#32),
  (0x3cb77db1#32, 0x3cb779c4#32),
  (0x3cb7daf1#32, 0x3cb7d6fd#32),
  (0x3cbb2fff#32, 0x3cbb2bd4#32),
  (0x3cbbf1bd#32, 0x3cbbed84#32),
  (0x3cbc596b#32, 0x3cbc552b#32),
  (0x3cc09556#32, 0x3cc090cc#32),
  (0x3cc0a378#32, 0x3cc09eed#32)]

def sinB2 : List (BitVec 32 × BitVec 32) := [(0x3cc20230#32, 0x3cc1fd8b#32),
  (0x3cc2101d#32, 0x3cc20b78#32),
  (0x3cc28d19#32, 0x3cc2886b#32),
  (0x3cc3a09e#32, 0x3cc39bdc#32),
  (0x3cc5a3e9#32, 0x3cc59f00#32),
  (0x3cc70bc2#32, 0x3cc706bf#32),
  (0x3cc718fd#32, 0x3cc713f8#32),
  (0x3cc7683a#32, 0x3cc76330#32),
  (0x3cc7dea0#32, 0x3cc7d98c#32),
  (0x3cc82d41#32, 0x3cc82827#32),
  (0x3cc888af#32, 0x3cc8838e#32),
  (0x3cc97f39#32, 0x3cc97a05#32),
  (0x3cc9bfb6#32, 0x3cc9ba7e#32),
  (0x3cca4035#32, 0x3cca3af3#32),
  (0x3ccb4bfe#32, 0x3ccb46a7#32),
  (0x3ccb7eb0#32, 0x3ccb7955#32),
  (0x3ccba4a5#32, 0x3ccb9f46#32),
  (0x3ccbfcff#32, 0x3ccbf79a#32),
  (0x3ccc3bec#32, 0x3ccc3682#32),
  (0x3cccc5d4#32, 0x3cccc05f#32),
  (0x3cccded3#32, 0x3cccd95b#32),
  (0x3ccecdd2#32, 0x3ccec833#32),
  (0x3ccee654#32, 0x3ccee0b3#32),
  (0x3ccf9d6b#32, 0x3ccf97bb#32),
  (0x3cd56462#32, 0x3cd55e35#32),
  (0x3cd6b047#32, 0x3cd6a9fc#32),
  (0x3cd77c48#32, 0x3cd775eb#32),
  (0x3cd819ea#32, 0x3cd8137f#32),
  (0x3cd8a051#32, 0x3cd899db#32),
  (0x3cd8ee6b#32, 0x3cd8e7ee#32),
  (0x3cd968b5#32, 0x3cd9622d#32),
  (0x3cd9950b#32, 0x3cd98e7e#32),
  (0x3cda7ca8#32, 0x3cda7606#32),
  (0x3cdb625e#32, 0x3cdb5ba7#32),
  (0x3cdbefa2#32, 0x3cdbe8de#32),
  (0x3cdc25c7#32, 0x3cdc1eff#32),
  (0x3cdc3b68#32, 0x3cdc349d#32),
  (0x3cdc86fa#32, 0x3cdc8028#32),
  (0x3cdd32f4#32, 0x3cdd2c12#32),
  (0x3cdd732d#32, 0x3cdd6c46#32)]

def sinB3 : List (BitVec 32 × BitVec 32) := [(0x3cdd9de9#32, 0x3cdd96fe#32),
  (0x3cddfdd4#32, 0x3cddf6df#32),
  (0x3cdf111f#32, 0x3cdf0a10#32),
  (0x3ce021c9#32, 0x3ce01aa1#32),
  (0x3ce036a7#32, 0x3ce02f7c#32),
  (0x3ce21cb9#32, 0x3ce2155f#32),
  (0x3ce245b7#32, 0x3ce23e5a#32),
  (0x3ce40eef#32, 0x3ce40764#32),
  (0x3ce58b87#32, 0x3ce583d7#32),
  (0x3ce5957a#32, 0x3ce58dc9#32),
  (0x3ce60c9b#32, 0x3ce604dd#32),
  (0x3ce62a50#32, 0x3ce6228f#32),
  (0x3ce665a3#32, 0x3ce65ddd#32),
  (0x3ce6b48d#32, 0x3ce6acbe#32),
  (0x3ce862db#32, 0x3ce85ae1#32),
  (0x3ce8f423#32, 0x3ce8ec1a#32),
  (0x3cee7256#32, 0x3cee69b7#32),
  (0x3cf1274d#32, 0x3cf11e63#32),
  (0x3cf14b58#32, 0x3cf1426a#32),
  (0x3cf26143#32, 0x3cf25835#32),
  (0x3cf296c4#32, 0x3cf28db0#32),
  (0x3cf2ddf6#32, 0x3cf2d4db#32),
  (0x3cf2efbc#32, 0x3cf2e69e#32),
  (0x3cf2f89e#32, 0x3cf2ef80#32),
  (0x3cf336ba#32, 0x3cf32d95#32),
  (0x3cf3bb67#32, 0x3cf3b233#32),
  (0x3cf3deb0#32, 0x3cf3d577#32),
  (0x3cf4eece#32, 0x3cf4e576#32),
  (0x3cf54ecc#32, 0x3cf5456a#32),
  (0x3cf568ed#32, 0x3cf55f87#32),
  (0x3cf58bbb#32, 0x3cf58251#32),
  (0x3cf65bc1#32, 0x3cf6523f#32),
  (0x3cf66d07#32, 0x3cf66383#32),
  (0x3cf72a6a#32, 0x3cf720d1#32),
  (0x3cf819d3#32, 0x3cf8101d#32),
  (0x3cf890db#32, 0x3cf88717#32),
  (0x3cf9eae9#32, 0x3cf9e0fc#32),
  (0x3cf9fbb2#32, 0x3cf9f1c3#32),
  (0x3cfa925e#32, 0x3cfa885e#32),
  (0x3cfab3c1#32, 0x3cfaa9bd#32)]

def sinB4 : List (BitVec 32 × BitVec 32) := [(0x3cfb8bed#32, 0x3cfb81cf#32),
  (0x3cfbdeaf#32, 0x3cfbd487#32),
  (0x3cfc3979#32, 0x3cfc2f45#32),
  (0x3cfcd5b1#32, 0x3cfccb6a#32),
  (0x3cfd06de#32, 0x3cfcfc92#32),
  (0x3cfdcad4#32, 0x3cfdc070#32),
  (0x3cfe54ec#32, 0x3cfe4a77#32),
  (0x3cff8f88#32, 0x3cff84ec#32),
  (0x3cffdfb7#32, 0x3cffd510#32)]

def sinPts : List (BitVec 32 × BitVec 32) := sinB0 ++ sinB1 ++ sinB2 ++ sinB3 ++ sinB4

theorem sinOk0 : sinB0.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk1 : sinB1.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk2 : sinB2.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk3 : sinB3.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinOk4 : sinB4.all (fun q => smallPoint false q.1 q.2) = true := by
  decide +kernel

theorem sinAll : sinPts.all (fun q => smallPoint false q.1 q.2) = true := by simp only [sinPts, List.all_append, sinOk0, sinOk1, sinOk2, sinOk3, sinOk4, Bool.and_self]

def cosB0 : List (BitVec 32 × BitVec 32) := [(0x3c832a59#32, 0x3f7ff79a#32),
  (0x3c8432c1#32, 0x3f7ff777#32),
  (0x3c856ee0#32, 0x3f7ff74e#32),
  (0x3c8cabeb#32, 0x3f7ff656#32),
  (0x3c8f51d5#32, 0x3f7ff5f9#32),
  (0x3c8f58fa#32, 0x3f7ff5f8#32),
  (0x3c9797fe#32, 0x3f7ff4c7#32),
  (0x3c97b301#32, 0x3f7ff4c4#32),
  (0x3c97b9c1#32, 0x3f7ff4c3#32),
  (0x3c97d4be#32, 0x3f7ff4be#32),
  (0x3c9aa679#32, 0x3f7ff453#32),
  (0x3c9f907e#32, 0x3f7ff392#32),
  (0x3ca200ad#32, 0x3f7ff330#32),
  (0x3ca40a11#32, 0x3f7ff2dd#32),
  (0x3cab3ee2#32, 0x3f7ff1af#32),
  (0x3caebcc6#32, 0x3f7ff118#32),
  (0x3cb0324c#32, 0x3f7ff0d7#32),
  (0x3cb05528#32, 0x3f7ff0d2#32),
  (0x3cb0c35e#32, 0x3f7ff0be#32),
  (0x3cb22ee6#32, 0x3f7ff07f#32),
  (0x3cb28507#32, 0x3f7ff071#32),
  (0x3cc0b37b#32, 0x3f7feddf#32),
  (0x3cc8cb21#32, 0x3f7fec50#32),
  (0x3ccad5cd#32, 0x3f7febea#32),
  (0x3cced6b9#32, 0x3f7feb1c#32),
  (0x3cd627d4#32, 0x3f7fe99b#32),
  (0x3cdbdec5#32, 0x3f7fe865#32),
  (0x3cdce302#32, 0x3f7fe82e#32),
  (0x3ce3983c#32, 0x3f7fe6b6#32),
  (0x3ce50396#32, 0x3f7fe665#32),
  (0x3ce7345e#32, 0x3f7fe5e6#32),
  (0x3ce776c6#32, 0x3f7fe5d7#32),
  (0x3ce80d05#32, 0x3f7fe5b5#32),
  (0x3cebb61a#32, 0x3f7fe4e0#32),
  (0x3cf52556#32, 0x3f7fe2a9#32),
  (0x3cfcfbff#32, 0x3f7fe0c1#32),
  (0x3cfe16c3#32, 0x3f7fe07a#32)]

def cosPts : List (BitVec 32 × BitVec 32) := cosB0

theorem cosOk0 : cosB0.all (fun q => smallPoint true q.1 q.2) = true := by
  decide +kernel

theorem cosAll : cosPts.all (fun q => smallPoint true q.1 q.2) = true := cosOk0

theorem shape0 : trShape 301 0 L0 p0 = true := by decide

theorem cov0 : coverOk 121 L0 p0 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape1 : trShape 301 1 L1 p1 = true := by decide

theorem cov1 : coverOk 121 L1 p1 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape2 : trShape 301 2 L2 p2 = true := by decide

theorem cov2 : coverOk 121 L2 p2 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

theorem shape3 : trShape 301 3 L3 p3 = true := by decide

theorem cov3 : coverOk 121 L3 p3 (sinPts.map Prod.fst) (cosPts.map Prod.fst) = true := by
  decide +kernel

/-- The chunks of the binade. -/
def ch : Nat → Layout × Piece
  | 0 => (L0, p0)
  | 1 => (L1, p1)
  | 2 => (L2, p2)
  | _ => (L3, p3)

end AsIf.Trig.TrigB301
