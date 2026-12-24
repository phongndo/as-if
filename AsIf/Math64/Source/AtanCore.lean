import AsIf.Math64.C
import AsIf.Math64.Source.Dd
import AsIf.Math64.Source.DdRound
import AsIf.Math64.Source.Wide

/-! Written by `tests/oracle/lean_core64.py` from `kernels/math64/atan_core.h`.
Do not edit. -/

set_option linter.unusedVariables false

namespace AsIf.Math64

def ASIF_M64_ATAN_TURN : List (List W64) := [[0x0000000000000000#64, 0x0000000000000000#64],
  [0x400921fb54442d18#64, 0x3ca1a62633145c07#64], [0x3ff921fb54442d18#64, 0x3c91a62633145c07#64],
  [0x3ff921fb54442d18#64, 0x3c91a62633145c07#64]]

def ASIF_M64_ATAN : List (List W64) := [[0x0000000000000000#64, 0x0000000000000000#64],
  [0x3f7fffd555bbba97#64, 0x3c068062351fbbe6#64], [0x3f8fff555bbb729b#64, 0xbc2220c39d4dff50#64],
  [0x3f97fee0184a5c36#64, 0xbc343189fc0a354b#64], [0x3f9ffd55bba97625#64, 0xbc35ec431444912c#64],
  [0x3fa3fd65f169c9d9#64, 0x3c27230a716461b5#64], [0x3fa7fb818430da2a#64, 0xbc086ef8f794f105#64],
  [0x3fabf8ddf139c444#64, 0xbc489fe34b2a7fa8#64], [0x3faff55bb72cfdea#64, 0xbc3c934d86d23f1d#64],
  [0x3fb1f86dbf082d59#64, 0xbc4095dc7732ef81#64], [0x3fb3f59f0e7c559d#64, 0x3c5ac4ce285df847#64],
  [0x3fb5f2324fd2d7b2#64, 0x3c58a8da4401318e#64], [0x3fb7ee182602f10f#64, 0xbc5cfb654c0c3d98#64],
  [0x3fb9e94153cfdcf1#64, 0x3c5a332e1d69c47e#64], [0x3fbbe39ebe6f07c3#64, 0x3c5f7b8f29a05987#64],
  [0x3fbddd21701eba6e#64, 0x3c594effcd76fe58#64], [0x3fbfd5ba9aac2f6e#64, 0xbc4cd37686760c17#64],
  [0x3fc0e6adccf40882#64, 0xbc6d71a31bb98d0d#64], [0x3fc1e1fafb043727#64, 0xbc4b485914dacf8c#64],
  [0x3fc2dcbdb2fba1ff#64, 0x3c58f28705561534#64], [0x3fc3d6eee8c6626c#64, 0x3c661a3b0ce9281b#64],
  [0x3fc4d087a9da4f17#64, 0x3c61f323f1adf158#64], [0x3fc5c9811e3ec26a#64, 0xbc5054ab2c010f3d#64],
  [0x3fc6c1d4898933d9#64, 0xbc52954a7603c427#64], [0x3fc7b97b4bce5b02#64, 0x3c5347b0b4f881ca#64],
  [0x3fc8b06ee2879c29#64, 0xbc6118cd30308c4f#64], [0x3fc9a6a8e96c8626#64, 0x3c4cf601e7b4348e#64],
  [0x3fca9c231b403279#64, 0x3c60e8bbe89cca85#64], [0x3fcb90d7529260a2#64, 0x3c217b10d2e0e5ab#64],
  [0x3fcc84bf8a742e6e#64, 0xbc595bdd0682ea26#64], [0x3fcd77d5df205736#64, 0x3c6c648d1534597e#64],
  [0x3fce6a148e96ec4d#64, 0x3c6866b22029f765#64], [0x3fcf5b75f92c80dd#64, 0x3c68ab6e3cf7afbd#64],
  [0x3fd025fa510665b6#64, 0xbc7672df6832fa48#64], [0x3fd09dc597d86362#64, 0x3c762e47390cb865#64],
  [0x3fd1151a362431ca#64, 0xbc74dc8dc9077b9f#64], [0x3fd18bf5a30bf178#64, 0x3c630ca4748b1bf9#64],
  [0x3fd2025567e47c96#64, 0xbc61832328f4290e#64], [0x3fd278372057ef46#64, 0xbc7077cdd36dfc81#64],
  [0x3fd2ed987a823cfe#64, 0x3c6b91258ea012ca#64], [0x3fd362773707ebcc#64, 0xbc6963a544b672d8#64],
  [0x3fd3d6d129271134#64, 0x3c7137ca41cc958a#64], [0x3fd44aa436c2af0a#64, 0xbc75d5e43c55b3ba#64],
  [0x3fd4bdee586890e7#64, 0xbc6e4dc77c22a757#64], [0x3fd530ad9951cd4a#64, 0xbc62566480884082#64],
  [0x3fd5a2e0175e0f4e#64, 0x3c713b7a8f82e457#64], [0x3fd614840309cfe2#64, 0xbc7a725715711f00#64],
  [0x3fd685979f5fa6fe#64, 0xbc4257814d1ada9c#64], [0x3fd6f61941e4def1#64, 0xbc7c63aae6f6e918#64],
  [0x3fd7660752817502#64, 0xbc4dd11791cc7600#64], [0x3fd7d5604b63b3f7#64, 0x3c769c885c2b249a#64],
  [0x3fd84422b8df95d7#64, 0x3c7d76a0299b41b6#64], [0x3fd8b24d394a1b25#64, 0x3c7b6d0ba3748fa8#64],
  [0x3fd91fde7cd0c662#64, 0x3c71074188054b53#64], [0x3fd98cd5454d6b18#64, 0x3c79e6c988fd0a77#64],
  [0x3fd9f93066168002#64, 0xbc7c827047c9439a#64], [0x3fda64eec3cc23fd#64, 0xbc724dec1b50b7ff#64],
  [0x3fdad00f5422058b#64, 0x3c7fc4c33891d2e8#64], [0x3fdb3a911da65c6c#64, 0x3c7ae187b1ca5040#64],
  [0x3fdba473378624a5#64, 0x3c7519a1b46e4aff#64], [0x3fdc0db4c94ec9f0#64, 0xbc7cc1ce70934c34#64],
  [0x3fdc76550aad71f9#64, 0xbc774b8bff7043e4#64], [0x3fdcde53432c1351#64, 0xbc7a2cfa4418f1ad#64],
  [0x3fdd45aec9ec862b#64, 0x3c689421163ef92d#64], [0x3fddac670561bb4f#64, 0x3c7a2b7f222f65e2#64],
  [0x3fde127b6b0744b0#64, 0xbc52b0986398d4ab#64], [0x3fde77eb7f175a34#64, 0x3c70e53dc1bf3435#64],
  [0x3fdedcb6d43f8435#64, 0xbc5fc976330884e4#64], [0x3fdf40dd0b541418#64, 0xbc6a3992dc382a23#64],
  [0x3fdfa45dd3029259#64, 0xbc7ca563dc28d8b5#64], [0x3fe0039c73c1a40c#64, 0xbc8b32c949c9d593#64],
  [0x3fe034b709250488#64, 0x3c78f9b38d855410#64], [0x3fe0657e94db30d0#64, 0xbc7d5b495f6349e6#64],
  [0x3fe095f30861a590#64, 0xbc7121b20a15a9f3#64], [0x3fe0c6145b5b43da#64, 0x3c5974fa13b5404f#64],
  [0x3fe0f5e28b67e295#64, 0x3be311b17ec990d0#64], [0x3fe1255d9bfbd2a9#64, 0xbc52bdaee1c0ee35#64],
  [0x3fe154859637646a#64, 0xbc84ba7c548bf3c3#64], [0x3fe1835a88be7c13#64, 0x3c8c621cec00c301#64],
  [0x3fe1b1dc87904285#64, 0xbc621e8c8aef8f29#64], [0x3fe1e00babdefeb4#64, 0xbc5928df287a668f#64],
  [0x3fe20de813e823b2#64, 0xbc8791d753ebb744#64], [0x3fe23b71e2cc9e6a#64, 0x3c6c421c9f38224e#64],
  [0x3fe268a940696da6#64, 0x3c5d1348a04c73cc#64], [0x3fe2958e59308e31#64, 0xbc709e73b0c6c087#64],
  [0x3fe2c2215e024466#64, 0xbc44b810da3a4be1#64], [0x3fe2ee628406cbca#64, 0x3c8c5d5e9ff0cf8d#64],
  [0x3fe31a52048874be#64, 0x3c840cab87a7ac24#64], [0x3fe345f01cce37bb#64, 0x3c81021137c71102#64],
  [0x3fe3713d0df6c504#64, 0xbc54f789e031606d#64], [0x3fe39c391cd4171a#64, 0xbc82304331d8bf46#64],
  [0x3fe3c6e491c78dc5#64, 0xbc8e145094fd0ba7#64], [0x3fe3f13fb89e96f4#64, 0x3c7ecf8b492644f0#64],
  [0x3fe41b4ae06fea41#64, 0x3c63d60a53277652#64], [0x3fe445065b795b56#64, 0xbc7f76d0163f79c8#64],
  [0x3fe46e727efe4716#64, 0xbc639b9b1b844cc9#64], [0x3fe4978fa3269ee1#64, 0x3c72419a87f2a458#64],
  [0x3fe4c05e22de94e5#64, 0xbc8c0ac1f09f2edf#64], [0x3fe4e8de5bb6ec04#64, 0x3c84a33dbeb3796c#64],
  [0x3fe51110adc5ed81#64, 0x3c723dcd6832a63e#64], [0x3fe538f57b89061f#64, 0xbc81bb74abda520c#64],
  [0x3fe5608d29c70c34#64, 0x3c89939cf0de8088#64], [0x3fe587d81f732fbb#64, 0xbc75e5c9d8c5a950#64],
  [0x3fe5aed6c5909517#64, 0x3c87312f714a9436#64], [0x3fe5d58987169b18#64, 0x3c60028e4bc5e7ca#64],
  [0x3fe5fbf0d0d5cc4a#64, 0xbc5b4cfd000b7158#64], [0x3fe6220d115d7b8e#64, 0xbc62b785350ee8c1#64],
  [0x3fe647deb8e20b90#64, 0xbc5eca04023a51cf#64], [0x3fe66d663923e087#64, 0xbc76ea6febe8bbba#64],
  [0x3fe692a40556fb6a#64, 0x3c8d94b95a8ea2cc#64], [0x3fe6b798920b3d99#64, 0xbc8a80386188c50e#64],
  [0x3fe6dc44551553af#64, 0xbc5bf8863573828e#64], [0x3fe700a7c5784634#64, 0xbc78c34d25aadef6#64],
  [0x3fe724c35b4fae7b#64, 0x3c5948b32db3499b#64], [0x3fe748978fba8e0f#64, 0x3c47b2a6165884a1#64],
  [0x3fe76c24dcc6c6c0#64, 0x3c81952551adc83d#64], [0x3fe78f6bbd5d315e#64, 0x3c8406a089803740#64],
  [0x3fe7b26cad2e50fe#64, 0xbc8ce80df30411fb#64], [0x3fe7d528289fa093#64, 0x3c8560821e2f3aa9#64],
  [0x3fe7f79eacb97898#64, 0x3c8fd5ca80ead221#64], [0x3fe819d0b7158a4d#64, 0xbc7bf76229d3b917#64],
  [0x3fe83bbec5cdee22#64, 0x3c63107104ffc6c3#64], [0x3fe85d69576cc2c5#64, 0x3c66b66e7fc8b8c3#64],
  [0x3fe87ed0eadc5a2a#64, 0x3c70af5ad957f4bc#64], [0x3fe89ff5ff57f1f8#64, 0xbc855b9a5e177a1b#64],
  [0x3fe8c0d9145cf49d#64, 0x3c8bea4076dc4333#64], [0x3fe8e17aa99cc05e#64, 0xbc7ec182ab042f61#64],
  [0x3fe901db3eeef187#64, 0x3c868665e5603c8f#64], [0x3fe921fb54442d18#64, 0x3c81a62633145c07#64]]

def asif_m64_atan_unit (q : Sdd) : Sdd :=
  let h : W64 := (dfma q.hi 0x4060000000000000#64 0x4338000000000000#64)
  let j : W := ((BitVec.setWidth 32 h) &&& 255#32)
  let i : W := (cond (BitVec.ult j 128#32) j 128#32)
  let c : W64 := (dmul (dsub h 0x4338000000000000#64) 0x3f80000000000000#64)
  let n : W64 := (dsub q.hi c)
  let p : Sdd := (asif_m64_two_prod c n)
  let s : Sdd := (asif_m64_fast_two_sum (dfma c c 0x3ff0000000000000#64) p.hi)
  let d : Sdd := (Sdd.mk s.hi (dadd s.lo (dfma c q.lo p.lo)))
  let t : Sdd := (asif_m64_dd_div (Sdd.mk n q.lo) d)
  let z : W64 := (dmul t.hi t.hi)
  let e : W64 := (dfma z (dfma z 0x3fbc71c71c71c71c#64 (dneg 0x3fc2492492492492#64)) 0x3fc999999999999a#64)
  let w : W64 := (dmul z (dfma t.hi (dfma z e (dneg 0x3fd5555555555555#64)) (dneg t.lo)))
  let r : Sdd := (asif_m64_fast_two_sum (get (get ASIF_M64_ATAN i) 0#32) t.hi)
  (Sdd.mk r.hi (dadd r.lo (dadd (get (get ASIF_M64_ATAN i) 1#32) (dadd t.lo w))))

def asif_m64_atan_turn (a : Sdd) (steep : W) (left : W) : Sdd :=
  let k : W := (((2#32 * steep) + left) &&& 3#32)
  let hi : W64 := (cond (steep == left) a.hi (dneg a.hi))
  let lo : W64 := (cond (steep == left) a.lo (dneg a.lo))
  let s : Sdd := (asif_m64_fast_two_sum (get (get ASIF_M64_ATAN_TURN k) 0#32) hi)
  (asif_m64_fast_two_sum s.hi (dadd s.lo (dadd (get (get ASIF_M64_ATAN_TURN k) 1#32) lo)))

def asif_m64_atan_core (y : Sdd) (x : Sdd) (left : W) : Sdd :=
  let steep : W := (bit (dlt x.hi y.hi))
  let q : Sdd := (cond (steep != 0#32) (asif_m64_dd_div x y) (asif_m64_dd_div y x))
  (asif_m64_atan_turn (asif_m64_atan_unit q) steep left)

def asif_m64_atan_word (v : W64) : Sdd :=
  let steep : W := (bit (dlt 0x3ff0000000000000#64 v))
  let x : Sdd := (Sdd.mk v 0x0000000000000000#64)
  let q : Sdd := (cond (steep != 0#32) (asif_m64_dd_div (Sdd.mk 0x3ff0000000000000#64 0x0000000000000000#64) x) x)
  (asif_m64_atan_turn (asif_m64_atan_unit q) steep 0#32)

def asif_m64_atan_leg (v : W64) : Sdd :=
  let p : Sdd := (asif_m64_two_prod v v)
  let s : Sdd := (asif_m64_fast_two_sum 0x3ff0000000000000#64 (dneg p.hi))
  (asif_m64_dd_sqrt (asif_m64_fast_two_sum s.hi (dsub s.lo p.lo)))

def asif_m64_atan_half_turns (a : Sdd) : Sdd :=
  (asif_m64_dd_mul a (Sdd.mk 0x3fd45f306dc9c883#64 (dneg 0x3c76b01ec5417056#64)))

def asif_m64_atanpi_tiny (u : W64) : Sguess :=
  let n : Sscaled := (asif_m64_normalize u)
  let p : Sdd := (asif_m64_dd_mul_d (Sdd.mk 0x3fd45f306dc9c883#64 (dneg 0x3c76b01ec5417056#64)) (i64d n.m))
  (asif_m64_dd_code p ((BitVec.setWidth 32 n.e) - 0x466#32) 67#32)

end AsIf.Math64
