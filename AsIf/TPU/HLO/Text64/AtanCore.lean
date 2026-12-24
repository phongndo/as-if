import AsIf.Math64.Source.Atan
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Dd
import AsIf.TPU.HLO.Text64.DdRound
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Wide

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_atan_leg(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg0) : (!d, !d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %0#0, %2 : !d
  %4:2 = func.call @asif_m64_fast_two_sum(%1, %3) : (!d, !d) -> (!d, !d)
  %5 = func.call @soft_sub(%4#1, %0#1) : (!d, !d) -> !d
  %6:2 = func.call @asif_m64_fast_two_sum(%4#0, %5) : (!d, !d) -> (!d, !d)
  %7:2 = func.call @asif_m64_dd_sqrt(%6#0, %6#1) : (!d, !d) -> (!d, !d)
  return %7#0, %7#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_unit(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x4060000000000000> : !d
  %1 = stablehlo.constant dense<0x4338000000000000> : !d
  %2 = func.call @soft_fma(%arg0, %0, %1) : (!d, !d, !d) -> !d
  %3 = stablehlo.convert %2 : (!d) -> !w
  %4 = stablehlo.constant dense<255> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = stablehlo.constant dense<128> : !w
  %7 = stablehlo.compare LT, %5, %6, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.select %7, %5, %6 : !b, !w
  %9 = func.call @soft_sub(%2, %1) : (!d, !d) -> !d
  %10 = stablehlo.constant dense<0x3f80000000000000> : !d
  %11 = func.call @soft_mul(%9, %10) : (!d, !d) -> !d
  %12 = func.call @soft_sub(%arg0, %11) : (!d, !d) -> !d
  %13:2 = func.call @asif_m64_two_prod(%11, %12) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %15 = func.call @soft_fma(%11, %11, %14) : (!d, !d, !d) -> !d
  %16:2 = func.call @asif_m64_fast_two_sum(%15, %13#0) : (!d, !d) -> (!d, !d)
  %17 = func.call @soft_fma(%11, %arg1, %13#1) : (!d, !d, !d) -> !d
  %18 = func.call @soft_add(%16#1, %17) : (!d, !d) -> !d
  %19:2 = func.call @asif_m64_dd_div(%12, %arg1, %16#0, %18) : (!d, !d, !d, !d) -> (!d, !d)
  %20 = func.call @soft_mul(%19#0, %19#0) : (!d, !d) -> !d
  %21 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %22 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %23 = stablehlo.constant dense<0x8000000000000000> : !d
  %24 = stablehlo.xor %22, %23 : !d
  %25 = func.call @soft_fma(%20, %21, %24) : (!d, !d, !d) -> !d
  %26 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %27 = func.call @soft_fma(%20, %25, %26) : (!d, !d, !d) -> !d
  %28 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %29 = stablehlo.xor %28, %23 : !d
  %30 = func.call @soft_fma(%20, %27, %29) : (!d, !d, !d) -> !d
  %31 = stablehlo.xor %19#1, %23 : !d
  %32 = func.call @soft_fma(%19#0, %30, %31) : (!d, !d, !d) -> !d
  %33 = func.call @soft_mul(%20, %32) : (!d, !d) -> !d
  %34 = stablehlo.constant dense<[0, 0x3f7fffd555bbba97, 0x3f8fff555bbb729b, 0x3f97fee0184a5c36, 0x3f9ffd55bba97625, 0x3fa3fd65f169c9d9, 0x3fa7fb818430da2a, 0x3fabf8ddf139c444, 0x3faff55bb72cfdea, 0x3fb1f86dbf082d59, 0x3fb3f59f0e7c559d, 0x3fb5f2324fd2d7b2, 0x3fb7ee182602f10f, 0x3fb9e94153cfdcf1, 0x3fbbe39ebe6f07c3, 0x3fbddd21701eba6e, 0x3fbfd5ba9aac2f6e, 0x3fc0e6adccf40882, 0x3fc1e1fafb043727, 0x3fc2dcbdb2fba1ff, 0x3fc3d6eee8c6626c, 0x3fc4d087a9da4f17, 0x3fc5c9811e3ec26a, 0x3fc6c1d4898933d9, 0x3fc7b97b4bce5b02, 0x3fc8b06ee2879c29, 0x3fc9a6a8e96c8626, 0x3fca9c231b403279, 0x3fcb90d7529260a2, 0x3fcc84bf8a742e6e, 0x3fcd77d5df205736, 0x3fce6a148e96ec4d, 0x3fcf5b75f92c80dd, 0x3fd025fa510665b6, 0x3fd09dc597d86362, 0x3fd1151a362431ca, 0x3fd18bf5a30bf178, 0x3fd2025567e47c96, 0x3fd278372057ef46, 0x3fd2ed987a823cfe, 0x3fd362773707ebcc, 0x3fd3d6d129271134, 0x3fd44aa436c2af0a, 0x3fd4bdee586890e7, 0x3fd530ad9951cd4a, 0x3fd5a2e0175e0f4e, 0x3fd614840309cfe2, 0x3fd685979f5fa6fe, 0x3fd6f61941e4def1, 0x3fd7660752817502, 0x3fd7d5604b63b3f7, 0x3fd84422b8df95d7, 0x3fd8b24d394a1b25, 0x3fd91fde7cd0c662, 0x3fd98cd5454d6b18, 0x3fd9f93066168002, 0x3fda64eec3cc23fd, 0x3fdad00f5422058b, 0x3fdb3a911da65c6c, 0x3fdba473378624a5, 0x3fdc0db4c94ec9f0, 0x3fdc76550aad71f9, 0x3fdcde53432c1351, 0x3fdd45aec9ec862b, 0x3fddac670561bb4f, 0x3fde127b6b0744b0, 0x3fde77eb7f175a34, 0x3fdedcb6d43f8435, 0x3fdf40dd0b541418, 0x3fdfa45dd3029259, 0x3fe0039c73c1a40c, 0x3fe034b709250488, 0x3fe0657e94db30d0, 0x3fe095f30861a590, 0x3fe0c6145b5b43da, 0x3fe0f5e28b67e295, 0x3fe1255d9bfbd2a9, 0x3fe154859637646a, 0x3fe1835a88be7c13, 0x3fe1b1dc87904285, 0x3fe1e00babdefeb4, 0x3fe20de813e823b2, 0x3fe23b71e2cc9e6a, 0x3fe268a940696da6, 0x3fe2958e59308e31, 0x3fe2c2215e024466, 0x3fe2ee628406cbca, 0x3fe31a52048874be, 0x3fe345f01cce37bb, 0x3fe3713d0df6c504, 0x3fe39c391cd4171a, 0x3fe3c6e491c78dc5, 0x3fe3f13fb89e96f4, 0x3fe41b4ae06fea41, 0x3fe445065b795b56, 0x3fe46e727efe4716, 0x3fe4978fa3269ee1, 0x3fe4c05e22de94e5, 0x3fe4e8de5bb6ec04, 0x3fe51110adc5ed81, 0x3fe538f57b89061f, 0x3fe5608d29c70c34, 0x3fe587d81f732fbb, 0x3fe5aed6c5909517, 0x3fe5d58987169b18, 0x3fe5fbf0d0d5cc4a, 0x3fe6220d115d7b8e, 0x3fe647deb8e20b90, 0x3fe66d663923e087, 0x3fe692a40556fb6a, 0x3fe6b798920b3d99, 0x3fe6dc44551553af, 0x3fe700a7c5784634, 0x3fe724c35b4fae7b, 0x3fe748978fba8e0f, 0x3fe76c24dcc6c6c0, 0x3fe78f6bbd5d315e, 0x3fe7b26cad2e50fe, 0x3fe7d528289fa093, 0x3fe7f79eacb97898, 0x3fe819d0b7158a4d, 0x3fe83bbec5cdee22, 0x3fe85d69576cc2c5, 0x3fe87ed0eadc5a2a, 0x3fe89ff5ff57f1f8, 0x3fe8c0d9145cf49d, 0x3fe8e17aa99cc05e, 0x3fe901db3eeef187, 0x3fe921fb54442d18]> : tensor<129xui64>
  %35 = stablehlo.reshape %8 : (!w) -> !w1
  %36 = "stablehlo.gather"(%34, %35) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<129xui64>, !w1) -> !d
  %37 = stablehlo.constant dense<129> : !w
  %38 = stablehlo.compare LT, %8, %37, UNSIGNED : (!w, !w) -> !b
  %39 = stablehlo.constant dense<0> : !d
  %40 = stablehlo.select %38, %36, %39 : !b, !d
  %41:2 = func.call @asif_m64_fast_two_sum(%40, %19#0) : (!d, !d) -> (!d, !d)
  %42 = stablehlo.constant dense<[0, 0x3c068062351fbbe6, 0xbc2220c39d4dff50, 0xbc343189fc0a354b, 0xbc35ec431444912c, 0x3c27230a716461b5, 0xbc086ef8f794f105, 0xbc489fe34b2a7fa8, 0xbc3c934d86d23f1d, 0xbc4095dc7732ef81, 0x3c5ac4ce285df847, 0x3c58a8da4401318e, 0xbc5cfb654c0c3d98, 0x3c5a332e1d69c47e, 0x3c5f7b8f29a05987, 0x3c594effcd76fe58, 0xbc4cd37686760c17, 0xbc6d71a31bb98d0d, 0xbc4b485914dacf8c, 0x3c58f28705561534, 0x3c661a3b0ce9281b, 0x3c61f323f1adf158, 0xbc5054ab2c010f3d, 0xbc52954a7603c427, 0x3c5347b0b4f881ca, 0xbc6118cd30308c4f, 0x3c4cf601e7b4348e, 0x3c60e8bbe89cca85, 0x3c217b10d2e0e5ab, 0xbc595bdd0682ea26, 0x3c6c648d1534597e, 0x3c6866b22029f765, 0x3c68ab6e3cf7afbd, 0xbc7672df6832fa48, 0x3c762e47390cb865, 0xbc74dc8dc9077b9f, 0x3c630ca4748b1bf9, 0xbc61832328f4290e, 0xbc7077cdd36dfc81, 0x3c6b91258ea012ca, 0xbc6963a544b672d8, 0x3c7137ca41cc958a, 0xbc75d5e43c55b3ba, 0xbc6e4dc77c22a757, 0xbc62566480884082, 0x3c713b7a8f82e457, 0xbc7a725715711f00, 0xbc4257814d1ada9c, 0xbc7c63aae6f6e918, 0xbc4dd11791cc7600, 0x3c769c885c2b249a, 0x3c7d76a0299b41b6, 0x3c7b6d0ba3748fa8, 0x3c71074188054b53, 0x3c79e6c988fd0a77, 0xbc7c827047c9439a, 0xbc724dec1b50b7ff, 0x3c7fc4c33891d2e8, 0x3c7ae187b1ca5040, 0x3c7519a1b46e4aff, 0xbc7cc1ce70934c34, 0xbc774b8bff7043e4, 0xbc7a2cfa4418f1ad, 0x3c689421163ef92d, 0x3c7a2b7f222f65e2, 0xbc52b0986398d4ab, 0x3c70e53dc1bf3435, 0xbc5fc976330884e4, 0xbc6a3992dc382a23, 0xbc7ca563dc28d8b5, 0xbc8b32c949c9d593, 0x3c78f9b38d855410, 0xbc7d5b495f6349e6, 0xbc7121b20a15a9f3, 0x3c5974fa13b5404f, 0x3be311b17ec990d0, 0xbc52bdaee1c0ee35, 0xbc84ba7c548bf3c3, 0x3c8c621cec00c301, 0xbc621e8c8aef8f29, 0xbc5928df287a668f, 0xbc8791d753ebb744, 0x3c6c421c9f38224e, 0x3c5d1348a04c73cc, 0xbc709e73b0c6c087, 0xbc44b810da3a4be1, 0x3c8c5d5e9ff0cf8d, 0x3c840cab87a7ac24, 0x3c81021137c71102, 0xbc54f789e031606d, 0xbc82304331d8bf46, 0xbc8e145094fd0ba7, 0x3c7ecf8b492644f0, 0x3c63d60a53277652, 0xbc7f76d0163f79c8, 0xbc639b9b1b844cc9, 0x3c72419a87f2a458, 0xbc8c0ac1f09f2edf, 0x3c84a33dbeb3796c, 0x3c723dcd6832a63e, 0xbc81bb74abda520c, 0x3c89939cf0de8088, 0xbc75e5c9d8c5a950, 0x3c87312f714a9436, 0x3c60028e4bc5e7ca, 0xbc5b4cfd000b7158, 0xbc62b785350ee8c1, 0xbc5eca04023a51cf, 0xbc76ea6febe8bbba, 0x3c8d94b95a8ea2cc, 0xbc8a80386188c50e, 0xbc5bf8863573828e, 0xbc78c34d25aadef6, 0x3c5948b32db3499b, 0x3c47b2a6165884a1, 0x3c81952551adc83d, 0x3c8406a089803740, 0xbc8ce80df30411fb, 0x3c8560821e2f3aa9, 0x3c8fd5ca80ead221, 0xbc7bf76229d3b917, 0x3c63107104ffc6c3, 0x3c66b66e7fc8b8c3, 0x3c70af5ad957f4bc, 0xbc855b9a5e177a1b, 0x3c8bea4076dc4333, 0xbc7ec182ab042f61, 0x3c868665e5603c8f, 0x3c81a62633145c07]> : tensor<129xui64>
  %43 = stablehlo.reshape %8 : (!w) -> !w1
  %44 = "stablehlo.gather"(%42, %43) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<129xui64>, !w1) -> !d
  %45 = stablehlo.compare LT, %8, %37, UNSIGNED : (!w, !w) -> !b
  %46 = stablehlo.select %45, %44, %39 : !b, !d
  %47 = func.call @soft_add(%19#1, %33) : (!d, !d) -> !d
  %48 = func.call @soft_add(%46, %47) : (!d, !d) -> !d
  %49 = func.call @soft_add(%41#1, %48) : (!d, !d) -> !d
  return %41#0, %49 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_turn(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!d, !d) {
  %0 = stablehlo.constant dense<2> : !w
  %1 = stablehlo.multiply %0, %arg2 : !w
  %2 = stablehlo.add %1, %arg3 : !w
  %3 = stablehlo.constant dense<3> : !w
  %4 = stablehlo.and %2, %3 : !w
  %5 = stablehlo.compare EQ, %arg2, %arg3, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x8000000000000000> : !d
  %7 = stablehlo.xor %arg0, %6 : !d
  %8 = stablehlo.select %5, %arg0, %7 : !b, !d
  %9 = stablehlo.compare EQ, %arg2, %arg3, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.xor %arg1, %6 : !d
  %11 = stablehlo.select %9, %arg1, %10 : !b, !d
  %12 = stablehlo.constant dense<[0, 0x400921fb54442d18, 0x3ff921fb54442d18, 0x3ff921fb54442d18]> : tensor<4xui64>
  %13 = stablehlo.reshape %4 : (!w) -> !w1
  %14 = "stablehlo.gather"(%12, %13) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<4xui64>, !w1) -> !d
  %15 = stablehlo.constant dense<4> : !w
  %16 = stablehlo.compare LT, %4, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.constant dense<0> : !d
  %18 = stablehlo.select %16, %14, %17 : !b, !d
  %19:2 = func.call @asif_m64_fast_two_sum(%18, %8) : (!d, !d) -> (!d, !d)
  %20 = stablehlo.constant dense<[0, 0x3ca1a62633145c07, 0x3c91a62633145c07, 0x3c91a62633145c07]> : tensor<4xui64>
  %21 = stablehlo.reshape %4 : (!w) -> !w1
  %22 = "stablehlo.gather"(%20, %21) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<4xui64>, !w1) -> !d
  %23 = stablehlo.compare LT, %4, %15, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.select %23, %22, %17 : !b, !d
  %25 = func.call @soft_add(%24, %11) : (!d, !d) -> !d
  %26 = func.call @soft_add(%19#1, %25) : (!d, !d) -> !d
  %27:2 = func.call @asif_m64_fast_two_sum(%19#0, %26) : (!d, !d) -> (!d, !d)
  return %27#0, %27#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_core(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !w) -> (!d, !d) {
  %0 = func.call @soft_lt(%arg2, %arg0) : (!d, !d) -> !b
  %1 = stablehlo.convert %0 : (!b) -> !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare NE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4:2 = func.call @asif_m64_dd_div(%arg2, %arg3, %arg0, %arg1) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_div(%arg0, %arg1, %arg2, %arg3) : (!d, !d, !d, !d) -> (!d, !d)
  %6 = stablehlo.select %3, %4#0, %5#0 : !b, !d
  %7 = stablehlo.select %3, %4#1, %5#1 : !b, !d
  %8:2 = func.call @asif_m64_atan_unit(%6, %7) : (!d, !d) -> (!d, !d)
  %9:2 = func.call @asif_m64_atan_turn(%8#0, %8#1, %1, %arg4) : (!d, !d, !w, !w) -> (!d, !d)
  return %9#0, %9#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_word(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1 = func.call @soft_lt(%0, %arg0) : (!d, !d) -> !b
  %2 = stablehlo.convert %1 : (!b) -> !w
  %3 = stablehlo.constant dense<0> : !d
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %2, %4, UNSIGNED : (!w, !w) -> !b
  %6:2 = func.call @asif_m64_dd_div(%0, %3, %arg0, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %7 = stablehlo.select %5, %6#0, %arg0 : !b, !d
  %8 = stablehlo.select %5, %6#1, %3 : !b, !d
  %9:2 = func.call @asif_m64_atan_unit(%7, %8) : (!d, !d) -> (!d, !d)
  %10:2 = func.call @asif_m64_atan_turn(%9#0, %9#1, %2, %4) : (!d, !d, !w, !w) -> (!d, !d)
  return %10#0, %10#1 : !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atanpi_tiny(%arg0: !d) -> (!d, !w) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3fd45f306dc9c883> : !d
  %2 = stablehlo.constant dense<0x3c76b01ec5417056> : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %2, %3 : !d
  %5 = func.call @soft_of_i64(%0#0) : (!d) -> !d
  %6:2 = func.call @asif_m64_dd_mul_d(%1, %4, %5) : (!d, !d, !d) -> (!d, !d)
  %7 = stablehlo.convert %0#1 : (!d) -> !w
  %8 = stablehlo.constant dense<1126> : !w
  %9 = stablehlo.subtract %7, %8 : !w
  %10 = stablehlo.constant dense<67> : !w
  %11:2 = func.call @asif_m64_dd_code(%6#0, %6#1, %9, %10) : (!d, !d, !w, !w) -> (!d, !w)
  return %11#0, %11#1 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_atan_half_turns(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3fd45f306dc9c883> : !d
  %1 = stablehlo.constant dense<0x3c76b01ec5417056> : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %1, %2 : !d
  %4:2 = func.call @asif_m64_dd_mul(%arg0, %arg1, %0, %3) : (!d, !d, !d, !d) -> (!d, !d)
  return %4#0, %4#1 : !d, !d
}
"#

end AsIf.TPU.HLO
