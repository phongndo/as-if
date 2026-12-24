import AsIf.Math64.Source.Log
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_ln_reduce(%arg0: !d, %arg1: !d) -> (!d, !d, !d) {
  %0 = stablehlo.constant dense<0x10000000000000> : !d
  %1 = stablehlo.subtract %arg0, %0 : !d
  %2 = stablehlo.constant dense<45> : !d
  %3 = stablehlo.shift_right_logical %1, %2 : !d
  %4 = stablehlo.constant dense<0xa000000000000> : !d
  %5 = stablehlo.add %1, %4 : !d
  %6 = stablehlo.constant dense<52> : !d
  %7 = stablehlo.shift_right_logical %5, %6 : !d
  %8 = stablehlo.constant dense<1023> : !d
  %9 = stablehlo.subtract %8, %7 : !d
  %10 = stablehlo.shift_left %9, %6 : !d
  %11 = stablehlo.add %10, %1 : !d
  %12 = stablehlo.add %arg1, %7 : !d
  %13 = stablehlo.constant dense<1074> : !d
  %14 = stablehlo.subtract %12, %13 : !d
  %15 = func.call @soft_of_i64(%14) : (!d) -> !d
  %16 = stablehlo.constant dense<[0x3ff0000000000000, 0x3fefa00000000000, 0x3fef600000000000, 0x3fef200000000000, 0x3feee00000000000, 0x3feea00000000000, 0x3fee800000000000, 0x3fee400000000000, 0x3fee000000000000, 0x3fedc00000000000, 0x3feda00000000000, 0x3fed600000000000, 0x3fed200000000000, 0x3fed000000000000, 0x3fecc00000000000, 0x3fec800000000000, 0x3fec600000000000, 0x3fec200000000000, 0x3fec000000000000, 0x3febc00000000000, 0x3feba00000000000, 0x3feb600000000000, 0x3feb400000000000, 0x3feb000000000000, 0x3feae00000000000, 0x3feaa00000000000, 0x3fea800000000000, 0x3fea600000000000, 0x3fea200000000000, 0x3fea000000000000, 0x3fe9e00000000000, 0x3fe9a00000000000, 0x3fe9800000000000, 0x3fe9600000000000, 0x3fe9400000000000, 0x3fe9000000000000, 0x3fe8e00000000000, 0x3fe8c00000000000, 0x3fe8a00000000000, 0x3fe8800000000000, 0x3fe8400000000000, 0x3fe8200000000000, 0x3fe8000000000000, 0x3fe7e00000000000, 0x3fe7c00000000000, 0x3fe7a00000000000, 0x3fe7800000000000, 0x3fe7600000000000, 0x3ff7400000000000, 0x3ff7200000000000, 0x3ff7000000000000, 0x3ff6e00000000000, 0x3ff6c00000000000, 0x3ff6a00000000000, 0x3ff6800000000000, 0x3ff6600000000000, 0x3ff6400000000000, 0x3ff6200000000000, 0x3ff6000000000000, 0x3ff5e00000000000, 0x3ff5c00000000000, 0x3ff5a00000000000, 0x3ff5800000000000, 0x3ff5600000000000, 0x3ff5400000000000, 0x3ff5200000000000, 0x3ff5000000000000, 0x3ff5000000000000, 0x3ff4e00000000000, 0x3ff4c00000000000, 0x3ff4a00000000000, 0x3ff4800000000000, 0x3ff4600000000000, 0x3ff4600000000000, 0x3ff4400000000000, 0x3ff4200000000000, 0x3ff4000000000000, 0x3ff3e00000000000, 0x3ff3e00000000000, 0x3ff3c00000000000, 0x3ff3a00000000000, 0x3ff3800000000000, 0x3ff3800000000000, 0x3ff3600000000000, 0x3ff3400000000000, 0x3ff3200000000000, 0x3ff3200000000000, 0x3ff3000000000000, 0x3ff2e00000000000, 0x3ff2e00000000000, 0x3ff2c00000000000, 0x3ff2a00000000000, 0x3ff2a00000000000, 0x3ff2800000000000, 0x3ff2600000000000, 0x3ff2600000000000, 0x3ff2400000000000, 0x3ff2200000000000, 0x3ff2200000000000, 0x3ff2000000000000, 0x3ff1e00000000000, 0x3ff1e00000000000, 0x3ff1c00000000000, 0x3ff1c00000000000, 0x3ff1a00000000000, 0x3ff1800000000000, 0x3ff1800000000000, 0x3ff1600000000000, 0x3ff1600000000000, 0x3ff1400000000000, 0x3ff1200000000000, 0x3ff1200000000000, 0x3ff1000000000000, 0x3ff1000000000000, 0x3ff0e00000000000, 0x3ff0e00000000000, 0x3ff0c00000000000, 0x3ff0a00000000000, 0x3ff0a00000000000, 0x3ff0800000000000, 0x3ff0800000000000, 0x3ff0600000000000, 0x3ff0600000000000, 0x3ff0400000000000, 0x3ff0400000000000, 0x3ff0200000000000, 0x3ff0000000000000, 0x3ff0000000000000]> : tensor<128xui64>
  %17 = stablehlo.reshape %3 : (!d) -> !d1
  %18 = "stablehlo.gather"(%16, %17) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<128xui64>, !d1) -> !d
  %19 = stablehlo.constant dense<128> : !d
  %20 = stablehlo.compare LT, %3, %19, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.constant dense<0> : !d
  %22 = stablehlo.select %20, %18, %21 : !b, !d
  %23 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %24 = stablehlo.constant dense<0x8000000000000000> : !d
  %25 = stablehlo.xor %23, %24 : !d
  %26 = func.call @soft_fma(%22, %11, %25) : (!d, !d, !d) -> !d
  %27 = stablehlo.constant dense<0x3fe62e42fefa3800> : !d
  %28 = stablehlo.constant dense<[0, 0x3f882448a3880000, 0x3f9432a925980000, 0x3f9c63d2ec150000, 0x3fa252f32f8d0000, 0x3fa67c94f2d48000, 0x3fa894aa149f8000, 0x3faccb73cddd8000, 0x3fb08598b59e4000, 0x3fb2aa04a4470000, 0x3fb3bdf5a7d20000, 0x3fb5e95a4d978000, 0x3fb8197e2f410000, 0x3fb9335e5d594000, 0x3fbb6ac88dad4000, 0x3fbda72763844000, 0x3fbec739830a0000, 0x3fc08598b59e4000, 0x3fc1178e8227e000, 0x3fc23d712a49c000, 0x3fc2d1610c868000, 0x3fc3fb45a5992000, 0x3fc4913d8333c000, 0x3fc5bf406b544000, 0x3fc6574ebe8c2000, 0x3fc7898d85444000, 0x3fc823c16551a000, 0x3fc8beafeb390000, 0x3fc9f6c40708a000, 0x3fca93ed3c8ae000, 0x3fcb31d8575bc000, 0x3fcc6ffbc6f00000, 0x3fcd1037f2656000, 0x3fcdb13db0d48000, 0x3fce530effe72000, 0x3fcf991c6cb3c000, 0x3fd01eae5626c000, 0x3fd07138604d6000, 0x3fd0c42d67616000, 0x3fd1178e8227e000, 0x3fd1bf99635a7000, 0x3fd214456d0ec000, 0x3fd269621134e000, 0x3fd2bef07cdc9000, 0x3fd314f1e1d36000, 0x3fd36b6776be1000, 0x3fd3c25277333000, 0x3fd419b423d5f000, 0xbfd7eaf83b82b000, 0xbfd792a55fdd4000, 0xbfd739d7f6bbd000, 0xbfd6e08eaa2ba000, 0xbfd686c81e9b1000, 0xbfd62c82f2b9c000, 0xbfd5d1bdbf581000, 0xbfd5767717456000, 0xbfd51aad872e0000, 0xbfd4be5f95778000, 0xbfd4618bc21c6000, 0xbfd404308686a000, 0xbfd3a64c55694000, 0xbfd347dd9a988000, 0xbfd2e8e2bae12000, 0xbfd2895a13de8000, 0xbfd22941fbcf8000, 0xbfd1c898c169a000, 0xbfd1675cababa000, 0xbfd1675cababa000, 0xbfd1058bf9ae5000, 0xbfd0a324e2739000, 0xbfd0402594b4d000, 0xbfcfb9186d5e4000, 0xbfcef0adcbdc6000, 0xbfcef0adcbdc6000, 0xbfce27076e2b0000, 0xbfcd5c216b4fc000, 0xbfcc8ff7c79aa000, 0xbfcbc286742d8000, 0xbfcbc286742d8000, 0xbfcaf3c94e80c000, 0xbfca23bc1fe2c000, 0xbfc9525a9cf46000, 0xbfc9525a9cf46000, 0xbfc87fa06520c000, 0xbfc7ab890210e000, 0xbfc6d60fe719e000, 0xbfc6d60fe719e000, 0xbfc5ff3070a7a000, 0xbfc526e5e3a1c000, 0xbfc526e5e3a1c000, 0xbfc44d2b6ccb8000, 0xbfc371fc201e8000, 0xbfc371fc201e8000, 0xbfc29552f8200000, 0xbfc1b72ad52f6000, 0xbfc1b72ad52f6000, 0xbfc0d77e7cd08000, 0xbfbfec9131dc0000, 0xbfbfec9131dc0000, 0xbfbe27076e2b0000, 0xbfbc5e548f5bc000, 0xbfbc5e548f5bc000, 0xbfba926d3a4ac000, 0xbfba926d3a4ac000, 0xbfb8c345d6318000, 0xbfb6f0d28ae58000, 0xbfb6f0d28ae58000, 0xbfb51b073f060000, 0xbfb51b073f060000, 0xbfb341d7961bc000, 0xbfb16536eea38000, 0xbfb16536eea38000, 0xbfaf0a30c0118000, 0xbfaf0a30c0118000, 0xbfab42dd71198000, 0xbfab42dd71198000, 0xbfa77458f6330000, 0xbfa39e87b9fe8000, 0xbfa39e87b9fe8000, 0xbf9f829b0e780000, 0xbf9f829b0e780000, 0xbf97b91b07d60000, 0xbf97b91b07d60000, 0xbf8fc0a8b0fc0000, 0xbf8fc0a8b0fc0000, 0xbf7fe02a6b100000, 0, 0]> : tensor<128xui64>
  %29 = stablehlo.reshape %3 : (!d) -> !d1
  %30 = "stablehlo.gather"(%28, %29) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<128xui64>, !d1) -> !d
  %31 = stablehlo.compare LT, %3, %19, UNSIGNED : (!d, !d) -> !b
  %32 = stablehlo.select %31, %30, %21 : !b, !d
  %33 = func.call @soft_fma(%15, %27, %32) : (!d, !d, !d) -> !d
  %34 = stablehlo.constant dense<0x3d2ef35793c76730> : !d
  %35 = stablehlo.constant dense<[0, 0x3d34554412c584e0, 0x3d098139928637fe, 0xbd35439ce030a687, 0x3d283e9ae021b67b, 0x3d3dac20827cca0c, 0x3d39a19a8be97661, 0x3d3965c36e09f5fe, 0xbd17e5dd7009902c, 0x3d37a48ba8b1cb41, 0xbd319bd0ad125895, 0x3d31cb7ce1d17171, 0xbd3c0fe460d20041, 0x3d23115c3abd47da, 0x3d3b1bdff50225c7, 0x3d1a89401fa71733, 0x3d311fcba80cdd10, 0xbd27e5dd7009902c, 0x3d21ef78ce2d07f2, 0x3d100d238fd3df5c, 0x3d039d6ccb81b4a1, 0x3d319713c0cae559, 0xbd353e43558124c4, 0xbd127023eb68981c, 0xbd398c1d34f0f462, 0x3d38e67be3dbaf3f, 0x3d1e0ddb9a631e83, 0xbd073d54aae92cd1, 0xbd3337d94bcd3f43, 0xbd28724350562169, 0x3d3c794e562a63cb, 0x3d3ee138d3a69d43, 0xbd084a7e75b6f6e4, 0x3d32806a847527e6, 0xbd3fdbdbb13f7c18, 0xbd390d04cd7cc834, 0x3d3a43dcfade85ae, 0xbd3e76324e912b17, 0x3d27188b163ceae9, 0x3d31ef78ce2d07f2, 0xbd31ac89575c2125, 0xbd3caf0428b728a3, 0xbd31b61f10522625, 0x3d2a9cfa4a5004f4, 0xbd28e27ad3213cb8, 0x3d116ecdb0f177c8, 0x3d183b54b606bd5c, 0xbd3ce379226de3ec, 0x3cee4da62d0c25ad, 0xbd3e89f057691fea, 0xbcba7389314feb50, 0xbd1e38c139318d71, 0xbd32bb110af84054, 0xbd3e54bdbd7c8a98, 0x3d38d6bdc9c7c238, 0x3d364ead9524d7ca, 0x3d3f4bd8db0a7cc1, 0x3d3d7c92cd9ad824, 0x3d13d82f484c84cc, 0xbd3f8ef43049f7d3, 0xbd37a71cbcd735d0, 0x3d25594dd4c58092, 0x3d267b1e99b72bd8, 0xbd3a8d7ad24c13f0, 0x3d3a6976f5eb0963, 0x3d381410e5c62aff, 0xbd38380e731f55c4, 0xbd38380e731f55c4, 0x3d34ab9d817d52cd, 0xbd0c6bee7ef4030e, 0xbcf036b89ef42d7f, 0x3d0d572aab993c87, 0x3d2b26b79c86af24, 0x3d2b26b79c86af24, 0x3d3a342c2af0003c, 0x3d21ba91bbca681b, 0x3d27794f689f8434, 0xbd39ac53f39d121c, 0xbd39ac53f39d121c, 0x3cba4e633fcd9066, 0x3d3539cd91dc9f0b, 0x3d3297137d9f158f, 0x3d3297137d9f158f, 0xbd322120401202fc, 0x3d2bdb9072534a58, 0x3d3bc6e557134767, 0x3d3bc6e557134767, 0x3d38586f183bebf2, 0x3d3790ba37fc5238, 0x3d3790ba37fc5238, 0x3d170cc16135783c, 0xbd3ee8779b2d8abc, 0xbd3ee8779b2d8abc, 0x3d35b967f4471dfc, 0xbd2e80a41811a396, 0xbd2e80a41811a396, 0xbd3cb2cd2ee2f482, 0x3d354555d1ae6607, 0x3d354555d1ae6607, 0x3d2a342c2af0003c, 0xbd1d0c57585fbe06, 0xbd1d0c57585fbe06, 0xbd3563650bd22a9c, 0xbd3563650bd22a9c, 0xbd3b20f5acb42a66, 0x3d34b4641b664613, 0x3d34b4641b664613, 0xbd383f69278e686a, 0xbd383f69278e686a, 0xbd31d09299837610, 0x3d147c5e768fa309, 0x3d147c5e768fa309, 0x3d2d599e83368e91, 0x3d2d599e83368e91, 0x3d1c827ae5d6704c, 0x3d1c827ae5d6704c, 0x3d3181dce586af09, 0xbd3eafd480ad9015, 0xbd3eafd480ad9015, 0xbd2980267c7e09e4, 0xbd2980267c7e09e4, 0x3d33b955b602ace4, 0x3d33b955b602ace4, 0xbcdf1e7cf6d3a69c, 0xbcdf1e7cf6d3a69c, 0xbd19e23f0dda40e4, 0, 0]> : tensor<128xui64>
  %36 = stablehlo.reshape %3 : (!d) -> !d1
  %37 = "stablehlo.gather"(%35, %36) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<128xui64>, !d1) -> !d
  %38 = stablehlo.compare LT, %3, %19, UNSIGNED : (!d, !d) -> !b
  %39 = stablehlo.select %38, %37, %21 : !b, !d
  %40 = func.call @soft_fma(%15, %34, %39) : (!d, !d, !d) -> !d
  return %33, %40, %26 : !d, !d, !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln_tail(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %4 = func.call @soft_fma(%arg0, %2, %3) : (!d, !d, !d) -> !d
  %5 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %6 = stablehlo.xor %5, %1 : !d
  %7 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %8 = func.call @soft_fma(%arg0, %6, %7) : (!d, !d, !d) -> !d
  %9 = stablehlo.constant dense<0x3fc0000000000000> : !d
  %10 = stablehlo.xor %9, %1 : !d
  %11 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %12 = func.call @soft_fma(%arg0, %10, %11) : (!d, !d, !d) -> !d
  %13 = stablehlo.constant dense<0x3fb999999999999a> : !d
  %14 = stablehlo.xor %13, %1 : !d
  %15 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %16 = func.call @soft_fma(%arg0, %14, %15) : (!d, !d, !d) -> !d
  %17 = func.call @soft_mul(%arg1, %arg1) : (!d, !d) -> !d
  %18 = func.call @soft_fma(%arg1, %16, %12) : (!d, !d, !d) -> !d
  %19 = func.call @soft_fma(%arg1, %8, %4) : (!d, !d, !d) -> !d
  %20 = func.call @soft_fma(%17, %18, %19) : (!d, !d, !d) -> !d
  return %20 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_ln(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0:3 = func.call @asif_m64_ln_reduce(%arg0, %arg1) : (!d, !d) -> (!d, !d, !d)
  %1:2 = func.call @asif_m64_two_prod(%0#2, %0#2) : (!d, !d) -> (!d, !d)
  %2:2 = func.call @asif_m64_fast_two_sum(%0#0, %0#2) : (!d, !d) -> (!d, !d)
  %3 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %4 = func.call @soft_mul(%1#0, %3) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x8000000000000000> : !d
  %6 = stablehlo.xor %4, %5 : !d
  %7:2 = func.call @asif_m64_fast_two_sum(%2#0, %6) : (!d, !d) -> (!d, !d)
  %8 = func.call @asif_m64_ln_tail(%0#2, %1#0) : (!d, !d) -> !d
  %9 = func.call @soft_mul(%0#2, %1#0) : (!d, !d) -> !d
  %10 = func.call @soft_add(%2#1, %7#1) : (!d, !d) -> !d
  %11 = func.call @soft_mul(%1#1, %3) : (!d, !d) -> !d
  %12 = func.call @soft_sub(%0#1, %11) : (!d, !d) -> !d
  %13 = func.call @soft_add(%10, %12) : (!d, !d) -> !d
  %14 = func.call @soft_fma(%9, %8, %13) : (!d, !d, !d) -> !d
  %15:2 = func.call @asif_m64_fast_two_sum(%7#0, %14) : (!d, !d) -> (!d, !d)
  return %15#0, %15#1 : !d, !d
}
"#

end AsIf.TPU.HLO
