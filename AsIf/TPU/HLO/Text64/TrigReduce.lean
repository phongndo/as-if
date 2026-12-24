import AsIf.Math64.Source.TrigReduce
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Base
import AsIf.TPU.HLO.Text64.Soft64
import AsIf.TPU.HLO.Text64.Words

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_turn_bits(%arg0: !w, %arg1: !w) -> !d {
  %0 = stablehlo.constant dense<[0, 0, 0xa2f9836e4e441529, 0xfc2757d1f534ddc0, 0xdb6295993c439041, 0xfe5163abdebbc561, 0xb7246e3a424dd2e0, 0x6492eea09d1921c, 0xfe1deb1cb129a73e, 0xe88235f52ebb4484, 0xe99c7026b45f7e41, 0x3991d639835339f4, 0x9c845f8bbdf9283b, 0x1ff897ffde05980f, 0xef2f118b5a0a6d1f, 0x6d367ecf27cb09b7, 0x4f463f669e5fea2d, 0x7527bac7ebe5f17b, 0x3d0739f78a5292ea, 0x6bfb5fb11f8d5d08, 0x56033046fc7b6bab]> : tensor<21xui64>
  %1 = stablehlo.reshape %arg0 : (!w) -> !w1
  %2 = "stablehlo.gather"(%0, %1) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<21xui64>, !w1) -> !d
  %3 = stablehlo.constant dense<21> : !w
  %4 = stablehlo.compare LT, %arg0, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0> : !d
  %6 = stablehlo.select %4, %2, %5 : !b, !d
  %7 = stablehlo.convert %arg1 : (!w) -> !d
  %8 = stablehlo.shift_left %6, %7 : !d
  %9 = stablehlo.constant dense<1> : !w
  %10 = stablehlo.add %arg0, %9 : !w
  %11 = stablehlo.reshape %10 : (!w) -> !w1
  %12 = "stablehlo.gather"(%0, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<21xui64>, !w1) -> !d
  %13 = stablehlo.compare LT, %10, %3, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.select %13, %12, %5 : !b, !d
  %15 = stablehlo.constant dense<1> : !d
  %16 = stablehlo.shift_right_logical %14, %15 : !d
  %17 = stablehlo.constant dense<63> : !w
  %18 = stablehlo.subtract %17, %arg1 : !w
  %19 = stablehlo.convert %18 : (!w) -> !d
  %20 = stablehlo.shift_right_logical %16, %19 : !d
  %21 = stablehlo.or %8, %20 : !d
  return %21 : !d
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_quarter_turns(%arg0: !w, %arg1: !d) -> (!d, !d, !w, !w) {
  %0 = stablehlo.constant dense<0xfffffffffffff> : !d
  %1 = stablehlo.and %arg1, %0 : !d
  %2 = stablehlo.constant dense<0x10000000000000> : !d
  %3 = stablehlo.or %1, %2 : !d
  %4 = stablehlo.constant dense<52> : !d
  %5 = stablehlo.shift_right_logical %arg1, %4 : !d
  %6 = stablehlo.convert %5 : (!d) -> !w
  %7 = stablehlo.constant dense<949> : !w
  %8 = stablehlo.subtract %6, %7 : !w
  %9 = stablehlo.constant dense<64> : !w
  %10 = stablehlo.divide %8, %9 : !w
  %11 = stablehlo.remainder %8, %9 : !w
  %12 = stablehlo.constant dense<0> : !d
  %13 = stablehlo.constant dense<2> : !w
  %14 = stablehlo.add %10, %13 : !w
  %15 = func.call @asif_m64_turn_bits(%14, %11) : (!w, !w) -> !d
  %16:2 = func.call @u64_mul_wide(%3, %15) : (!d, !d) -> (!d, !d)
  %17 = stablehlo.constant dense<1> : !w
  %18 = stablehlo.add %10, %17 : !w
  %19 = func.call @asif_m64_turn_bits(%18, %11) : (!w, !w) -> !d
  %20:2 = func.call @u64_mul_wide(%3, %19) : (!d, !d) -> (!d, !d)
  %21:2 = func.call @u128_add(%20#0, %20#1, %12, %16#0) : (!d, !d, !d, !d) -> (!d, !d)
  %22 = func.call @asif_m64_turn_bits(%10, %11) : (!w, !w) -> !d
  %23 = stablehlo.multiply %3, %22 : !d
  %24 = stablehlo.add %23, %21#0 : !d
  %25 = stablehlo.constant dense<62> : !d
  %26 = stablehlo.shift_right_logical %24, %25 : !d
  %27 = stablehlo.convert %26 : (!d) -> !w
  %28 = stablehlo.add %27, %arg0 : !w
  %29 = stablehlo.and %28, %17 : !w
  %30 = stablehlo.constant dense<0> : !w
  %31 = stablehlo.compare NE, %29, %30, UNSIGNED : (!w, !w) -> !b
  %32 = stablehlo.constant dense<0xffffffffffffffff> : !d
  %33 = stablehlo.select %31, %32, %12 : !b, !d
  %34 = stablehlo.xor %24, %33 : !d
  %35 = stablehlo.constant dense<0x3fffffffffffffff> : !d
  %36 = stablehlo.and %34, %35 : !d
  %37 = stablehlo.xor %21#1, %33 : !d
  %38 = stablehlo.xor %16#1, %33 : !d
  %39 = stablehlo.constant dense<0x20000000000000> : !d
  %40 = stablehlo.add %36, %39 : !d
  %41 = stablehlo.constant dense<54> : !d
  %42 = stablehlo.shift_right_logical %40, %41 : !d
  %43 = stablehlo.shift_left %42, %41 : !d
  %44 = stablehlo.subtract %36, %43 : !d
  %45 = func.call @soft_of_i64(%44) : (!d) -> !d
  %46 = stablehlo.constant dense<0x3c10000000000000> : !d
  %47 = func.call @soft_mul(%45, %46) : (!d, !d) -> !d
  %48 = stablehlo.constant dense<32> : !d
  %49 = stablehlo.shift_right_logical %37, %48 : !d
  %50 = func.call @soft_of_u64(%49) : (!d) -> !d
  %51 = stablehlo.constant dense<0x3a10000000000000> : !d
  %52 = func.call @soft_mul(%50, %51) : (!d, !d) -> !d
  %53 = stablehlo.shift_left %37, %48 : !d
  %54 = stablehlo.shift_right_logical %38, %48 : !d
  %55 = stablehlo.or %53, %54 : !d
  %56 = func.call @soft_of_u64(%55) : (!d) -> !d
  %57 = stablehlo.constant dense<0x3610000000000000> : !d
  %58 = func.call @soft_mul(%56, %57) : (!d, !d) -> !d
  %59:2 = func.call @asif_m64_fast_two_sum(%47, %52) : (!d, !d) -> (!d, !d)
  %60 = func.call @soft_add(%59#1, %58) : (!d, !d) -> !d
  %61:2 = func.call @asif_m64_fast_two_sum(%59#0, %60) : (!d, !d) -> (!d, !d)
  %62 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %63:2 = func.call @asif_m64_two_prod(%61#0, %62) : (!d, !d) -> (!d, !d)
  %64 = stablehlo.constant dense<0x3c91a62633145c07> : !d
  %65 = func.call @soft_fma(%61#1, %62, %63#1) : (!d, !d, !d) -> !d
  %66 = func.call @soft_fma(%61#0, %64, %65) : (!d, !d, !d) -> !d
  %67 = stablehlo.convert %42 : (!d) -> !w
  %68 = stablehlo.constant dense<3> : !w
  %69 = stablehlo.and %28, %68 : !w
  return %63#0, %66, %67, %69 : !d, !d, !w, !w
}
"#

end AsIf.TPU.HLO
