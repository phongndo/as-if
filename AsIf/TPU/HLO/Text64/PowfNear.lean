import AsIf.Math64.Source.PowfNear
import AsIf.TPU.HLO.Bounds
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Limbs

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_split32(%arg0: !w) -> (!d, !w) {
  %0 = stablehlo.constant dense<23> : !w
  %1 = stablehlo.shift_right_logical %arg0, %0 : !w
  %2 = stablehlo.constant dense<0x7fffff> : !w
  %3 = stablehlo.and %arg0, %2 : !w
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.convert %3 : (!w) -> !d
  %7 = stablehlo.constant dense<0xffffff6b> : !w
  %8 = stablehlo.constant dense<0x800000> : !w
  %9 = stablehlo.or %3, %8 : !w
  %10 = stablehlo.convert %9 : (!w) -> !d
  %11 = stablehlo.constant dense<150> : !w
  %12 = stablehlo.subtract %1, %11 : !w
  %13 = stablehlo.select %5, %6, %10 : !b, !d
  %14 = stablehlo.select %5, %7, %12 : !b, !w
  return %13, %14 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_powf_tie(%arg0: !d, %arg1: !w, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !w {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.select %2, %1, %arg0 : !b, !d
  %4 = stablehlo.subtract %0, %3 : !d
  %5 = stablehlo.and %3, %4 : !d
  %6 = stablehlo.constant dense<63> : !d
  %7 = stablehlo.count_leading_zeros %5 : !d
  %8 = stablehlo.subtract %6, %7 : !d
  %9 = stablehlo.convert %8 : (!d) -> !w
  %10 = stablehlo.compare EQ, %arg3, %0, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.select %10, %1, %arg3 : !b, !d
  %12 = stablehlo.subtract %0, %11 : !d
  %13 = stablehlo.and %11, %12 : !d
  %14 = stablehlo.count_leading_zeros %13 : !d
  %15 = stablehlo.subtract %6, %14 : !d
  %16 = stablehlo.convert %15 : (!d) -> !w
  %17 = stablehlo.convert %9 : (!w) -> !d
  %18 = stablehlo.shift_right_logical %arg0, %17 : !d
  %19 = stablehlo.convert %16 : (!w) -> !d
  %20 = stablehlo.shift_right_logical %arg3, %19 : !d
  %21 = stablehlo.add %arg1, %9 : !w
  %22 = stablehlo.add %arg4, %16 : !w
  %23 = stablehlo.constant dense<8> : !w
  %24 = stablehlo.bitcast_convert %23 : (!w) -> !s
  %25 = stablehlo.bitcast_convert %22 : (!w) -> !s
  %26 = stablehlo.compare LT, %24, %25, SIGNED : (!s, !s) -> !b
  %27 = stablehlo.constant dense<0xfffffff9> : !w
  %28 = stablehlo.bitcast_convert %22 : (!w) -> !s
  %29 = stablehlo.bitcast_convert %27 : (!w) -> !s
  %30 = stablehlo.compare LT, %28, %29, SIGNED : (!s, !s) -> !b
  %31 = stablehlo.or %26, %30 : !b
  %32 = stablehlo.constant dense<0> : !w
  %33 = stablehlo.bitcast_convert %32 : (!w) -> !s
  %34 = stablehlo.bitcast_convert %22 : (!w) -> !s
  %35 = stablehlo.compare LT, %33, %34, SIGNED : (!s, !s) -> !b
  %36 = stablehlo.convert %22 : (!w) -> !d
  %37 = stablehlo.shift_left %20, %36 : !d
  %38 = stablehlo.select %35, %37, %20 : !b, !d
  %39 = stablehlo.bitcast_convert %32 : (!w) -> !s
  %40 = stablehlo.bitcast_convert %22 : (!w) -> !s
  %41 = stablehlo.compare LT, %39, %40, SIGNED : (!s, !s) -> !b
  %42 = stablehlo.subtract %32, %22 : !w
  %43 = stablehlo.select %41, %32, %42 : !b, !w
  %44 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %45 = stablehlo.convert %44 : (!s) -> !l
  %46 = stablehlo.bitcast_convert %45 : (!l) -> !d
  %47 = stablehlo.multiply %46, %38 : !d
  %48 = stablehlo.bitcast_convert %arg6 : (!w) -> !s
  %49 = stablehlo.convert %48 : (!s) -> !l
  %50 = stablehlo.bitcast_convert %49 : (!l) -> !d
  %51 = stablehlo.convert %43 : (!w) -> !d
  %52 = stablehlo.shift_left %1, %51 : !d
  %53 = stablehlo.multiply %50, %52 : !d
  %54 = stablehlo.compare NE, %arg2, %32, UNSIGNED : (!w, !w) -> !b
  %55 = stablehlo.subtract %0, %47 : !d
  %56 = stablehlo.select %54, %55, %47 : !b, !d
  %57 = stablehlo.compare NE, %56, %53, UNSIGNED : (!d, !d) -> !b
  %58 = stablehlo.compare EQ, %18, %1, UNSIGNED : (!d, !d) -> !b
  %59 = stablehlo.compare EQ, %arg5, %1, UNSIGNED : (!d, !d) -> !b
  %60 = stablehlo.convert %59 : (!b) -> !w
  %61 = stablehlo.compare NE, %arg2, %32, UNSIGNED : (!w, !w) -> !b
  %62 = stablehlo.constant dense<16> : !d
  %63 = stablehlo.compare LT, %62, %38, UNSIGNED : (!d, !d) -> !b
  %64 = stablehlo.or %61, %63 : !b
  %65 = stablehlo.constant dense<3> : !w
  %66 = stablehlo.bitcast_convert %65 : (!w) -> !s
  %67 = stablehlo.bitcast_convert %43 : (!w) -> !s
  %68 = stablehlo.compare LT, %66, %67, SIGNED : (!s, !s) -> !b
  %69 = stablehlo.or %64, %68 : !b
  %70 = stablehlo.constant dense<0> : tensor<i32>
  %71 = stablehlo.constant dense<1> : tensor<i32>
  %72 = stablehlo.constant dense<16> : tensor<i32>
  %73:10 = stablehlo.while(%s73_0 = %70, %s73_1 = %32, %s73_2 = %1, %s73_3 = %0, %s73_4 = %0, %s73_5 = %0, %s73_6 = %0, %s73_7 = %0, %s73_8 = %0, %s73_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %74 = stablehlo.compare LT, %s73_0, %72, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %74 : tensor<i1>
  } do {
    %75:9 = func.call @asif_m64_mul_limb_8(%s73_2, %s73_3, %s73_4, %s73_5, %s73_6, %s73_7, %s73_8, %s73_9, %18) : (!d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d)
    %76 = stablehlo.convert %s73_1 : (!w) -> !d
    %77 = stablehlo.compare LT, %76, %38, UNSIGNED : (!d, !d) -> !b
    %78 = stablehlo.select %77, %75#1, %s73_2 : !b, !d
    %79 = stablehlo.select %77, %75#2, %s73_3 : !b, !d
    %80 = stablehlo.select %77, %75#3, %s73_4 : !b, !d
    %81 = stablehlo.select %77, %75#4, %s73_5 : !b, !d
    %82 = stablehlo.select %77, %75#5, %s73_6 : !b, !d
    %83 = stablehlo.select %77, %75#6, %s73_7 : !b, !d
    %84 = stablehlo.select %77, %75#7, %s73_8 : !b, !d
    %85 = stablehlo.select %77, %75#8, %s73_9 : !b, !d
    %86 = stablehlo.add %s73_0, %71 : tensor<i32>
    %87 = stablehlo.constant dense<1> : !w
    %88 = stablehlo.add %s73_1, %87 : !w
    stablehlo.return %86, %88, %78, %79, %80, %81, %82, %83, %84, %85 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %89 = stablehlo.convert %43 : (!w) -> !d
  %90 = stablehlo.shift_left %1, %89 : !d
  %91 = stablehlo.constant dense<8> : tensor<i32>
  %92:10 = stablehlo.while(%s92_0 = %70, %s92_1 = %32, %s92_2 = %1, %s92_3 = %0, %s92_4 = %0, %s92_5 = %0, %s92_6 = %0, %s92_7 = %0, %s92_8 = %0, %s92_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %93 = stablehlo.compare LT, %s92_0, %91, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %93 : tensor<i1>
  } do {
    %94:9 = func.call @asif_m64_mul_limb_8(%s92_2, %s92_3, %s92_4, %s92_5, %s92_6, %s92_7, %s92_8, %s92_9, %arg5) : (!d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d)
    %95 = stablehlo.convert %s92_1 : (!w) -> !d
    %96 = stablehlo.compare LT, %95, %90, UNSIGNED : (!d, !d) -> !b
    %97 = stablehlo.select %96, %94#1, %s92_2 : !b, !d
    %98 = stablehlo.select %96, %94#2, %s92_3 : !b, !d
    %99 = stablehlo.select %96, %94#3, %s92_4 : !b, !d
    %100 = stablehlo.select %96, %94#4, %s92_5 : !b, !d
    %101 = stablehlo.select %96, %94#5, %s92_6 : !b, !d
    %102 = stablehlo.select %96, %94#6, %s92_7 : !b, !d
    %103 = stablehlo.select %96, %94#7, %s92_8 : !b, !d
    %104 = stablehlo.select %96, %94#8, %s92_9 : !b, !d
    %105 = stablehlo.add %s92_0, %71 : tensor<i32>
    %106 = stablehlo.constant dense<1> : !w
    %107 = stablehlo.add %s92_1, %106 : !w
    stablehlo.return %105, %107, %97, %98, %99, %100, %101, %102, %103, %104 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %108:3 = stablehlo.while(%s108_0 = %70, %s108_1 = %32, %s108_2 = %0) : tensor<i32>, !w, !d
  cond {
    %109 = stablehlo.compare LT, %s108_0, %91, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %109 : tensor<i1>
  } do {
    %110 = stablehlo.compare EQ, %s108_1, %32, UNSIGNED : (!w, !w) -> !b
    %111 = stablehlo.select %110, %73#2, %0 : !b, !d
    %112 = stablehlo.constant dense<1> : !w
    %113 = stablehlo.compare EQ, %s108_1, %112, UNSIGNED : (!w, !w) -> !b
    %114 = stablehlo.select %113, %73#3, %111 : !b, !d
    %115 = stablehlo.constant dense<2> : !w
    %116 = stablehlo.compare EQ, %s108_1, %115, UNSIGNED : (!w, !w) -> !b
    %117 = stablehlo.select %116, %73#4, %114 : !b, !d
    %118 = stablehlo.compare EQ, %s108_1, %65, UNSIGNED : (!w, !w) -> !b
    %119 = stablehlo.select %118, %73#5, %117 : !b, !d
    %120 = stablehlo.constant dense<4> : !w
    %121 = stablehlo.compare EQ, %s108_1, %120, UNSIGNED : (!w, !w) -> !b
    %122 = stablehlo.select %121, %73#6, %119 : !b, !d
    %123 = stablehlo.constant dense<5> : !w
    %124 = stablehlo.compare EQ, %s108_1, %123, UNSIGNED : (!w, !w) -> !b
    %125 = stablehlo.select %124, %73#7, %122 : !b, !d
    %126 = stablehlo.constant dense<6> : !w
    %127 = stablehlo.compare EQ, %s108_1, %126, UNSIGNED : (!w, !w) -> !b
    %128 = stablehlo.select %127, %73#8, %125 : !b, !d
    %129 = stablehlo.constant dense<7> : !w
    %130 = stablehlo.compare EQ, %s108_1, %129, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %73#9, %128 : !b, !d
    %132 = stablehlo.compare EQ, %s108_1, %32, UNSIGNED : (!w, !w) -> !b
    %133 = stablehlo.select %132, %92#2, %0 : !b, !d
    %134 = stablehlo.compare EQ, %s108_1, %112, UNSIGNED : (!w, !w) -> !b
    %135 = stablehlo.select %134, %92#3, %133 : !b, !d
    %136 = stablehlo.compare EQ, %s108_1, %115, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %92#4, %135 : !b, !d
    %138 = stablehlo.compare EQ, %s108_1, %65, UNSIGNED : (!w, !w) -> !b
    %139 = stablehlo.select %138, %92#5, %137 : !b, !d
    %140 = stablehlo.compare EQ, %s108_1, %120, UNSIGNED : (!w, !w) -> !b
    %141 = stablehlo.select %140, %92#6, %139 : !b, !d
    %142 = stablehlo.compare EQ, %s108_1, %123, UNSIGNED : (!w, !w) -> !b
    %143 = stablehlo.select %142, %92#7, %141 : !b, !d
    %144 = stablehlo.compare EQ, %s108_1, %126, UNSIGNED : (!w, !w) -> !b
    %145 = stablehlo.select %144, %92#8, %143 : !b, !d
    %146 = stablehlo.compare EQ, %s108_1, %129, UNSIGNED : (!w, !w) -> !b
    %147 = stablehlo.select %146, %92#9, %145 : !b, !d
    %148 = stablehlo.xor %131, %147 : !d
    %149 = stablehlo.or %s108_2, %148 : !d
    %150 = stablehlo.add %s108_0, %71 : tensor<i32>
    %151 = stablehlo.add %s108_1, %112 : !w
    stablehlo.return %150, %151, %149 : tensor<i32>, !w, !d
  }
  %152 = stablehlo.compare EQ, %108#2, %0, UNSIGNED : (!d, !d) -> !b
  %153 = stablehlo.convert %152 : (!b) -> !w
  %154 = stablehlo.select %69, %32, %153 : !b, !w
  %155 = stablehlo.select %58, %60, %154 : !b, !w
  %156 = stablehlo.select %57, %32, %155 : !b, !w
  %157 = stablehlo.select %31, %32, %156 : !b, !w
  return %157 : !w
}
"# using powf_tie_steps

hlo_lift Text64 r#"func.func private @asif_m64_powf_near_0(%arg0: !w, %arg1: !w, %arg2: !w) -> (!b, !w) {
  %0:2 = func.call @asif_m64_split32(%arg1) : (!w) -> (!d, !w)
  %1 = stablehlo.constant dense<0x7fffffff> : !w
  %2 = stablehlo.and %arg2, %1 : !w
  %3:2 = func.call @asif_m64_split32(%2) : (!w) -> (!d, !w)
  %4 = stablehlo.constant dense<40> : !w
  %5 = stablehlo.bitcast_convert %4 : (!w) -> !s
  %6 = stablehlo.bitcast_convert %3#1 : (!w) -> !s
  %7 = stablehlo.compare LT, %5, %6, SIGNED : (!s, !s) -> !b
  %8:2 = func.call @asif_m64_split32(%arg0) : (!w) -> (!d, !w)
  %9 = stablehlo.constant dense<2> : !d
  %10 = stablehlo.multiply %9, %8#0 : !d
  %11 = stablehlo.constant dense<1> : !d
  %12 = stablehlo.add %10, %11 : !d
  %13 = stablehlo.constant dense<1> : !w
  %14 = stablehlo.subtract %8#1, %13 : !w
  %15 = stablehlo.constant dense<31> : !w
  %16 = stablehlo.shift_right_logical %arg2, %15 : !w
  %17 = func.call @asif_m64_powf_tie(%0#0, %0#1, %16, %3#0, %3#1, %12, %14) : (!d, !w, !w, !d, !w, !d, !w) -> !w
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.and %arg0, %13 : !w
  %21 = stablehlo.add %arg0, %20 : !w
  %22 = stablehlo.constant dense<true> : !b
  %23 = stablehlo.constant dense<false> : !b
  %24 = stablehlo.select %19, %22, %23 : !b, !b
  %25 = stablehlo.select %7, %arg0, %21 : !b, !w
  %26 = stablehlo.select %7, %22, %24 : !b, !b
  return %26, %25 : !b, !w
}
"#

end AsIf.TPU.HLO
