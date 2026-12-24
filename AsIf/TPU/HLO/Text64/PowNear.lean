import AsIf.Math64.Source.PowNear
import AsIf.TPU.HLO.Bounds
import AsIf.TPU.HLO.Exec
import AsIf.TPU.HLO.Text64.Limbs

/-! Written by `tools/hlo_lean.py` from `kernels/tpu/hlo/math64.mlir`. Do not edit. -/

set_option maxRecDepth 100000

namespace AsIf.TPU.HLO

hlo_lift Text64 r#"func.func private @asif_m64_split64(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.constant dense<0xfffffffffffff> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0> : !d
  %5 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0xfffffbce> : !w
  %7 = stablehlo.constant dense<0x10000000000000> : !d
  %8 = stablehlo.or %3, %7 : !d
  %9 = stablehlo.convert %1 : (!d) -> !w
  %10 = stablehlo.constant dense<1075> : !w
  %11 = stablehlo.subtract %9, %10 : !w
  %12 = stablehlo.select %5, %3, %8 : !b, !d
  %13 = stablehlo.select %5, %6, %11 : !b, !w
  return %12, %13 : !d, !w
}
"#

hlo_lift Text64 r#"func.func private @asif_m64_pow_tie(%arg0: !d, %arg1: !w, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !w {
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
  %23 = stablehlo.constant dense<10> : !w
  %24 = stablehlo.bitcast_convert %23 : (!w) -> !s
  %25 = stablehlo.bitcast_convert %22 : (!w) -> !s
  %26 = stablehlo.compare LT, %24, %25, SIGNED : (!s, !s) -> !b
  %27 = stablehlo.constant dense<0xfffffff6> : !w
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
  %44 = stablehlo.constant dense<1075> : !d
  %45 = stablehlo.compare LT, %44, %38, UNSIGNED : (!d, !d) -> !b
  %46 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %47 = stablehlo.convert %46 : (!s) -> !l
  %48 = stablehlo.bitcast_convert %47 : (!l) -> !d
  %49 = stablehlo.multiply %48, %38 : !d
  %50 = stablehlo.bitcast_convert %arg6 : (!w) -> !s
  %51 = stablehlo.convert %50 : (!s) -> !l
  %52 = stablehlo.bitcast_convert %51 : (!l) -> !d
  %53 = stablehlo.convert %43 : (!w) -> !d
  %54 = stablehlo.shift_left %1, %53 : !d
  %55 = stablehlo.multiply %52, %54 : !d
  %56 = stablehlo.compare NE, %arg2, %32, UNSIGNED : (!w, !w) -> !b
  %57 = stablehlo.subtract %0, %49 : !d
  %58 = stablehlo.select %56, %57, %49 : !b, !d
  %59 = stablehlo.compare NE, %58, %55, UNSIGNED : (!d, !d) -> !b
  %60 = stablehlo.compare EQ, %18, %1, UNSIGNED : (!d, !d) -> !b
  %61 = stablehlo.compare EQ, %arg5, %1, UNSIGNED : (!d, !d) -> !b
  %62 = stablehlo.convert %61 : (!b) -> !w
  %63 = stablehlo.compare NE, %arg2, %32, UNSIGNED : (!w, !w) -> !b
  %64 = stablehlo.constant dense<34> : !d
  %65 = stablehlo.compare LT, %64, %38, UNSIGNED : (!d, !d) -> !b
  %66 = stablehlo.or %63, %65 : !b
  %67 = stablehlo.constant dense<5> : !w
  %68 = stablehlo.bitcast_convert %67 : (!w) -> !s
  %69 = stablehlo.bitcast_convert %43 : (!w) -> !s
  %70 = stablehlo.compare LT, %68, %69, SIGNED : (!s, !s) -> !b
  %71 = stablehlo.or %66, %70 : !b
  %72 = stablehlo.constant dense<0> : tensor<i32>
  %73 = stablehlo.constant dense<1> : tensor<i32>
  %74 = stablehlo.constant dense<34> : tensor<i32>
  %75:34 = stablehlo.while(%s75_0 = %72, %s75_1 = %32, %s75_2 = %1, %s75_3 = %0, %s75_4 = %0, %s75_5 = %0, %s75_6 = %0, %s75_7 = %0, %s75_8 = %0, %s75_9 = %0, %s75_10 = %0, %s75_11 = %0, %s75_12 = %0, %s75_13 = %0, %s75_14 = %0, %s75_15 = %0, %s75_16 = %0, %s75_17 = %0, %s75_18 = %0, %s75_19 = %0, %s75_20 = %0, %s75_21 = %0, %s75_22 = %0, %s75_23 = %0, %s75_24 = %0, %s75_25 = %0, %s75_26 = %0, %s75_27 = %0, %s75_28 = %0, %s75_29 = %0, %s75_30 = %0, %s75_31 = %0, %s75_32 = %0, %s75_33 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %76 = stablehlo.compare LT, %s75_0, %74, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %76 : tensor<i1>
  } do {
    %77:33 = func.call @asif_m64_mul_limb_32(%s75_2, %s75_3, %s75_4, %s75_5, %s75_6, %s75_7, %s75_8, %s75_9, %s75_10, %s75_11, %s75_12, %s75_13, %s75_14, %s75_15, %s75_16, %s75_17, %s75_18, %s75_19, %s75_20, %s75_21, %s75_22, %s75_23, %s75_24, %s75_25, %s75_26, %s75_27, %s75_28, %s75_29, %s75_30, %s75_31, %s75_32, %s75_33, %18) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
    %78 = stablehlo.convert %s75_1 : (!w) -> !d
    %79 = stablehlo.compare LT, %78, %38, UNSIGNED : (!d, !d) -> !b
    %80 = stablehlo.select %79, %77#1, %s75_2 : !b, !d
    %81 = stablehlo.select %79, %77#2, %s75_3 : !b, !d
    %82 = stablehlo.select %79, %77#3, %s75_4 : !b, !d
    %83 = stablehlo.select %79, %77#4, %s75_5 : !b, !d
    %84 = stablehlo.select %79, %77#5, %s75_6 : !b, !d
    %85 = stablehlo.select %79, %77#6, %s75_7 : !b, !d
    %86 = stablehlo.select %79, %77#7, %s75_8 : !b, !d
    %87 = stablehlo.select %79, %77#8, %s75_9 : !b, !d
    %88 = stablehlo.select %79, %77#9, %s75_10 : !b, !d
    %89 = stablehlo.select %79, %77#10, %s75_11 : !b, !d
    %90 = stablehlo.select %79, %77#11, %s75_12 : !b, !d
    %91 = stablehlo.select %79, %77#12, %s75_13 : !b, !d
    %92 = stablehlo.select %79, %77#13, %s75_14 : !b, !d
    %93 = stablehlo.select %79, %77#14, %s75_15 : !b, !d
    %94 = stablehlo.select %79, %77#15, %s75_16 : !b, !d
    %95 = stablehlo.select %79, %77#16, %s75_17 : !b, !d
    %96 = stablehlo.select %79, %77#17, %s75_18 : !b, !d
    %97 = stablehlo.select %79, %77#18, %s75_19 : !b, !d
    %98 = stablehlo.select %79, %77#19, %s75_20 : !b, !d
    %99 = stablehlo.select %79, %77#20, %s75_21 : !b, !d
    %100 = stablehlo.select %79, %77#21, %s75_22 : !b, !d
    %101 = stablehlo.select %79, %77#22, %s75_23 : !b, !d
    %102 = stablehlo.select %79, %77#23, %s75_24 : !b, !d
    %103 = stablehlo.select %79, %77#24, %s75_25 : !b, !d
    %104 = stablehlo.select %79, %77#25, %s75_26 : !b, !d
    %105 = stablehlo.select %79, %77#26, %s75_27 : !b, !d
    %106 = stablehlo.select %79, %77#27, %s75_28 : !b, !d
    %107 = stablehlo.select %79, %77#28, %s75_29 : !b, !d
    %108 = stablehlo.select %79, %77#29, %s75_30 : !b, !d
    %109 = stablehlo.select %79, %77#30, %s75_31 : !b, !d
    %110 = stablehlo.select %79, %77#31, %s75_32 : !b, !d
    %111 = stablehlo.select %79, %77#32, %s75_33 : !b, !d
    %112 = stablehlo.add %s75_0, %73 : tensor<i32>
    %113 = stablehlo.constant dense<1> : !w
    %114 = stablehlo.add %s75_1, %113 : !w
    stablehlo.return %112, %114, %80, %81, %82, %83, %84, %85, %86, %87, %88, %89, %90, %91, %92, %93, %94, %95, %96, %97, %98, %99, %100, %101, %102, %103, %104, %105, %106, %107, %108, %109, %110, %111 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %115 = stablehlo.convert %43 : (!w) -> !d
  %116 = stablehlo.shift_left %1, %115 : !d
  %117 = stablehlo.constant dense<32> : tensor<i32>
  %118:34 = stablehlo.while(%s118_0 = %72, %s118_1 = %32, %s118_2 = %1, %s118_3 = %0, %s118_4 = %0, %s118_5 = %0, %s118_6 = %0, %s118_7 = %0, %s118_8 = %0, %s118_9 = %0, %s118_10 = %0, %s118_11 = %0, %s118_12 = %0, %s118_13 = %0, %s118_14 = %0, %s118_15 = %0, %s118_16 = %0, %s118_17 = %0, %s118_18 = %0, %s118_19 = %0, %s118_20 = %0, %s118_21 = %0, %s118_22 = %0, %s118_23 = %0, %s118_24 = %0, %s118_25 = %0, %s118_26 = %0, %s118_27 = %0, %s118_28 = %0, %s118_29 = %0, %s118_30 = %0, %s118_31 = %0, %s118_32 = %0, %s118_33 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %119 = stablehlo.compare LT, %s118_0, %117, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %119 : tensor<i1>
  } do {
    %120:33 = func.call @asif_m64_mul_limb_32(%s118_2, %s118_3, %s118_4, %s118_5, %s118_6, %s118_7, %s118_8, %s118_9, %s118_10, %s118_11, %s118_12, %s118_13, %s118_14, %s118_15, %s118_16, %s118_17, %s118_18, %s118_19, %s118_20, %s118_21, %s118_22, %s118_23, %s118_24, %s118_25, %s118_26, %s118_27, %s118_28, %s118_29, %s118_30, %s118_31, %s118_32, %s118_33, %arg5) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
    %121 = stablehlo.convert %s118_1 : (!w) -> !d
    %122 = stablehlo.compare LT, %121, %116, UNSIGNED : (!d, !d) -> !b
    %123 = stablehlo.select %122, %120#1, %s118_2 : !b, !d
    %124 = stablehlo.select %122, %120#2, %s118_3 : !b, !d
    %125 = stablehlo.select %122, %120#3, %s118_4 : !b, !d
    %126 = stablehlo.select %122, %120#4, %s118_5 : !b, !d
    %127 = stablehlo.select %122, %120#5, %s118_6 : !b, !d
    %128 = stablehlo.select %122, %120#6, %s118_7 : !b, !d
    %129 = stablehlo.select %122, %120#7, %s118_8 : !b, !d
    %130 = stablehlo.select %122, %120#8, %s118_9 : !b, !d
    %131 = stablehlo.select %122, %120#9, %s118_10 : !b, !d
    %132 = stablehlo.select %122, %120#10, %s118_11 : !b, !d
    %133 = stablehlo.select %122, %120#11, %s118_12 : !b, !d
    %134 = stablehlo.select %122, %120#12, %s118_13 : !b, !d
    %135 = stablehlo.select %122, %120#13, %s118_14 : !b, !d
    %136 = stablehlo.select %122, %120#14, %s118_15 : !b, !d
    %137 = stablehlo.select %122, %120#15, %s118_16 : !b, !d
    %138 = stablehlo.select %122, %120#16, %s118_17 : !b, !d
    %139 = stablehlo.select %122, %120#17, %s118_18 : !b, !d
    %140 = stablehlo.select %122, %120#18, %s118_19 : !b, !d
    %141 = stablehlo.select %122, %120#19, %s118_20 : !b, !d
    %142 = stablehlo.select %122, %120#20, %s118_21 : !b, !d
    %143 = stablehlo.select %122, %120#21, %s118_22 : !b, !d
    %144 = stablehlo.select %122, %120#22, %s118_23 : !b, !d
    %145 = stablehlo.select %122, %120#23, %s118_24 : !b, !d
    %146 = stablehlo.select %122, %120#24, %s118_25 : !b, !d
    %147 = stablehlo.select %122, %120#25, %s118_26 : !b, !d
    %148 = stablehlo.select %122, %120#26, %s118_27 : !b, !d
    %149 = stablehlo.select %122, %120#27, %s118_28 : !b, !d
    %150 = stablehlo.select %122, %120#28, %s118_29 : !b, !d
    %151 = stablehlo.select %122, %120#29, %s118_30 : !b, !d
    %152 = stablehlo.select %122, %120#30, %s118_31 : !b, !d
    %153 = stablehlo.select %122, %120#31, %s118_32 : !b, !d
    %154 = stablehlo.select %122, %120#32, %s118_33 : !b, !d
    %155 = stablehlo.add %s118_0, %73 : tensor<i32>
    %156 = stablehlo.constant dense<1> : !w
    %157 = stablehlo.add %s118_1, %156 : !w
    stablehlo.return %155, %157, %123, %124, %125, %126, %127, %128, %129, %130, %131, %132, %133, %134, %135, %136, %137, %138, %139, %140, %141, %142, %143, %144, %145, %146, %147, %148, %149, %150, %151, %152, %153, %154 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %158:3 = stablehlo.while(%s158_0 = %72, %s158_1 = %32, %s158_2 = %0) : tensor<i32>, !w, !d
  cond {
    %159 = stablehlo.compare LT, %s158_0, %117, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %159 : tensor<i1>
  } do {
    %160 = stablehlo.compare EQ, %s158_1, %32, UNSIGNED : (!w, !w) -> !b
    %161 = stablehlo.select %160, %75#2, %0 : !b, !d
    %162 = stablehlo.constant dense<1> : !w
    %163 = stablehlo.compare EQ, %s158_1, %162, UNSIGNED : (!w, !w) -> !b
    %164 = stablehlo.select %163, %75#3, %161 : !b, !d
    %165 = stablehlo.constant dense<2> : !w
    %166 = stablehlo.compare EQ, %s158_1, %165, UNSIGNED : (!w, !w) -> !b
    %167 = stablehlo.select %166, %75#4, %164 : !b, !d
    %168 = stablehlo.constant dense<3> : !w
    %169 = stablehlo.compare EQ, %s158_1, %168, UNSIGNED : (!w, !w) -> !b
    %170 = stablehlo.select %169, %75#5, %167 : !b, !d
    %171 = stablehlo.constant dense<4> : !w
    %172 = stablehlo.compare EQ, %s158_1, %171, UNSIGNED : (!w, !w) -> !b
    %173 = stablehlo.select %172, %75#6, %170 : !b, !d
    %174 = stablehlo.compare EQ, %s158_1, %67, UNSIGNED : (!w, !w) -> !b
    %175 = stablehlo.select %174, %75#7, %173 : !b, !d
    %176 = stablehlo.constant dense<6> : !w
    %177 = stablehlo.compare EQ, %s158_1, %176, UNSIGNED : (!w, !w) -> !b
    %178 = stablehlo.select %177, %75#8, %175 : !b, !d
    %179 = stablehlo.constant dense<7> : !w
    %180 = stablehlo.compare EQ, %s158_1, %179, UNSIGNED : (!w, !w) -> !b
    %181 = stablehlo.select %180, %75#9, %178 : !b, !d
    %182 = stablehlo.constant dense<8> : !w
    %183 = stablehlo.compare EQ, %s158_1, %182, UNSIGNED : (!w, !w) -> !b
    %184 = stablehlo.select %183, %75#10, %181 : !b, !d
    %185 = stablehlo.constant dense<9> : !w
    %186 = stablehlo.compare EQ, %s158_1, %185, UNSIGNED : (!w, !w) -> !b
    %187 = stablehlo.select %186, %75#11, %184 : !b, !d
    %188 = stablehlo.compare EQ, %s158_1, %23, UNSIGNED : (!w, !w) -> !b
    %189 = stablehlo.select %188, %75#12, %187 : !b, !d
    %190 = stablehlo.constant dense<11> : !w
    %191 = stablehlo.compare EQ, %s158_1, %190, UNSIGNED : (!w, !w) -> !b
    %192 = stablehlo.select %191, %75#13, %189 : !b, !d
    %193 = stablehlo.constant dense<12> : !w
    %194 = stablehlo.compare EQ, %s158_1, %193, UNSIGNED : (!w, !w) -> !b
    %195 = stablehlo.select %194, %75#14, %192 : !b, !d
    %196 = stablehlo.constant dense<13> : !w
    %197 = stablehlo.compare EQ, %s158_1, %196, UNSIGNED : (!w, !w) -> !b
    %198 = stablehlo.select %197, %75#15, %195 : !b, !d
    %199 = stablehlo.constant dense<14> : !w
    %200 = stablehlo.compare EQ, %s158_1, %199, UNSIGNED : (!w, !w) -> !b
    %201 = stablehlo.select %200, %75#16, %198 : !b, !d
    %202 = stablehlo.constant dense<15> : !w
    %203 = stablehlo.compare EQ, %s158_1, %202, UNSIGNED : (!w, !w) -> !b
    %204 = stablehlo.select %203, %75#17, %201 : !b, !d
    %205 = stablehlo.constant dense<16> : !w
    %206 = stablehlo.compare EQ, %s158_1, %205, UNSIGNED : (!w, !w) -> !b
    %207 = stablehlo.select %206, %75#18, %204 : !b, !d
    %208 = stablehlo.constant dense<17> : !w
    %209 = stablehlo.compare EQ, %s158_1, %208, UNSIGNED : (!w, !w) -> !b
    %210 = stablehlo.select %209, %75#19, %207 : !b, !d
    %211 = stablehlo.constant dense<18> : !w
    %212 = stablehlo.compare EQ, %s158_1, %211, UNSIGNED : (!w, !w) -> !b
    %213 = stablehlo.select %212, %75#20, %210 : !b, !d
    %214 = stablehlo.constant dense<19> : !w
    %215 = stablehlo.compare EQ, %s158_1, %214, UNSIGNED : (!w, !w) -> !b
    %216 = stablehlo.select %215, %75#21, %213 : !b, !d
    %217 = stablehlo.constant dense<20> : !w
    %218 = stablehlo.compare EQ, %s158_1, %217, UNSIGNED : (!w, !w) -> !b
    %219 = stablehlo.select %218, %75#22, %216 : !b, !d
    %220 = stablehlo.constant dense<21> : !w
    %221 = stablehlo.compare EQ, %s158_1, %220, UNSIGNED : (!w, !w) -> !b
    %222 = stablehlo.select %221, %75#23, %219 : !b, !d
    %223 = stablehlo.constant dense<22> : !w
    %224 = stablehlo.compare EQ, %s158_1, %223, UNSIGNED : (!w, !w) -> !b
    %225 = stablehlo.select %224, %75#24, %222 : !b, !d
    %226 = stablehlo.constant dense<23> : !w
    %227 = stablehlo.compare EQ, %s158_1, %226, UNSIGNED : (!w, !w) -> !b
    %228 = stablehlo.select %227, %75#25, %225 : !b, !d
    %229 = stablehlo.constant dense<24> : !w
    %230 = stablehlo.compare EQ, %s158_1, %229, UNSIGNED : (!w, !w) -> !b
    %231 = stablehlo.select %230, %75#26, %228 : !b, !d
    %232 = stablehlo.constant dense<25> : !w
    %233 = stablehlo.compare EQ, %s158_1, %232, UNSIGNED : (!w, !w) -> !b
    %234 = stablehlo.select %233, %75#27, %231 : !b, !d
    %235 = stablehlo.constant dense<26> : !w
    %236 = stablehlo.compare EQ, %s158_1, %235, UNSIGNED : (!w, !w) -> !b
    %237 = stablehlo.select %236, %75#28, %234 : !b, !d
    %238 = stablehlo.constant dense<27> : !w
    %239 = stablehlo.compare EQ, %s158_1, %238, UNSIGNED : (!w, !w) -> !b
    %240 = stablehlo.select %239, %75#29, %237 : !b, !d
    %241 = stablehlo.constant dense<28> : !w
    %242 = stablehlo.compare EQ, %s158_1, %241, UNSIGNED : (!w, !w) -> !b
    %243 = stablehlo.select %242, %75#30, %240 : !b, !d
    %244 = stablehlo.constant dense<29> : !w
    %245 = stablehlo.compare EQ, %s158_1, %244, UNSIGNED : (!w, !w) -> !b
    %246 = stablehlo.select %245, %75#31, %243 : !b, !d
    %247 = stablehlo.constant dense<30> : !w
    %248 = stablehlo.compare EQ, %s158_1, %247, UNSIGNED : (!w, !w) -> !b
    %249 = stablehlo.select %248, %75#32, %246 : !b, !d
    %250 = stablehlo.constant dense<31> : !w
    %251 = stablehlo.compare EQ, %s158_1, %250, UNSIGNED : (!w, !w) -> !b
    %252 = stablehlo.select %251, %75#33, %249 : !b, !d
    %253 = stablehlo.compare EQ, %s158_1, %32, UNSIGNED : (!w, !w) -> !b
    %254 = stablehlo.select %253, %118#2, %0 : !b, !d
    %255 = stablehlo.compare EQ, %s158_1, %162, UNSIGNED : (!w, !w) -> !b
    %256 = stablehlo.select %255, %118#3, %254 : !b, !d
    %257 = stablehlo.compare EQ, %s158_1, %165, UNSIGNED : (!w, !w) -> !b
    %258 = stablehlo.select %257, %118#4, %256 : !b, !d
    %259 = stablehlo.compare EQ, %s158_1, %168, UNSIGNED : (!w, !w) -> !b
    %260 = stablehlo.select %259, %118#5, %258 : !b, !d
    %261 = stablehlo.compare EQ, %s158_1, %171, UNSIGNED : (!w, !w) -> !b
    %262 = stablehlo.select %261, %118#6, %260 : !b, !d
    %263 = stablehlo.compare EQ, %s158_1, %67, UNSIGNED : (!w, !w) -> !b
    %264 = stablehlo.select %263, %118#7, %262 : !b, !d
    %265 = stablehlo.compare EQ, %s158_1, %176, UNSIGNED : (!w, !w) -> !b
    %266 = stablehlo.select %265, %118#8, %264 : !b, !d
    %267 = stablehlo.compare EQ, %s158_1, %179, UNSIGNED : (!w, !w) -> !b
    %268 = stablehlo.select %267, %118#9, %266 : !b, !d
    %269 = stablehlo.compare EQ, %s158_1, %182, UNSIGNED : (!w, !w) -> !b
    %270 = stablehlo.select %269, %118#10, %268 : !b, !d
    %271 = stablehlo.compare EQ, %s158_1, %185, UNSIGNED : (!w, !w) -> !b
    %272 = stablehlo.select %271, %118#11, %270 : !b, !d
    %273 = stablehlo.compare EQ, %s158_1, %23, UNSIGNED : (!w, !w) -> !b
    %274 = stablehlo.select %273, %118#12, %272 : !b, !d
    %275 = stablehlo.compare EQ, %s158_1, %190, UNSIGNED : (!w, !w) -> !b
    %276 = stablehlo.select %275, %118#13, %274 : !b, !d
    %277 = stablehlo.compare EQ, %s158_1, %193, UNSIGNED : (!w, !w) -> !b
    %278 = stablehlo.select %277, %118#14, %276 : !b, !d
    %279 = stablehlo.compare EQ, %s158_1, %196, UNSIGNED : (!w, !w) -> !b
    %280 = stablehlo.select %279, %118#15, %278 : !b, !d
    %281 = stablehlo.compare EQ, %s158_1, %199, UNSIGNED : (!w, !w) -> !b
    %282 = stablehlo.select %281, %118#16, %280 : !b, !d
    %283 = stablehlo.compare EQ, %s158_1, %202, UNSIGNED : (!w, !w) -> !b
    %284 = stablehlo.select %283, %118#17, %282 : !b, !d
    %285 = stablehlo.compare EQ, %s158_1, %205, UNSIGNED : (!w, !w) -> !b
    %286 = stablehlo.select %285, %118#18, %284 : !b, !d
    %287 = stablehlo.compare EQ, %s158_1, %208, UNSIGNED : (!w, !w) -> !b
    %288 = stablehlo.select %287, %118#19, %286 : !b, !d
    %289 = stablehlo.compare EQ, %s158_1, %211, UNSIGNED : (!w, !w) -> !b
    %290 = stablehlo.select %289, %118#20, %288 : !b, !d
    %291 = stablehlo.compare EQ, %s158_1, %214, UNSIGNED : (!w, !w) -> !b
    %292 = stablehlo.select %291, %118#21, %290 : !b, !d
    %293 = stablehlo.compare EQ, %s158_1, %217, UNSIGNED : (!w, !w) -> !b
    %294 = stablehlo.select %293, %118#22, %292 : !b, !d
    %295 = stablehlo.compare EQ, %s158_1, %220, UNSIGNED : (!w, !w) -> !b
    %296 = stablehlo.select %295, %118#23, %294 : !b, !d
    %297 = stablehlo.compare EQ, %s158_1, %223, UNSIGNED : (!w, !w) -> !b
    %298 = stablehlo.select %297, %118#24, %296 : !b, !d
    %299 = stablehlo.compare EQ, %s158_1, %226, UNSIGNED : (!w, !w) -> !b
    %300 = stablehlo.select %299, %118#25, %298 : !b, !d
    %301 = stablehlo.compare EQ, %s158_1, %229, UNSIGNED : (!w, !w) -> !b
    %302 = stablehlo.select %301, %118#26, %300 : !b, !d
    %303 = stablehlo.compare EQ, %s158_1, %232, UNSIGNED : (!w, !w) -> !b
    %304 = stablehlo.select %303, %118#27, %302 : !b, !d
    %305 = stablehlo.compare EQ, %s158_1, %235, UNSIGNED : (!w, !w) -> !b
    %306 = stablehlo.select %305, %118#28, %304 : !b, !d
    %307 = stablehlo.compare EQ, %s158_1, %238, UNSIGNED : (!w, !w) -> !b
    %308 = stablehlo.select %307, %118#29, %306 : !b, !d
    %309 = stablehlo.compare EQ, %s158_1, %241, UNSIGNED : (!w, !w) -> !b
    %310 = stablehlo.select %309, %118#30, %308 : !b, !d
    %311 = stablehlo.compare EQ, %s158_1, %244, UNSIGNED : (!w, !w) -> !b
    %312 = stablehlo.select %311, %118#31, %310 : !b, !d
    %313 = stablehlo.compare EQ, %s158_1, %247, UNSIGNED : (!w, !w) -> !b
    %314 = stablehlo.select %313, %118#32, %312 : !b, !d
    %315 = stablehlo.compare EQ, %s158_1, %250, UNSIGNED : (!w, !w) -> !b
    %316 = stablehlo.select %315, %118#33, %314 : !b, !d
    %317 = stablehlo.xor %252, %316 : !d
    %318 = stablehlo.or %s158_2, %317 : !d
    %319 = stablehlo.add %s158_0, %73 : tensor<i32>
    %320 = stablehlo.add %s158_1, %162 : !w
    stablehlo.return %319, %320, %318 : tensor<i32>, !w, !d
  }
  %321 = stablehlo.compare EQ, %158#2, %0, UNSIGNED : (!d, !d) -> !b
  %322 = stablehlo.convert %321 : (!b) -> !w
  %323 = stablehlo.select %71, %32, %322 : !b, !w
  %324 = stablehlo.select %60, %62, %323 : !b, !w
  %325 = stablehlo.select %59, %32, %324 : !b, !w
  %326 = stablehlo.select %45, %32, %325 : !b, !w
  %327 = stablehlo.select %31, %32, %326 : !b, !w
  return %327 : !w
}
"# using pow_tie_steps

hlo_lift Text64 r#"func.func private @asif_m64_pow_near_0(%arg0: !d, %arg1: !d, %arg2: !d) -> (!b, !d) {
  %0:2 = func.call @asif_m64_split64(%arg1) : (!d) -> (!d, !w)
  %1 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %2 = stablehlo.and %arg2, %1 : !d
  %3:2 = func.call @asif_m64_split64(%2) : (!d) -> (!d, !w)
  %4:2 = func.call @asif_m64_split64(%arg0) : (!d) -> (!d, !w)
  %5 = stablehlo.constant dense<2> : !d
  %6 = stablehlo.multiply %5, %4#0 : !d
  %7 = stablehlo.constant dense<1> : !d
  %8 = stablehlo.add %6, %7 : !d
  %9 = stablehlo.constant dense<1> : !w
  %10 = stablehlo.subtract %4#1, %9 : !w
  %11 = stablehlo.constant dense<63> : !d
  %12 = stablehlo.shift_right_logical %arg2, %11 : !d
  %13 = stablehlo.convert %12 : (!d) -> !w
  %14 = func.call @asif_m64_pow_tie(%0#0, %0#1, %13, %3#0, %3#1, %8, %10) : (!d, !w, !w, !d, !w, !d, !w) -> !w
  %15 = stablehlo.constant dense<0> : !w
  %16 = stablehlo.compare NE, %14, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.and %arg0, %7 : !d
  %18 = stablehlo.add %arg0, %17 : !d
  %19 = stablehlo.constant dense<true> : !b
  %20 = stablehlo.constant dense<false> : !b
  %21 = stablehlo.select %16, %19, %20 : !b, !b
  return %21, %18 : !b, !d
}
"#

end AsIf.TPU.HLO
