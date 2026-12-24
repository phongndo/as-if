// Written by kernels/tpu/math64_hlo.py from AsIf/Math64/Source. Do not edit.
// In each lane @f is AsIf.Math64.f, and a number at the end of its name is an argument `Nat`:
// the fuel, or a number of limbs. An `Option` is a flag, true for `some`, and the value.
!b = tensor<1048576xi1>
!w = tensor<1048576xui32>
!d = tensor<1048576xui64>
!s = tensor<1048576xi32>
!l = tensor<1048576xi64>
!w1 = tensor<1048576x1xui32>
!d1 = tensor<1048576x1xui64>
#row = #stablehlo.gather<collapsed_slice_dims = [0], start_index_map = [0], index_vector_dim = 1>

func.func private @soft_nan(%arg0: !d) -> !b {
  %0 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %1 = stablehlo.compare LT, %0, %arg0, UNSIGNED : (!d, !d) -> !b
  return %1 : !b
}

func.func private @asif_m64_normalize(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.or %arg0, %4 : !d
  %6 = stablehlo.count_leading_zeros %5 : !d
  %7 = stablehlo.convert %6 : (!d) -> !w
  %8 = stablehlo.bitcast_convert %7 : (!w) -> !s
  %9 = stablehlo.convert %8 : (!s) -> !l
  %10 = stablehlo.bitcast_convert %9 : (!l) -> !d
  %11 = stablehlo.constant dense<11> : !d
  %12 = stablehlo.subtract %10, %11 : !d
  %13 = stablehlo.shift_left %arg0, %12 : !d
  %14 = stablehlo.subtract %0, %12 : !d
  %15 = stablehlo.constant dense<0xfffffffffffff> : !d
  %16 = stablehlo.and %arg0, %15 : !d
  %17 = stablehlo.constant dense<0x10000000000000> : !d
  %18 = stablehlo.add %16, %17 : !d
  %19 = stablehlo.constant dense<51> : !d
  %20 = stablehlo.add %1, %19 : !d
  %21 = stablehlo.select %3, %13, %18 : !b, !d
  %22 = stablehlo.select %3, %14, %20 : !b, !d
  return %21, %22 : !d, !d
}

func.func private @soft_term(%arg0: !d, %arg1: !d) -> (!d, !d, !d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.constant dense<8> : !d
  %3 = stablehlo.shift_left %0#0, %2 : !d
  %4 = stablehlo.constant dense<1126> : !d
  %5 = stablehlo.add %0#1, %4 : !d
  return %3, %1, %5, %arg1 : !d, !d, !d, !d
}

func.func private @u128_shr(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.shift_left %1, %3 : !d
  %5 = stablehlo.shift_right_logical %arg1, %arg2 : !d
  %6 = stablehlo.or %5, %4 : !d
  %7 = stablehlo.constant dense<64> : !d
  %8 = stablehlo.subtract %arg2, %7 : !d
  %9 = stablehlo.shift_right_logical %arg0, %8 : !d
  %10 = stablehlo.or %6, %9 : !d
  %11 = stablehlo.shift_right_logical %arg0, %arg2 : !d
  return %11, %10 : !d, !d
}

func.func private @u128_shl(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_right_logical %arg1, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.shift_right_logical %1, %3 : !d
  %5 = stablehlo.shift_left %arg0, %arg2 : !d
  %6 = stablehlo.or %5, %4 : !d
  %7 = stablehlo.constant dense<64> : !d
  %8 = stablehlo.subtract %arg2, %7 : !d
  %9 = stablehlo.shift_left %arg1, %8 : !d
  %10 = stablehlo.or %6, %9 : !d
  %11 = stablehlo.shift_left %arg1, %arg2 : !d
  return %10, %11 : !d, !d
}

func.func private @asif_m64_shift_odd(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<126> : !d
  %1 = stablehlo.compare LT, %0, %arg2, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<1> : !d
  %4:2 = func.call @u128_shr(%arg0, %arg1, %arg2) : (!d, !d, !d) -> (!d, !d)
  %5:2 = func.call @u128_shl(%4#0, %4#1, %arg2) : (!d, !d, !d) -> (!d, !d)
  %6 = stablehlo.compare EQ, %5#0, %arg0, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.compare EQ, %5#1, %arg1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.and %6, %7 : !b
  %9 = stablehlo.or %4#0, %2 : !d
  %10 = stablehlo.or %4#1, %3 : !d
  %11 = stablehlo.select %8, %4#0, %9 : !b, !d
  %12 = stablehlo.select %8, %4#1, %10 : !b, !d
  %13 = stablehlo.select %1, %2, %11 : !b, !d
  %14 = stablehlo.select %1, %3, %12 : !b, !d
  return %13, %14 : !d, !d
}

func.func private @u128_add(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = stablehlo.add %arg1, %arg3 : !d
  %1 = stablehlo.compare LT, %0, %arg1, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.convert %1 : (!b) -> !d
  %3 = stablehlo.add %arg0, %arg2 : !d
  %4 = stablehlo.add %3, %2 : !d
  return %4, %0 : !d, !d
}

func.func private @u128_lt(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !b {
  %0 = stablehlo.compare EQ, %arg0, %arg2, UNSIGNED : (!d, !d) -> !b
  %1 = stablehlo.compare LT, %arg1, %arg3, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.and %0, %1 : !b
  %3 = stablehlo.compare LT, %arg0, %arg2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.or %3, %2 : !b
  return %4 : !b
}

func.func private @u128_sub(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = stablehlo.compare LT, %arg1, %arg3, UNSIGNED : (!d, !d) -> !b
  %1 = stablehlo.convert %0 : (!b) -> !d
  %2 = stablehlo.subtract %arg0, %arg2 : !d
  %3 = stablehlo.subtract %2, %1 : !d
  %4 = stablehlo.subtract %arg1, %arg3 : !d
  return %3, %4 : !d, !d
}

func.func private @asif_m64_add_odd(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.subtract %arg2, %arg6 : !d
  %1:2 = func.call @asif_m64_shift_odd(%arg4, %arg5, %0) : (!d, !d, !d) -> (!d, !d)
  %2 = stablehlo.compare EQ, %arg3, %arg7, UNSIGNED : (!d, !d) -> !b
  %3:2 = func.call @u128_add(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4 = func.call @u128_lt(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> !b
  %5 = stablehlo.not %4 : !b
  %6:2 = func.call @u128_sub(%arg0, %arg1, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %7:2 = func.call @u128_sub(%1#0, %1#1, %arg0, %arg1) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.select %5, %6#0, %7#0 : !b, !d
  %9 = stablehlo.select %5, %6#1, %7#1 : !b, !d
  %10 = stablehlo.select %5, %arg3, %arg7 : !b, !d
  %11 = stablehlo.select %2, %3#0, %8 : !b, !d
  %12 = stablehlo.select %2, %3#1, %9 : !b, !d
  %13 = stablehlo.select %2, %arg3, %10 : !b, !d
  return %11, %12, %arg2, %13 : !d, !d, !d, !d
}

func.func private @soft_sum(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.compare LT, %arg2, %arg6, UNSIGNED : (!d, !d) -> !b
  %1:4 = func.call @asif_m64_add_odd(%arg4, %arg5, %arg6, %arg7, %arg0, %arg1, %arg2, %arg3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %2:4 = func.call @asif_m64_add_odd(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %arg7) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %3 = stablehlo.select %0, %1#0, %2#0 : !b, !d
  %4 = stablehlo.select %0, %1#1, %2#1 : !b, !d
  %5 = stablehlo.select %0, %1#2, %2#2 : !b, !d
  %6 = stablehlo.select %0, %1#3, %2#3 : !b, !d
  return %3, %4, %5, %6 : !d, !d, !d, !d
}

func.func private @asif_m64_zeros(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare NE, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %7 = stablehlo.convert %6 : (!s) -> !l
  %8 = stablehlo.bitcast_convert %7 : (!l) -> !d
  %9 = stablehlo.or %arg1, %2 : !d
  %10 = stablehlo.count_leading_zeros %9 : !d
  %11 = stablehlo.convert %10 : (!d) -> !w
  %12 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %13 = stablehlo.convert %12 : (!s) -> !l
  %14 = stablehlo.bitcast_convert %13 : (!l) -> !d
  %15 = stablehlo.constant dense<64> : !d
  %16 = stablehlo.add %14, %15 : !d
  %17 = stablehlo.select %1, %8, %16 : !b, !d
  return %17 : !d
}

func.func private @asif_m64_round_even(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<74> : !d
  %2 = stablehlo.constant dense<1176> : !d
  %3 = stablehlo.compare LT, %arg2, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1250> : !d
  %5 = stablehlo.subtract %4, %arg2 : !d
  %6 = stablehlo.subtract %arg2, %2 : !d
  %7 = stablehlo.select %3, %5, %1 : !b, !d
  %8 = stablehlo.select %3, %0, %6 : !b, !d
  %9 = stablehlo.constant dense<127> : !d
  %10 = stablehlo.compare LT, %9, %7, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @u128_shr(%arg0, %arg1, %7) : (!d, !d, !d) -> (!d, !d)
  %12:2 = func.call @u128_shl(%0, %11#1, %7) : (!d, !d, !d) -> (!d, !d)
  %13:2 = func.call @u128_sub(%arg0, %arg1, %12#0, %12#1) : (!d, !d, !d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.subtract %7, %14 : !d
  %16:2 = func.call @u128_shl(%0, %14, %15) : (!d, !d, !d) -> (!d, !d)
  %17 = stablehlo.constant dense<52> : !d
  %18 = stablehlo.shift_left %8, %17 : !d
  %19 = stablehlo.add %18, %11#1 : !d
  %20 = func.call @u128_lt(%16#0, %16#1, %13#0, %13#1) : (!d, !d, !d, !d) -> !b
  %21 = stablehlo.compare EQ, %13#0, %16#0, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.compare EQ, %13#1, %16#1, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.and %21, %22 : !b
  %24 = stablehlo.and %11#1, %14 : !d
  %25 = stablehlo.compare NE, %24, %0, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.and %23, %25 : !b
  %27 = stablehlo.or %20, %26 : !b
  %28 = stablehlo.add %19, %14 : !d
  %29 = stablehlo.select %27, %28, %19 : !b, !d
  %30 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %31 = stablehlo.compare LT, %29, %30, UNSIGNED : (!d, !d) -> !b
  %32 = stablehlo.select %31, %29, %30 : !b, !d
  %33 = stablehlo.select %10, %0, %32 : !b, !d
  return %33 : !d
}

func.func private @soft_store(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = func.call @asif_m64_zeros(%arg0, %arg1) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.subtract %4, %5 : !d
  %7:2 = func.call @u128_shl(%arg0, %arg1, %6) : (!d, !d, !d) -> (!d, !d)
  %8 = stablehlo.subtract %arg2, %6 : !d
  %9 = func.call @asif_m64_round_even(%7#0, %7#1, %8) : (!d, !d, !d) -> !d
  %10 = stablehlo.add %arg3, %9 : !d
  %11 = stablehlo.select %3, %0, %10 : !b, !d
  return %11 : !d
}

func.func private @soft_add(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.and %arg1, %3 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.compare NE, %4, %5, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.and %12, %13 : !b
  %15 = stablehlo.select %14, %9, %arg0 : !b, !d
  %16 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0> : !d
  %18 = stablehlo.compare EQ, %1, %17, UNSIGNED : (!d, !d) -> !b
  %19 = stablehlo.compare EQ, %2, %17, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.and %arg0, %arg1 : !d
  %21 = stablehlo.select %19, %20, %arg1 : !b, !d
  %22 = stablehlo.compare EQ, %2, %17, UNSIGNED : (!d, !d) -> !b
  %23:4 = func.call @soft_term(%1, %4) : (!d, !d) -> (!d, !d, !d, !d)
  %24:4 = func.call @soft_term(%2, %5) : (!d, !d) -> (!d, !d, !d, !d)
  %25:4 = func.call @soft_sum(%23#0, %23#1, %23#2, %23#3, %24#0, %24#1, %24#2, %24#3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %26 = func.call @soft_store(%25#0, %25#1, %25#2, %25#3) : (!d, !d, !d, !d) -> !d
  %27 = stablehlo.select %22, %arg0, %26 : !b, !d
  %28 = stablehlo.select %18, %21, %27 : !b, !d
  %29 = stablehlo.select %16, %arg1, %28 : !b, !d
  %30 = stablehlo.select %11, %15, %29 : !b, !d
  %31 = stablehlo.select %8, %9, %30 : !b, !d
  return %31 : !d
}

func.func private @u64_mul_wide(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0xffffffff> : !d
  %1 = stablehlo.constant dense<32> : !d
  %2 = stablehlo.and %arg0, %0 : !d
  %3 = stablehlo.shift_right_logical %arg0, %1 : !d
  %4 = stablehlo.and %arg1, %0 : !d
  %5 = stablehlo.shift_right_logical %arg1, %1 : !d
  %6 = stablehlo.multiply %2, %4 : !d
  %7 = stablehlo.multiply %3, %4 : !d
  %8 = stablehlo.shift_right_logical %6, %1 : !d
  %9 = stablehlo.add %7, %8 : !d
  %10 = stablehlo.multiply %2, %5 : !d
  %11 = stablehlo.and %9, %0 : !d
  %12 = stablehlo.add %10, %11 : !d
  %13 = stablehlo.multiply %3, %5 : !d
  %14 = stablehlo.shift_right_logical %9, %1 : !d
  %15 = stablehlo.add %13, %14 : !d
  %16 = stablehlo.shift_right_logical %12, %1 : !d
  %17 = stablehlo.add %15, %16 : !d
  %18 = stablehlo.shift_left %12, %1 : !d
  %19 = stablehlo.and %6, %0 : !d
  %20 = stablehlo.or %18, %19 : !d
  return %17, %20 : !d, !d
}

func.func private @soft_product(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1:2 = func.call @asif_m64_normalize(%arg1) : (!d) -> (!d, !d)
  %2:2 = func.call @u64_mul_wide(%0#0, %1#0) : (!d, !d) -> (!d, !d)
  %3 = stablehlo.constant dense<20> : !d
  %4 = stablehlo.shift_left %2#0, %3 : !d
  %5 = stablehlo.constant dense<44> : !d
  %6 = stablehlo.shift_right_logical %2#1, %5 : !d
  %7 = stablehlo.or %4, %6 : !d
  %8 = stablehlo.shift_left %2#1, %3 : !d
  %9 = stablehlo.add %0#1, %1#1 : !d
  %10 = stablehlo.constant dense<52> : !d
  %11 = stablehlo.add %9, %10 : !d
  return %7, %8, %11, %arg2 : !d, !d, !d, !d
}

func.func private @soft_mul(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.xor %arg0, %arg1 : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.and %3, %4 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.or %11, %12 : !b
  %14 = stablehlo.constant dense<0> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.or %5, %10 : !d
  %19 = stablehlo.select %17, %9, %18 : !b, !d
  %20 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23:4 = func.call @soft_product(%1, %2, %5) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %24 = func.call @soft_store(%23#0, %23#1, %23#2, %23#3) : (!d, !d, !d, !d) -> !d
  %25 = stablehlo.select %22, %5, %24 : !b, !d
  %26 = stablehlo.select %13, %19, %25 : !b, !d
  %27 = stablehlo.select %8, %9, %26 : !b, !d
  return %27 : !d
}

func.func private @soft_fma(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.and %arg2, %0 : !d
  %4 = stablehlo.xor %arg0, %arg1 : !d
  %5 = stablehlo.constant dense<0x8000000000000000> : !d
  %6 = stablehlo.and %4, %5 : !d
  %7 = stablehlo.and %arg2, %5 : !d
  %8 = func.call @soft_nan(%1) : (!d) -> !b
  %9 = func.call @soft_nan(%2) : (!d) -> !b
  %10 = stablehlo.or %8, %9 : !b
  %11 = func.call @soft_nan(%3) : (!d) -> !b
  %12 = stablehlo.or %10, %11 : !b
  %13 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %14 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.constant dense<0> : !d
  %19 = stablehlo.compare EQ, %1, %18, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.compare EQ, %2, %18, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.or %19, %20 : !b
  %22 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.compare NE, %6, %7, UNSIGNED : (!d, !d) -> !b
  %24 = stablehlo.and %22, %23 : !b
  %25 = stablehlo.or %21, %24 : !b
  %26 = stablehlo.or %6, %14 : !d
  %27 = stablehlo.select %25, %13, %26 : !b, !d
  %28 = stablehlo.compare EQ, %3, %14, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.compare EQ, %1, %18, UNSIGNED : (!d, !d) -> !b
  %30 = stablehlo.compare EQ, %2, %18, UNSIGNED : (!d, !d) -> !b
  %31 = stablehlo.or %29, %30 : !b
  %32 = stablehlo.compare EQ, %3, %18, UNSIGNED : (!d, !d) -> !b
  %33 = stablehlo.and %6, %7 : !d
  %34 = stablehlo.select %32, %33, %arg2 : !b, !d
  %35:4 = func.call @soft_product(%1, %2, %6) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %36 = stablehlo.compare EQ, %3, %18, UNSIGNED : (!d, !d) -> !b
  %37:4 = func.call @soft_term(%3, %7) : (!d, !d) -> (!d, !d, !d, !d)
  %38:4 = func.call @soft_sum(%35#0, %35#1, %35#2, %35#3, %37#0, %37#1, %37#2, %37#3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %39 = stablehlo.select %36, %35#0, %38#0 : !b, !d
  %40 = stablehlo.select %36, %35#1, %38#1 : !b, !d
  %41 = stablehlo.select %36, %35#2, %38#2 : !b, !d
  %42 = stablehlo.select %36, %35#3, %38#3 : !b, !d
  %43 = func.call @soft_store(%39, %40, %41, %42) : (!d, !d, !d, !d) -> !d
  %44 = stablehlo.select %31, %34, %43 : !b, !d
  %45 = stablehlo.select %28, %arg2, %44 : !b, !d
  %46 = stablehlo.select %17, %27, %45 : !b, !d
  %47 = stablehlo.select %12, %13, %46 : !b, !d
  return %47 : !d
}

func.func private @asif_m64_cbrt_guess(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %1 = stablehlo.add %arg0, %0 : !d
  %2 = stablehlo.add %arg0, %0 : !d
  %3 = stablehlo.constant dense<52> : !d
  %4 = stablehlo.shift_left %arg1, %3 : !d
  %5 = stablehlo.add %2, %4 : !d
  %6 = func.call @soft_mul(%1, %1) : (!d, !d) -> !d
  %7 = stablehlo.constant dense<0x3fa99154744057f5> : !d
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.xor %7, %8 : !d
  %10 = stablehlo.constant dense<0x3fd456220696234c> : !d
  %11 = func.call @soft_fma(%1, %9, %10) : (!d, !d, !d) -> !d
  %12 = stablehlo.constant dense<0x3fe9eb31f3076e9a> : !d
  %13 = stablehlo.xor %12, %8 : !d
  %14 = stablehlo.constant dense<0x3ff8ab91ba763fe7> : !d
  %15 = func.call @soft_fma(%1, %13, %14) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11, %6, %15) : (!d, !d, !d) -> !d
  %17 = func.call @soft_mul(%1, %16) : (!d, !d) -> !d
  %18 = stablehlo.xor %17, %8 : !d
  %19 = func.call @soft_mul(%16, %16) : (!d, !d) -> !d
  %20 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %21 = func.call @soft_fma(%18, %19, %20) : (!d, !d, !d) -> !d
  %22 = func.call @soft_mul(%16, %21) : (!d, !d) -> !d
  %23 = stablehlo.constant dense<0x3fcc71c71c71c71c> : !d
  %24 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %25 = func.call @soft_fma(%21, %23, %24) : (!d, !d, !d) -> !d
  %26 = func.call @soft_fma(%22, %25, %16) : (!d, !d, !d) -> !d
  %27 = stablehlo.constant dense<[0x3ff0000000000000, 0x3fe965fea53d6e3d, 0x3fe428a2f98d728b]> : tensor<3xui64>
  %28 = stablehlo.reshape %arg1 : (!d) -> !d1
  %29 = "stablehlo.gather"(%27, %28) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<3xui64>, !d1) -> !d
  %30 = stablehlo.constant dense<3> : !d
  %31 = stablehlo.compare LT, %arg1, %30, UNSIGNED : (!d, !d) -> !b
  %32 = stablehlo.constant dense<0> : !d
  %33 = stablehlo.select %31, %29, %32 : !b, !d
  %34 = func.call @soft_mul(%26, %33) : (!d, !d) -> !d
  %35 = func.call @soft_mul(%34, %34) : (!d, !d) -> !d
  %36 = func.call @soft_mul(%5, %35) : (!d, !d) -> !d
  %37 = func.call @soft_mul(%36, %36) : (!d, !d) -> !d
  %38 = stablehlo.xor %37, %8 : !d
  %39 = func.call @soft_fma(%36, %36, %38) : (!d, !d, !d) -> !d
  %40 = stablehlo.xor %39, %8 : !d
  %41 = stablehlo.xor %37, %8 : !d
  %42 = func.call @soft_fma(%41, %36, %5) : (!d, !d, !d) -> !d
  %43 = func.call @soft_fma(%40, %36, %42) : (!d, !d, !d) -> !d
  %44 = func.call @soft_mul(%35, %24) : (!d, !d) -> !d
  %45 = func.call @soft_fma(%43, %44, %36) : (!d, !d, !d) -> !d
  %46 = stablehlo.subtract %45, %0 : !d
  return %46 : !d
}

func.func private @asif_m64_mul_high(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1:2 = func.call @u64_mul_wide(%arg1, %arg2) : (!d, !d) -> (!d, !d)
  %2:2 = func.call @u64_mul_wide(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %3:2 = func.call @u128_add(%2#0, %2#1, %0, %1#0) : (!d, !d, !d, !d) -> (!d, !d)
  return %3#0, %3#1 : !d, !d
}

func.func private @asif_m64_cbrt_above(%arg0: !d, %arg1: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @u64_mul_wide(%3, %3) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_mul_high(%5#0, %5#1, %3) : (!d, !d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<43> : !d
  %8 = stablehlo.shift_left %4, %7 : !d
  %9 = stablehlo.constant dense<21> : !d
  %10 = stablehlo.shift_right_logical %arg0, %9 : !d
  %11 = stablehlo.or %8, %10 : !d
  %12 = stablehlo.shift_left %arg0, %7 : !d
  %13 = func.call @u128_lt(%6#0, %6#1, %11, %12) : (!d, !d, !d, !d) -> !b
  %14 = stablehlo.convert %13 : (!b) -> !w
  return %14 : !w
}

func.func private @asif_m64_cbrt_search(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0x20000000000000> : !d
  %2 = stablehlo.constant dense<0> : tensor<i32>
  %3 = stablehlo.constant dense<1> : tensor<i32>
  %4 = stablehlo.constant dense<54> : tensor<i32>
  %5 = stablehlo.constant dense<0> : !w
  %6:3 = stablehlo.while(%s6_0 = %2, %s6_1 = %0, %s6_2 = %1) : tensor<i32>, !d, !d
  cond {
    %7 = stablehlo.compare LT, %s6_0, %4, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %7 : tensor<i1>
  } do {
    %8 = stablehlo.add %s6_1, %s6_2 : !d
    %9 = func.call @asif_m64_cbrt_above(%arg0, %8) : (!d, !d) -> !w
    %10 = stablehlo.compare NE, %9, %5, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.add %s6_1, %s6_2 : !d
    %12 = stablehlo.select %10, %11, %s6_1 : !b, !d
    %13 = stablehlo.constant dense<1> : !d
    %14 = stablehlo.shift_right_logical %s6_2, %13 : !d
    %15 = stablehlo.add %s6_0, %3 : tensor<i32>
    stablehlo.return %15, %12, %14 : tensor<i32>, !d, !d
  }
  return %6#1 : !d
}

func.func private @as_if_cbrt_cr(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %3 = stablehlo.constant dense<1> : !d
  %4 = stablehlo.subtract %1, %3 : !d
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!d, !d) -> !b
  %6 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %7:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %8 = stablehlo.constant dense<3> : !d
  %9 = stablehlo.divide %7#1, %8 : !d
  %10 = stablehlo.remainder %7#1, %8 : !d
  %11 = stablehlo.shift_left %7#0, %10 : !d
  %12 = func.call @asif_m64_cbrt_guess(%7#0, %10) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x40000000000000> : !d
  %14 = stablehlo.compare LT, %12, %13, UNSIGNED : (!d, !d) -> !b
  %15 = func.call @asif_m64_cbrt_above(%11, %12) : (!d, !d) -> !w
  %16 = stablehlo.constant dense<0> : !w
  %17 = stablehlo.compare NE, %15, %16, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.and %14, %17 : !b
  %19 = stablehlo.add %12, %3 : !d
  %20 = func.call @asif_m64_cbrt_above(%11, %19) : (!d, !d) -> !w
  %21 = stablehlo.compare NE, %20, %16, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.not %21 : !b
  %23 = stablehlo.and %18, %22 : !b
  %24 = stablehlo.not %23 : !b
  %25 = func.call @asif_m64_cbrt_search(%11) : (!d) -> !d
  %26 = stablehlo.select %24, %25, %12 : !b, !d
  %27 = stablehlo.constant dense<0x8000000000000000> : !d
  %28 = stablehlo.and %arg0, %27 : !d
  %29 = stablehlo.constant dense<664> : !d
  %30 = stablehlo.add %9, %29 : !d
  %31 = stablehlo.constant dense<52> : !d
  %32 = stablehlo.shift_left %30, %31 : !d
  %33 = stablehlo.add %28, %32 : !d
  %34 = stablehlo.add %33, %26 : !d
  %35 = stablehlo.select %5, %6, %34 : !b, !d
  return %35 : !d
}

func.func private @soft_sqrt(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = func.call @soft_nan(%1) : (!d) -> !b
  %3 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0> : !d
  %5 = stablehlo.compare NE, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.or %2, %6 : !b
  %8 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %9 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.and %13#1, %14 : !d
  %16 = stablehlo.shift_left %13#0, %15 : !d
  %17 = stablehlo.constant dense<10> : !d
  %18 = stablehlo.shift_left %16, %17 : !d
  %19 = stablehlo.constant dense<0> : tensor<i32>
  %20 = stablehlo.constant dense<1> : tensor<i32>
  %21 = stablehlo.constant dense<55> : tensor<i32>
  %22:4 = stablehlo.while(%s22_0 = %19, %s22_1 = %4, %s22_2 = %4, %s22_3 = %18) : tensor<i32>, !d, !d, !d
  cond {
    %23 = stablehlo.compare LT, %s22_0, %21, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %23 : tensor<i1>
  } do {
    %24 = stablehlo.constant dense<2> : !d
    %25 = stablehlo.shift_left %s22_2, %24 : !d
    %26 = stablehlo.constant dense<62> : !d
    %27 = stablehlo.shift_right_logical %s22_3, %26 : !d
    %28 = stablehlo.or %25, %27 : !d
    %29 = stablehlo.shift_left %s22_1, %24 : !d
    %30 = stablehlo.or %29, %14 : !d
    %31 = stablehlo.compare LE, %30, %28, UNSIGNED : (!d, !d) -> !b
    %32 = stablehlo.shift_left %s22_1, %14 : !d
    %33 = stablehlo.add %32, %14 : !d
    %34 = stablehlo.shift_left %s22_1, %14 : !d
    %35 = stablehlo.select %31, %33, %34 : !b, !d
    %36 = stablehlo.subtract %28, %30 : !d
    %37 = stablehlo.select %31, %36, %28 : !b, !d
    %38 = stablehlo.shift_left %s22_3, %24 : !d
    %39 = stablehlo.add %s22_0, %20 : tensor<i32>
    stablehlo.return %39, %35, %37, %38 : tensor<i32>, !d, !d, !d
  }
  %40 = stablehlo.shift_left %22#1, %14 : !d
  %41 = stablehlo.compare EQ, %22#2, %4, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.select %41, %4, %14 : !b, !d
  %43 = stablehlo.or %40, %42 : !d
  %44 = stablehlo.constant dense<7> : !d
  %45 = stablehlo.shift_left %43, %44 : !d
  %46 = stablehlo.shift_right_logical %13#1, %14 : !d
  %47 = stablehlo.constant dense<1661> : !d
  %48 = stablehlo.add %46, %47 : !d
  %49 = func.call @asif_m64_round_even(%45, %4, %48) : (!d, !d, !d) -> !d
  %50 = stablehlo.select %12, %arg0, %49 : !b, !d
  %51 = stablehlo.select %7, %8, %50 : !b, !d
  return %51 : !d
}

func.func private @soft_div(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.xor %arg0, %arg1 : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.and %3, %4 : !d
  %6 = func.call @soft_nan(%1) : (!d) -> !b
  %7 = func.call @soft_nan(%2) : (!d) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0> : !d
  %10 = stablehlo.compare EQ, %1, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.compare EQ, %2, %9, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %10, %11 : !b
  %13 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %14 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.compare EQ, %2, %13, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.and %14, %15 : !b
  %17 = stablehlo.or %12, %16 : !b
  %18 = stablehlo.or %8, %17 : !b
  %19 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %20 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.compare EQ, %2, %9, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23 = stablehlo.or %5, %13 : !d
  %24 = stablehlo.compare EQ, %1, %9, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.compare EQ, %2, %13, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.or %24, %25 : !b
  %27:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %28:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %29 = stablehlo.compare LE, %28#0, %27#0, UNSIGNED : (!d, !d) -> !b
  %30 = stablehlo.constant dense<1> : !d
  %31 = stablehlo.select %29, %30, %9 : !b, !d
  %32 = stablehlo.compare LE, %28#0, %27#0, UNSIGNED : (!d, !d) -> !b
  %33 = stablehlo.subtract %27#0, %28#0 : !d
  %34 = stablehlo.select %32, %33, %27#0 : !b, !d
  %35 = stablehlo.constant dense<0> : tensor<i32>
  %36 = stablehlo.constant dense<1> : tensor<i32>
  %37 = stablehlo.constant dense<55> : tensor<i32>
  %38:3 = stablehlo.while(%s38_0 = %35, %s38_1 = %31, %s38_2 = %34) : tensor<i32>, !d, !d
  cond {
    %39 = stablehlo.compare LT, %s38_0, %37, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %39 : tensor<i1>
  } do {
    %40 = stablehlo.shift_left %s38_2, %30 : !d
    %41 = stablehlo.compare LE, %28#0, %40, UNSIGNED : (!d, !d) -> !b
    %42 = stablehlo.shift_left %s38_1, %30 : !d
    %43 = stablehlo.add %42, %30 : !d
    %44 = stablehlo.shift_left %s38_1, %30 : !d
    %45 = stablehlo.select %41, %43, %44 : !b, !d
    %46 = stablehlo.subtract %40, %28#0 : !d
    %47 = stablehlo.select %41, %46, %40 : !b, !d
    %48 = stablehlo.add %s38_0, %36 : tensor<i32>
    stablehlo.return %48, %45, %47 : tensor<i32>, !d, !d
  }
  %49 = stablehlo.shift_left %38#1, %30 : !d
  %50 = stablehlo.compare EQ, %38#2, %9, UNSIGNED : (!d, !d) -> !b
  %51 = stablehlo.select %50, %9, %30 : !b, !d
  %52 = stablehlo.or %49, %51 : !d
  %53 = stablehlo.constant dense<5> : !d
  %54 = stablehlo.shift_left %52, %53 : !d
  %55 = stablehlo.subtract %27#1, %28#1 : !d
  %56 = stablehlo.constant dense<2199> : !d
  %57 = stablehlo.add %55, %56 : !d
  %58 = func.call @soft_store(%54, %9, %57, %5) : (!d, !d, !d, !d) -> !d
  %59 = stablehlo.select %26, %5, %58 : !b, !d
  %60 = stablehlo.select %22, %23, %59 : !b, !d
  %61 = stablehlo.select %18, %19, %60 : !b, !d
  return %61 : !d
}

func.func private @asif_m64_rsqrt_guess(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %1 = stablehlo.add %arg0, %0 : !d
  %2 = stablehlo.constant dense<52> : !d
  %3 = stablehlo.shift_left %arg1, %2 : !d
  %4 = stablehlo.add %1, %3 : !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = func.call @soft_sqrt(%4) : (!d) -> !d
  %7 = func.call @soft_div(%5, %6) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%7, %7) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x8000000000000000> : !d
  %10 = stablehlo.xor %4, %9 : !d
  %11 = stablehlo.xor %8, %9 : !d
  %12 = func.call @soft_fma(%7, %7, %11) : (!d, !d, !d) -> !d
  %13 = stablehlo.xor %4, %9 : !d
  %14 = func.call @soft_fma(%13, %8, %5) : (!d, !d, !d) -> !d
  %15 = func.call @soft_fma(%10, %12, %14) : (!d, !d, !d) -> !d
  %16 = func.call @soft_mul(%0, %7) : (!d, !d) -> !d
  %17 = func.call @soft_fma(%16, %15, %7) : (!d, !d, !d) -> !d
  %18 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %19 = stablehlo.subtract %17, %18 : !d
  return %19 : !d
}

func.func private @asif_m64_rsqrt_above(%arg0: !d, %arg1: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @u64_mul_wide(%3, %3) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_mul_high(%5#0, %5#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<32> : !d
  %8 = stablehlo.shift_right_logical %6#0, %7 : !d
  %9 = stablehlo.compare EQ, %4, %4, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare EQ, %8, %4, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.and %9, %10 : !b
  %12 = stablehlo.convert %11 : (!b) -> !w
  return %12 : !w
}

func.func private @asif_m64_rsqrt_search(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0x20000000000000> : !d
  %2 = stablehlo.constant dense<0> : tensor<i32>
  %3 = stablehlo.constant dense<1> : tensor<i32>
  %4 = stablehlo.constant dense<54> : tensor<i32>
  %5 = stablehlo.constant dense<0> : !w
  %6:3 = stablehlo.while(%s6_0 = %2, %s6_1 = %0, %s6_2 = %1) : tensor<i32>, !d, !d
  cond {
    %7 = stablehlo.compare LT, %s6_0, %4, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %7 : tensor<i1>
  } do {
    %8 = stablehlo.add %s6_1, %s6_2 : !d
    %9 = func.call @asif_m64_rsqrt_above(%arg0, %8) : (!d, !d) -> !w
    %10 = stablehlo.compare NE, %9, %5, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.add %s6_1, %s6_2 : !d
    %12 = stablehlo.select %10, %11, %s6_1 : !b, !d
    %13 = stablehlo.constant dense<1> : !d
    %14 = stablehlo.shift_right_logical %s6_2, %13 : !d
    %15 = stablehlo.add %s6_0, %3 : tensor<i32>
    stablehlo.return %15, %12, %14 : tensor<i32>, !d, !d
  }
  return %6#1 : !d
}

func.func private @as_if_rsqrt_cr(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = func.call @soft_sqrt(%arg0) : (!d) -> !d
  %6 = func.call @soft_div(%4, %5) : (!d, !d) -> !d
  %7:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %8 = stablehlo.constant dense<2> : !d
  %9 = stablehlo.remainder %7#1, %8 : !d
  %10 = stablehlo.shift_left %7#0, %9 : !d
  %11 = func.call @asif_m64_rsqrt_guess(%7#0, %9) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x40000000000000> : !d
  %13 = stablehlo.compare LT, %11, %12, UNSIGNED : (!d, !d) -> !b
  %14 = func.call @asif_m64_rsqrt_above(%10, %11) : (!d, !d) -> !w
  %15 = stablehlo.constant dense<0> : !w
  %16 = stablehlo.compare NE, %14, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.and %13, %16 : !b
  %18 = stablehlo.add %11, %1 : !d
  %19 = func.call @asif_m64_rsqrt_above(%10, %18) : (!d, !d) -> !w
  %20 = stablehlo.compare NE, %19, %15, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.not %20 : !b
  %22 = stablehlo.and %17, %21 : !b
  %23 = stablehlo.not %22 : !b
  %24 = func.call @asif_m64_rsqrt_search(%10) : (!d) -> !d
  %25 = stablehlo.select %23, %24, %11 : !b, !d
  %26 = stablehlo.constant dense<1558> : !d
  %27 = stablehlo.divide %7#1, %8 : !d
  %28 = stablehlo.subtract %26, %27 : !d
  %29 = stablehlo.constant dense<52> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %30, %25 : !d
  %32 = stablehlo.select %3, %6, %31 : !b, !d
  return %32 : !d
}

func.func private @as_if_fma_cr(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.and %arg2, %0 : !d
  %4 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.subtract %1, %5 : !d
  %7 = stablehlo.compare LE, %4, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.subtract %2, %5 : !d
  %9 = stablehlo.compare LE, %4, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.or %7, %9 : !b
  %11 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %12 = func.call @soft_add(%11, %arg2) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %14 = stablehlo.compare LE, %13, %3, UNSIGNED : (!d, !d) -> !b
  %15 = func.call @soft_add(%arg0, %arg2) : (!d, !d) -> !d
  %16 = stablehlo.constant dense<0> : !d
  %17 = stablehlo.compare EQ, %3, %16, UNSIGNED : (!d, !d) -> !b
  %18 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %19:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %20:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %21:2 = func.call @asif_m64_normalize(%3) : (!d) -> (!d, !d)
  %22:2 = func.call @u64_mul_wide(%19#0, %20#0) : (!d, !d) -> (!d, !d)
  %23 = stablehlo.constant dense<20> : !d
  %24 = stablehlo.shift_left %22#0, %23 : !d
  %25 = stablehlo.constant dense<44> : !d
  %26 = stablehlo.shift_right_logical %22#1, %25 : !d
  %27 = stablehlo.or %24, %26 : !d
  %28 = stablehlo.shift_left %22#1, %23 : !d
  %29 = stablehlo.add %19#1, %20#1 : !d
  %30 = stablehlo.constant dense<52> : !d
  %31 = stablehlo.add %29, %30 : !d
  %32 = stablehlo.xor %arg0, %arg1 : !d
  %33 = stablehlo.constant dense<0x8000000000000000> : !d
  %34 = stablehlo.and %32, %33 : !d
  %35 = stablehlo.constant dense<8> : !d
  %36 = stablehlo.shift_left %21#0, %35 : !d
  %37 = stablehlo.constant dense<1126> : !d
  %38 = stablehlo.add %21#1, %37 : !d
  %39 = stablehlo.and %arg2, %33 : !d
  %40 = stablehlo.compare LT, %31, %38, UNSIGNED : (!d, !d) -> !b
  %41:4 = func.call @asif_m64_add_odd(%36, %16, %38, %39, %27, %28, %31, %34) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %42:4 = func.call @asif_m64_add_odd(%27, %28, %31, %34, %36, %16, %38, %39) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d)
  %43 = stablehlo.select %40, %41#0, %42#0 : !b, !d
  %44 = stablehlo.select %40, %41#1, %42#1 : !b, !d
  %45 = stablehlo.select %40, %41#2, %42#2 : !b, !d
  %46 = stablehlo.select %40, %41#3, %42#3 : !b, !d
  %47 = stablehlo.compare EQ, %43, %16, UNSIGNED : (!d, !d) -> !b
  %48 = stablehlo.compare EQ, %44, %16, UNSIGNED : (!d, !d) -> !b
  %49 = stablehlo.and %47, %48 : !b
  %50 = func.call @asif_m64_zeros(%43, %44) : (!d, !d) -> !d
  %51 = stablehlo.subtract %50, %5 : !d
  %52:2 = func.call @u128_shl(%43, %44, %51) : (!d, !d, !d) -> (!d, !d)
  %53 = stablehlo.subtract %45, %51 : !d
  %54 = func.call @asif_m64_round_even(%52#0, %52#1, %53) : (!d, !d, !d) -> !d
  %55 = stablehlo.add %46, %54 : !d
  %56 = stablehlo.select %49, %16, %55 : !b, !d
  %57 = stablehlo.select %17, %18, %56 : !b, !d
  %58 = stablehlo.select %14, %15, %57 : !b, !d
  %59 = stablehlo.select %10, %12, %58 : !b, !d
  return %59 : !d
}

func.func private @u128_divide(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg2, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.select %1, %2, %arg2 : !b, !d
  %4 = stablehlo.divide %arg0, %3 : !d
  %5 = stablehlo.remainder %arg0, %3 : !d
  %6 = stablehlo.constant dense<0> : tensor<i32>
  %7 = stablehlo.constant dense<1> : tensor<i32>
  %8 = stablehlo.constant dense<64> : tensor<i32>
  %9:3 = stablehlo.while(%s9_0 = %6, %s9_1 = %arg1, %s9_2 = %5) : tensor<i32>, !d, !d
  cond {
    %10 = stablehlo.compare LT, %s9_0, %8, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %10 : tensor<i1>
  } do {
    %11 = stablehlo.constant dense<0x7fffffffffffffff> : !d
    %12 = stablehlo.compare LT, %11, %s9_2, UNSIGNED : (!d, !d) -> !b
    %13 = stablehlo.shift_left %s9_2, %2 : !d
    %14 = stablehlo.constant dense<63> : !d
    %15 = stablehlo.shift_right_logical %s9_1, %14 : !d
    %16 = stablehlo.or %13, %15 : !d
    %17 = stablehlo.compare LE, %3, %16, UNSIGNED : (!d, !d) -> !b
    %18 = stablehlo.or %12, %17 : !b
    %19 = stablehlo.subtract %16, %3 : !d
    %20 = stablehlo.select %18, %19, %16 : !b, !d
    %21 = stablehlo.shift_left %s9_1, %2 : !d
    %22 = stablehlo.convert %18 : (!b) -> !d
    %23 = stablehlo.or %21, %22 : !d
    %24 = stablehlo.add %s9_0, %7 : tensor<i32>
    stablehlo.return %24, %23, %20 : tensor<i32>, !d, !d
  }
  %25 = stablehlo.select %1, %0, %4 : !b, !d
  %26 = stablehlo.select %1, %0, %9#1 : !b, !d
  %27 = stablehlo.select %1, %arg1, %9#2 : !b, !d
  return %25, %26, %27 : !d, !d, !d
}

func.func private @asif_m64_wide_mod(%arg0: !d, %arg1: !d, %arg2: !d) -> !d {
  %0 = stablehlo.constant dense<12> : !d
  %1 = stablehlo.compare LT, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.shift_left %arg0, %arg1 : !d
  %3 = stablehlo.constant dense<0> : !d
  %4 = stablehlo.compare EQ, %arg2, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<1> : !d
  %6 = stablehlo.select %4, %5, %arg2 : !b, !d
  %7 = stablehlo.remainder %2, %6 : !d
  %8 = stablehlo.select %4, %2, %7 : !b, !d
  %9:2 = func.call @u128_shl(%3, %arg0, %arg1) : (!d, !d, !d) -> (!d, !d)
  %10:3 = func.call @u128_divide(%9#0, %9#1, %arg2) : (!d, !d, !d) -> (!d, !d, !d)
  %11 = stablehlo.select %1, %8, %10#2 : !b, !d
  return %11 : !d
}

func.func private @asif_m64_exact_code(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.or %arg0, %0 : !d
  %2 = stablehlo.count_leading_zeros %1 : !d
  %3 = stablehlo.convert %2 : (!d) -> !w
  %4 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %5 = stablehlo.convert %4 : (!s) -> !l
  %6 = stablehlo.bitcast_convert %5 : (!l) -> !d
  %7 = stablehlo.constant dense<11> : !d
  %8 = stablehlo.subtract %6, %7 : !d
  %9 = stablehlo.compare LT, %arg1, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.shift_left %arg0, %arg1 : !d
  %11 = stablehlo.subtract %arg1, %8 : !d
  %12 = stablehlo.constant dense<52> : !d
  %13 = stablehlo.shift_left %11, %12 : !d
  %14 = stablehlo.shift_left %arg0, %8 : !d
  %15 = stablehlo.add %13, %14 : !d
  %16 = stablehlo.select %9, %10, %15 : !b, !d
  return %16 : !d
}

func.func private @as_if_fmod_cr(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.compare LT, %4, %2, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.or %7, %8 : !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %14 = func.call @soft_div(%13, %13) : (!d, !d) -> !d
  %15 = stablehlo.constant dense<52> : !d
  %16 = stablehlo.shift_right_logical %1, %15 : !d
  %17 = stablehlo.shift_right_logical %2, %15 : !d
  %18 = stablehlo.constant dense<0xfffffffffffff> : !d
  %19 = stablehlo.and %1, %18 : !d
  %20 = stablehlo.and %2, %18 : !d
  %21 = stablehlo.compare NE, %16, %10, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x10000000000000> : !d
  %23 = stablehlo.add %19, %22 : !d
  %24 = stablehlo.constant dense<1> : !d
  %25 = stablehlo.subtract %16, %24 : !d
  %26 = stablehlo.select %21, %23, %19 : !b, !d
  %27 = stablehlo.select %21, %25, %16 : !b, !d
  %28 = stablehlo.compare NE, %17, %10, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.add %20, %22 : !d
  %30 = stablehlo.subtract %17, %24 : !d
  %31 = stablehlo.select %28, %29, %20 : !b, !d
  %32 = stablehlo.select %28, %30, %17 : !b, !d
  %33 = stablehlo.subtract %27, %32 : !d
  %34 = stablehlo.constant dense<64> : !d
  %35 = stablehlo.divide %33, %34 : !d
  %36 = stablehlo.convert %35 : (!d) -> !w
  %37 = stablehlo.constant dense<0> : !w
  %38 = stablehlo.constant dense<0> : tensor<i32>
  %39 = stablehlo.constant dense<1> : tensor<i32>
  %40 = stablehlo.constant dense<32> : tensor<i32>
  %41:3 = stablehlo.while(%s41_0 = %38, %s41_1 = %37, %s41_2 = %26) : tensor<i32>, !w, !d
  cond {
    %42 = stablehlo.compare LT, %s41_0, %40, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %42 : tensor<i1>
  } do {
    %43 = func.call @asif_m64_wide_mod(%s41_2, %34, %31) : (!d, !d, !d) -> !d
    %44 = stablehlo.add %37, %s41_1 : !w
    %45 = stablehlo.bitcast_convert %44 : (!w) -> !s
    %46 = stablehlo.bitcast_convert %36 : (!w) -> !s
    %47 = stablehlo.compare LT, %45, %46, SIGNED : (!s, !s) -> !b
    %48 = stablehlo.select %47, %43, %s41_2 : !b, !d
    %49 = stablehlo.add %s41_0, %39 : tensor<i32>
    %50 = stablehlo.constant dense<1> : !w
    %51 = stablehlo.add %s41_1, %50 : !w
    stablehlo.return %49, %51, %48 : tensor<i32>, !w, !d
  }
  %52 = stablehlo.remainder %33, %34 : !d
  %53 = func.call @asif_m64_wide_mod(%41#2, %52, %31) : (!d, !d, !d) -> !d
  %54 = stablehlo.constant dense<0x8000000000000000> : !d
  %55 = stablehlo.and %arg0, %54 : !d
  %56 = stablehlo.compare EQ, %53, %10, UNSIGNED : (!d, !d) -> !b
  %57 = func.call @asif_m64_exact_code(%53, %32) : (!d, !d) -> !d
  %58 = stablehlo.add %55, %57 : !d
  %59 = stablehlo.select %56, %55, %58 : !b, !d
  %60 = stablehlo.select %12, %14, %59 : !b, !d
  %61 = stablehlo.select %6, %arg0, %60 : !b, !d
  return %61 : !d
}

func.func private @asif_m64_hypot_sum(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d, !d, !d) {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg1 : !d
  %2 = stablehlo.multiply %0, %arg1 : !d
  %3:2 = func.call @u64_mul_wide(%1, %2) : (!d, !d) -> (!d, !d)
  %4 = stablehlo.multiply %0, %arg0 : !d
  %5 = stablehlo.multiply %0, %arg0 : !d
  %6:2 = func.call @u64_mul_wide(%4, %5) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.multiply %0, %arg2 : !d
  %8:2 = func.call @u128_shr(%3#0, %3#1, %7) : (!d, !d, !d) -> (!d, !d)
  %9:2 = func.call @u128_add(%6#0, %6#1, %8#0, %8#1) : (!d, !d, !d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<1> : !d
  %11 = stablehlo.multiply %0, %arg2 : !d
  %12 = stablehlo.shift_left %10, %11 : !d
  %13 = stablehlo.subtract %12, %10 : !d
  %14 = stablehlo.and %3#1, %13 : !d
  %15 = stablehlo.constant dense<44> : !d
  %16 = stablehlo.shift_right_logical %9#0, %15 : !d
  return %9#0, %9#1, %14, %16 : !d, !d, !d, !d
}

func.func private @soft_integer(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.convert %5 : (!w) -> !d
  %7 = stablehlo.shift_left %arg0, %6 : !d
  %8 = stablehlo.constant dense<63> : !d
  %9 = stablehlo.shift_left %0, %8 : !d
  %10 = stablehlo.shift_right_logical %7, %2 : !d
  %11 = stablehlo.or %9, %10 : !d
  %12 = stablehlo.shift_left %7, %8 : !d
  %13 = stablehlo.constant dense<2261> : !d
  %14 = stablehlo.subtract %13, %6 : !d
  %15 = func.call @asif_m64_round_even(%11, %12, %14) : (!d, !d, !d) -> !d
  %16 = stablehlo.add %arg1, %15 : !d
  %17 = stablehlo.select %1, %0, %16 : !b, !d
  return %17 : !d
}

func.func private @soft_of_u64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = func.call @soft_integer(%arg0, %0) : (!d, !d) -> !d
  return %1 : !d
}

func.func private @soft_sub(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.xor %arg1, %0 : !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  return %2 : !d
}

func.func private @soft_ordered(%arg0: !d, %arg1: !d) -> !b {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = func.call @soft_nan(%1) : (!d) -> !b
  %3 = stablehlo.and %arg1, %0 : !d
  %4 = func.call @soft_nan(%3) : (!d) -> !b
  %5 = stablehlo.or %2, %4 : !b
  %6 = stablehlo.not %5 : !b
  return %6 : !b
}

func.func private @soft_key(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.compare EQ, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.add %3, %1 : !d
  %5 = stablehlo.subtract %3, %1 : !d
  %6 = stablehlo.select %2, %4, %5 : !b, !d
  return %6 : !d
}

func.func private @soft_lt(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}

func.func private @asif_m64_hypot_guess(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = func.call @soft_of_u64(%arg0) : (!d) -> !d
  %1 = func.call @soft_of_u64(%arg1) : (!d) -> !d
  %2 = stablehlo.constant dense<1023> : !d
  %3 = stablehlo.subtract %2, %arg2 : !d
  %4 = stablehlo.constant dense<52> : !d
  %5 = stablehlo.shift_left %3, %4 : !d
  %6 = func.call @soft_mul(%1, %5) : (!d, !d) -> !d
  %7 = func.call @soft_mul(%0, %0) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%6, %6) : (!d, !d) -> !d
  %9 = func.call @soft_add(%7, %8) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%7, %9) : (!d, !d) -> !d
  %11 = func.call @soft_add(%10, %8) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x8000000000000000> : !d
  %13 = stablehlo.xor %7, %12 : !d
  %14 = func.call @soft_fma(%0, %0, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.xor %8, %12 : !d
  %16 = func.call @soft_fma(%6, %6, %15) : (!d, !d, !d) -> !d
  %17 = func.call @soft_add(%14, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%11, %17) : (!d, !d) -> !d
  %19 = func.call @soft_sqrt(%9) : (!d) -> !d
  %20 = stablehlo.xor %19, %12 : !d
  %21 = func.call @soft_fma(%20, %19, %9) : (!d, !d, !d) -> !d
  %22 = func.call @soft_add(%21, %18) : (!d, !d) -> !d
  %23 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %24 = func.call @soft_div(%23, %19) : (!d, !d) -> !d
  %25 = func.call @soft_mul(%22, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%19, %25) : (!d, !d) -> !d
  %27 = stablehlo.constant dense<0x4330000000000000> : !d
  %28 = func.call @soft_lt(%26, %27) : (!d, !d) -> !b
  %29 = func.call @soft_add(%26, %27) : (!d, !d) -> !d
  %30 = stablehlo.subtract %29, %27 : !d
  %31 = stablehlo.constant dense<1074> : !d
  %32 = stablehlo.add %31, %arg3 : !d
  %33 = stablehlo.shift_left %32, %4 : !d
  %34 = stablehlo.subtract %26, %33 : !d
  %35 = stablehlo.select %28, %30, %34 : !b, !d
  return %35 : !d
}

func.func private @asif_m64_hypot_above(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d) -> !w {
  %0 = stablehlo.constant dense<2> : !d
  %1 = stablehlo.multiply %0, %arg4 : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.subtract %1, %2 : !d
  %4 = stablehlo.shift_left %3, %arg3 : !d
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u64_mul_wide(%4, %4) : (!d, !d) -> (!d, !d)
  %7 = func.call @u128_lt(%6#0, %6#1, %arg0, %arg1) : (!d, !d, !d, !d) -> !b
  %8 = stablehlo.compare EQ, %6#0, %arg0, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.compare EQ, %6#1, %arg1, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.and %8, %9 : !b
  %11 = stablehlo.compare NE, %arg2, %5, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %arg4, %2 : !d
  %13 = stablehlo.compare EQ, %12, %5, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.or %7, %15 : !b
  %17 = stablehlo.convert %16 : (!b) -> !w
  return %17 : !w
}

func.func private @asif_m64_hypot_search(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0x20000000000000> : !d
  %2 = stablehlo.constant dense<0> : tensor<i32>
  %3 = stablehlo.constant dense<1> : tensor<i32>
  %4 = stablehlo.constant dense<54> : tensor<i32>
  %5 = stablehlo.constant dense<0> : !w
  %6:3 = stablehlo.while(%s6_0 = %2, %s6_1 = %0, %s6_2 = %1) : tensor<i32>, !d, !d
  cond {
    %7 = stablehlo.compare LT, %s6_0, %4, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %7 : tensor<i1>
  } do {
    %8 = stablehlo.add %s6_1, %s6_2 : !d
    %9 = func.call @asif_m64_hypot_above(%arg0, %arg1, %arg2, %arg3, %8) : (!d, !d, !d, !d, !d) -> !w
    %10 = stablehlo.compare NE, %9, %5, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.add %s6_1, %s6_2 : !d
    %12 = stablehlo.select %10, %11, %s6_1 : !b, !d
    %13 = stablehlo.constant dense<1> : !d
    %14 = stablehlo.shift_right_logical %s6_2, %13 : !d
    %15 = stablehlo.add %s6_0, %3 : tensor<i32>
    stablehlo.return %15, %12, %14 : tensor<i32>, !d, !d
  }
  return %6#1 : !d
}

func.func private @as_if_hypot_cr(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.select %3, %2, %1 : !b, !d
  %5 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.select %5, %1, %2 : !b, !d
  %7 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %8 = stablehlo.compare LE, %7, %4, UNSIGNED : (!d, !d) -> !b
  %9 = stablehlo.compare EQ, %4, %7, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare EQ, %6, %7, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %7, %12 : !b, !d
  %14 = stablehlo.constant dense<52> : !d
  %15 = stablehlo.shift_right_logical %4, %14 : !d
  %16 = stablehlo.shift_right_logical %6, %14 : !d
  %17 = stablehlo.constant dense<0xfffffffffffff> : !d
  %18 = stablehlo.and %4, %17 : !d
  %19 = stablehlo.and %6, %17 : !d
  %20 = stablehlo.constant dense<0> : !d
  %21 = stablehlo.compare NE, %15, %20, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x10000000000000> : !d
  %23 = stablehlo.add %18, %22 : !d
  %24 = stablehlo.constant dense<1> : !d
  %25 = stablehlo.subtract %15, %24 : !d
  %26 = stablehlo.select %21, %23, %18 : !b, !d
  %27 = stablehlo.select %21, %25, %15 : !b, !d
  %28 = stablehlo.compare NE, %16, %20, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.add %19, %22 : !d
  %30 = stablehlo.subtract %16, %24 : !d
  %31 = stablehlo.select %28, %29, %19 : !b, !d
  %32 = stablehlo.select %28, %30, %16 : !b, !d
  %33 = stablehlo.subtract %27, %32 : !d
  %34 = stablehlo.constant dense<26> : !d
  %35 = stablehlo.compare LT, %34, %33, UNSIGNED : (!d, !d) -> !b
  %36 = stablehlo.compare EQ, %6, %20, UNSIGNED : (!d, !d) -> !b
  %37 = stablehlo.or %35, %36 : !b
  %38:4 = func.call @asif_m64_hypot_sum(%26, %31, %33) : (!d, !d, !d) -> (!d, !d, !d, !d)
  %39 = func.call @asif_m64_hypot_guess(%26, %31, %33, %38#3) : (!d, !d, !d, !d) -> !d
  %40 = stablehlo.constant dense<0x40000000000000> : !d
  %41 = stablehlo.compare LT, %39, %40, UNSIGNED : (!d, !d) -> !b
  %42 = func.call @asif_m64_hypot_above(%38#0, %38#1, %38#2, %38#3, %39) : (!d, !d, !d, !d, !d) -> !w
  %43 = stablehlo.constant dense<0> : !w
  %44 = stablehlo.compare NE, %42, %43, UNSIGNED : (!w, !w) -> !b
  %45 = stablehlo.and %41, %44 : !b
  %46 = stablehlo.add %39, %24 : !d
  %47 = func.call @asif_m64_hypot_above(%38#0, %38#1, %38#2, %38#3, %46) : (!d, !d, !d, !d, !d) -> !w
  %48 = stablehlo.compare NE, %47, %43, UNSIGNED : (!w, !w) -> !b
  %49 = stablehlo.not %48 : !b
  %50 = stablehlo.and %45, %49 : !b
  %51 = stablehlo.not %50 : !b
  %52 = func.call @asif_m64_hypot_search(%38#0, %38#1, %38#2, %38#3) : (!d, !d, !d, !d) -> !d
  %53 = stablehlo.select %51, %52, %39 : !b, !d
  %54 = stablehlo.add %27, %38#3 : !d
  %55 = stablehlo.shift_left %54, %14 : !d
  %56 = stablehlo.add %55, %53 : !d
  %57 = stablehlo.compare LT, %56, %7, UNSIGNED : (!d, !d) -> !b
  %58 = stablehlo.select %57, %56, %7 : !b, !d
  %59 = stablehlo.select %37, %4, %58 : !b, !d
  %60 = stablehlo.select %8, %13, %59 : !b, !d
  return %60 : !d
}

func.func private @soft_widen(%arg0: !w) -> !d {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.convert %1 : (!w) -> !d
  %3 = stablehlo.constant dense<0x80000000> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.convert %4 : (!w) -> !d
  %6 = stablehlo.constant dense<32> : !d
  %7 = stablehlo.shift_left %5, %6 : !d
  %8 = stablehlo.constant dense<0x7f800000> : !d
  %9 = stablehlo.compare LT, %8, %2, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %11 = stablehlo.compare EQ, %2, %8, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %13 = stablehlo.or %7, %12 : !d
  %14 = stablehlo.constant dense<0> : !d
  %15 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.constant dense<0x800000> : !d
  %17 = stablehlo.compare LE, %16, %2, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.constant dense<29> : !d
  %19 = stablehlo.shift_left %2, %18 : !d
  %20 = stablehlo.constant dense<0x3800000000000000> : !d
  %21 = stablehlo.add %19, %20 : !d
  %22 = stablehlo.or %7, %21 : !d
  %23 = stablehlo.constant dense<1> : !d
  %24 = stablehlo.or %2, %23 : !d
  %25 = stablehlo.count_leading_zeros %24 : !d
  %26 = stablehlo.convert %25 : (!d) -> !w
  %27 = stablehlo.convert %26 : (!w) -> !d
  %28 = stablehlo.constant dense<11> : !d
  %29 = stablehlo.subtract %27, %28 : !d
  %30 = stablehlo.constant dense<925> : !d
  %31 = stablehlo.subtract %30, %29 : !d
  %32 = stablehlo.constant dense<52> : !d
  %33 = stablehlo.shift_left %31, %32 : !d
  %34 = stablehlo.shift_left %2, %29 : !d
  %35 = stablehlo.add %33, %34 : !d
  %36 = stablehlo.or %7, %35 : !d
  %37 = stablehlo.select %17, %22, %36 : !b, !d
  %38 = stablehlo.select %15, %7, %37 : !b, !d
  %39 = stablehlo.select %11, %13, %38 : !b, !d
  %40 = stablehlo.select %9, %10, %39 : !b, !d
  return %40 : !d
}

func.func private @asif_m64_two_sum(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %1 = func.call @soft_sub(%0, %arg0) : (!d, !d) -> !d
  %2 = func.call @soft_sub(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg0, %2) : (!d, !d) -> !d
  %4 = func.call @soft_sub(%arg1, %1) : (!d, !d) -> !d
  %5 = func.call @soft_add(%3, %4) : (!d, !d) -> !d
  return %0, %5 : !d, !d
}

func.func private @soft_narrow(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<32> : !d
  %5 = stablehlo.shift_right_logical %3, %4 : !d
  %6 = stablehlo.convert %5 : (!d) -> !w
  %7 = func.call @soft_nan(%1) : (!d) -> !b
  %8 = stablehlo.constant dense<0x7fc00000> : !w
  %9 = stablehlo.constant dense<52> : !d
  %10 = stablehlo.shift_right_logical %1, %9 : !d
  %11 = stablehlo.constant dense<872> : !d
  %12 = stablehlo.compare LT, %10, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<1151> : !d
  %14 = stablehlo.compare LE, %13, %10, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x7f800000> : !w
  %16 = stablehlo.or %6, %15 : !w
  %17 = stablehlo.constant dense<0xfffffffffffff> : !d
  %18 = stablehlo.and %1, %17 : !d
  %19 = stablehlo.constant dense<0x10000000000000> : !d
  %20 = stablehlo.or %18, %19 : !d
  %21 = stablehlo.constant dense<897> : !d
  %22 = stablehlo.compare LT, %10, %21, UNSIGNED : (!d, !d) -> !b
  %23 = stablehlo.constant dense<926> : !d
  %24 = stablehlo.subtract %23, %10 : !d
  %25 = stablehlo.constant dense<29> : !d
  %26 = stablehlo.select %22, %24, %25 : !b, !d
  %27 = stablehlo.compare LT, %10, %21, UNSIGNED : (!d, !d) -> !b
  %28 = stablehlo.constant dense<0> : !d
  %29 = stablehlo.subtract %10, %21 : !d
  %30 = stablehlo.select %27, %28, %29 : !b, !d
  %31 = stablehlo.shift_right_logical %20, %26 : !d
  %32 = stablehlo.shift_left %31, %26 : !d
  %33 = stablehlo.subtract %20, %32 : !d
  %34 = stablehlo.constant dense<1> : !d
  %35 = stablehlo.subtract %26, %34 : !d
  %36 = stablehlo.shift_left %34, %35 : !d
  %37 = stablehlo.constant dense<23> : !d
  %38 = stablehlo.shift_left %30, %37 : !d
  %39 = stablehlo.add %38, %31 : !d
  %40 = stablehlo.compare LT, %36, %33, UNSIGNED : (!d, !d) -> !b
  %41 = stablehlo.compare EQ, %33, %36, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.and %31, %34 : !d
  %43 = stablehlo.compare NE, %42, %28, UNSIGNED : (!d, !d) -> !b
  %44 = stablehlo.and %41, %43 : !b
  %45 = stablehlo.or %40, %44 : !b
  %46 = stablehlo.add %39, %34 : !d
  %47 = stablehlo.select %45, %46, %39 : !b, !d
  %48 = stablehlo.convert %47 : (!d) -> !w
  %49 = stablehlo.or %6, %48 : !w
  %50 = stablehlo.select %14, %16, %49 : !b, !w
  %51 = stablehlo.select %12, %6, %50 : !b, !w
  %52 = stablehlo.select %7, %8, %51 : !b, !w
  return %52 : !w
}

func.func private @as_if_fmaf_cr(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = func.call @soft_widen(%arg0) : (!w) -> !d
  %1 = func.call @soft_widen(%arg1) : (!w) -> !d
  %2 = func.call @soft_mul(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_widen(%arg2) : (!w) -> !d
  %4:2 = func.call @asif_m64_two_sum(%2, %3) : (!d, !d) -> (!d, !d)
  %5 = stablehlo.constant dense<0> : !d
  %6 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %7 = stablehlo.and %4#1, %6 : !d
  %8 = func.call @soft_lt(%5, %7) : (!d, !d) -> !b
  %9 = stablehlo.constant dense<1> : !d
  %10 = stablehlo.and %4#0, %9 : !d
  %11 = stablehlo.compare EQ, %10, %5, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.and %8, %11 : !b
  %13 = func.call @soft_lt(%5, %4#0) : (!d, !d) -> !b
  %14 = func.call @soft_lt(%5, %4#1) : (!d, !d) -> !b
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!b, !b) -> !b
  %16 = stablehlo.add %4#0, %9 : !d
  %17 = stablehlo.subtract %4#0, %9 : !d
  %18 = stablehlo.select %15, %16, %17 : !b, !d
  %19 = stablehlo.select %12, %18, %4#0 : !b, !d
  %20 = func.call @soft_narrow(%19) : (!d) -> !w
  return %20 : !w
}

func.func private @soft32_nan(%arg0: !w) -> !b {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.compare LT, %0, %arg0, UNSIGNED : (!w, !w) -> !b
  return %1 : !b
}

func.func private @soft32_part(%arg0: !w) -> (!w, !w) {
  %0 = stablehlo.constant dense<0x800000> : !w
  %1 = stablehlo.compare LT, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<1> : !w
  %3 = stablehlo.constant dense<0x7fffff> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.or %4, %0 : !w
  %6 = stablehlo.constant dense<23> : !w
  %7 = stablehlo.shift_right_logical %arg0, %6 : !w
  %8 = stablehlo.select %1, %arg0, %5 : !b, !w
  %9 = stablehlo.select %1, %2, %7 : !b, !w
  return %8, %9 : !w, !w
}

func.func private @soft32_high(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<32> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.convert %arg0 : (!d) -> !w
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare EQ, %3, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<1> : !w
  %7 = stablehlo.or %2, %6 : !w
  %8 = stablehlo.select %5, %2, %7 : !b, !w
  return %8 : !w
}

func.func private @soft32_odd(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<31> : !w
  %1 = stablehlo.compare LT, %0, %arg1, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare EQ, %arg0, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<1> : !w
  %5 = stablehlo.select %3, %2, %4 : !b, !w
  %6 = stablehlo.shift_right_logical %arg0, %arg1 : !w
  %7 = stablehlo.shift_left %6, %arg1 : !w
  %8 = stablehlo.compare EQ, %7, %arg0, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.or %6, %4 : !w
  %10 = stablehlo.select %8, %6, %9 : !b, !w
  %11 = stablehlo.select %1, %5, %10 : !b, !w
  return %11 : !w
}

func.func private @soft32_store(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<1> : !w
  %1 = stablehlo.or %arg0, %0 : !w
  %2 = stablehlo.count_leading_zeros %1 : !w
  %3 = stablehlo.compare LT, %2, %arg1, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %2, %arg1 : !b, !w
  %5 = stablehlo.shift_left %arg0, %4 : !w
  %6 = stablehlo.constant dense<8> : !w
  %7 = stablehlo.shift_right_logical %5, %6 : !w
  %8 = stablehlo.constant dense<255> : !w
  %9 = stablehlo.and %5, %8 : !w
  %10 = stablehlo.and %7, %0 : !w
  %11 = stablehlo.add %9, %10 : !w
  %12 = stablehlo.subtract %arg1, %4 : !w
  %13 = stablehlo.constant dense<23> : !w
  %14 = stablehlo.shift_left %12, %13 : !w
  %15 = stablehlo.add %14, %7 : !w
  %16 = stablehlo.constant dense<128> : !w
  %17 = stablehlo.compare LT, %16, %11, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.add %15, %0 : !w
  %19 = stablehlo.select %17, %18, %15 : !b, !w
  %20 = stablehlo.constant dense<0x7f800000> : !w
  %21 = stablehlo.compare LT, %19, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.select %21, %19, %20 : !b, !w
  return %22 : !w
}

func.func private @soft32_place(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.bitcast_convert %arg1 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.subtract %0, %arg1 : !w
  %5 = func.call @soft32_odd(%arg0, %4) : (!w, !w) -> !w
  %6 = stablehlo.select %3, %5, %arg0 : !b, !w
  %7 = stablehlo.select %3, %0, %arg1 : !b, !w
  %8 = func.call @soft32_store(%6, %7) : (!w, !w) -> !w
  return %8 : !w
}

func.func private @soft32_mul(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.xor %arg0, %arg1 : !w
  %4 = stablehlo.constant dense<0x80000000> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = func.call @soft32_nan(%1) : (!w) -> !b
  %7 = func.call @soft32_nan(%2) : (!w) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.constant dense<0x7fc00000> : !w
  %10 = stablehlo.constant dense<0x7f800000> : !w
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.or %11, %12 : !b
  %14 = stablehlo.constant dense<0> : !w
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.or %5, %10 : !w
  %19 = stablehlo.select %17, %9, %18 : !b, !w
  %20 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.compare EQ, %2, %14, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.or %20, %21 : !b
  %23:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %24:2 = func.call @soft32_part(%2) : (!w) -> (!w, !w)
  %25 = stablehlo.convert %23#0 : (!w) -> !d
  %26 = stablehlo.convert %24#0 : (!w) -> !d
  %27 = stablehlo.multiply %25, %26 : !d
  %28 = stablehlo.constant dense<1> : !d
  %29 = stablehlo.or %27, %28 : !d
  %30 = stablehlo.count_leading_zeros %29 : !d
  %31 = stablehlo.convert %30 : (!d) -> !w
  %32 = stablehlo.convert %31 : (!w) -> !d
  %33 = stablehlo.shift_left %27, %32 : !d
  %34 = func.call @soft32_high(%33) : (!d) -> !w
  %35 = stablehlo.add %23#1, %24#1 : !w
  %36 = stablehlo.constant dense<111> : !w
  %37 = stablehlo.subtract %35, %36 : !w
  %38 = stablehlo.subtract %37, %31 : !w
  %39 = func.call @soft32_place(%34, %38) : (!w, !w) -> !w
  %40 = stablehlo.or %5, %39 : !w
  %41 = stablehlo.select %22, %5, %40 : !b, !w
  %42 = stablehlo.select %13, %19, %41 : !b, !w
  %43 = stablehlo.select %8, %9, %42 : !b, !w
  return %43 : !w
}

func.func private @soft32_div(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.xor %arg0, %arg1 : !w
  %4 = stablehlo.constant dense<0x80000000> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = func.call @soft32_nan(%1) : (!w) -> !b
  %7 = func.call @soft32_nan(%2) : (!w) -> !b
  %8 = stablehlo.or %6, %7 : !b
  %9 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0> : !w
  %11 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.constant dense<0x7f800000> : !w
  %13 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.and %9, %14 : !b
  %16 = stablehlo.or %8, %15 : !b
  %17 = stablehlo.constant dense<0x7fc00000> : !w
  %18 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %18, %19 : !b
  %21 = stablehlo.or %5, %12 : !w
  %22 = stablehlo.compare EQ, %1, %10, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.compare EQ, %2, %12, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %22, %23 : !b
  %25:2 = func.call @soft32_part(%1) : (!w) -> (!w, !w)
  %26:2 = func.call @soft32_part(%2) : (!w) -> (!w, !w)
  %27 = stablehlo.constant dense<1> : !w
  %28 = stablehlo.or %25#0, %27 : !w
  %29 = stablehlo.count_leading_zeros %28 : !w
  %30 = stablehlo.or %26#0, %27 : !w
  %31 = stablehlo.count_leading_zeros %30 : !w
  %32 = stablehlo.constant dense<8> : !w
  %33 = stablehlo.subtract %29, %32 : !w
  %34 = stablehlo.shift_left %25#0, %33 : !w
  %35 = stablehlo.subtract %31, %32 : !w
  %36 = stablehlo.shift_left %26#0, %35 : !w
  %37 = stablehlo.compare LE, %36, %34, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.select %37, %27, %10 : !b, !w
  %39 = stablehlo.subtract %34, %36 : !w
  %40 = stablehlo.select %37, %39, %34 : !b, !w
  %41 = stablehlo.constant dense<0> : tensor<i32>
  %42 = stablehlo.constant dense<1> : tensor<i32>
  %43 = stablehlo.constant dense<26> : tensor<i32>
  %44:3 = stablehlo.while(%s44_0 = %41, %s44_1 = %38, %s44_2 = %40) : tensor<i32>, !w, !w
  cond {
    %45 = stablehlo.compare LT, %s44_0, %43, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %45 : tensor<i1>
  } do {
    %46 = stablehlo.shift_left %s44_2, %27 : !w
    %47 = stablehlo.compare LE, %36, %46, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.shift_left %s44_1, %27 : !w
    %49 = stablehlo.add %48, %27 : !w
    %50 = stablehlo.shift_left %s44_1, %27 : !w
    %51 = stablehlo.select %47, %49, %50 : !b, !w
    %52 = stablehlo.subtract %46, %36 : !w
    %53 = stablehlo.select %47, %52, %46 : !b, !w
    %54 = stablehlo.add %s44_0, %42 : tensor<i32>
    stablehlo.return %54, %51, %53 : tensor<i32>, !w, !w
  }
  %55 = stablehlo.shift_left %44#1, %27 : !w
  %56 = stablehlo.compare EQ, %44#2, %10, UNSIGNED : (!w, !w) -> !b
  %57 = stablehlo.select %56, %10, %27 : !b, !w
  %58 = stablehlo.or %55, %57 : !w
  %59 = stablehlo.subtract %25#1, %29 : !w
  %60 = stablehlo.constant dense<130> : !w
  %61 = stablehlo.add %59, %60 : !w
  %62 = stablehlo.subtract %26#1, %31 : !w
  %63 = stablehlo.subtract %61, %62 : !w
  %64 = func.call @soft32_place(%58, %63) : (!w, !w) -> !w
  %65 = stablehlo.or %5, %64 : !w
  %66 = stablehlo.select %24, %5, %65 : !b, !w
  %67 = stablehlo.select %20, %21, %66 : !b, !w
  %68 = stablehlo.select %16, %17, %67 : !b, !w
  return %68 : !w
}

func.func private @asif_m64_shift_mod(%arg0: !d, %arg1: !w, %arg2: !d) -> !d {
  %0 = stablehlo.convert %arg1 : (!w) -> !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %arg2, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.select %3, %4, %arg2 : !b, !d
  %6 = stablehlo.remainder %1, %5 : !d
  %7 = stablehlo.select %3, %1, %6 : !b, !d
  return %7 : !d
}

func.func private @as_if_fmodf_cr(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0x7f800000> : !w
  %5 = stablehlo.compare LE, %2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.compare LE, %4, %1, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.compare LT, %4, %2, UNSIGNED : (!w, !w) -> !b
  %9 = stablehlo.or %7, %8 : !b
  %10 = stablehlo.constant dense<0> : !w
  %11 = stablehlo.compare EQ, %2, %10, UNSIGNED : (!w, !w) -> !b
  %12 = stablehlo.or %9, %11 : !b
  %13 = func.call @soft32_mul(%arg0, %arg1) : (!w, !w) -> !w
  %14 = func.call @soft32_div(%13, %13) : (!w, !w) -> !w
  %15 = stablehlo.constant dense<23> : !w
  %16 = stablehlo.shift_right_logical %1, %15 : !w
  %17 = stablehlo.shift_right_logical %2, %15 : !w
  %18 = stablehlo.constant dense<0x7fffff> : !w
  %19 = stablehlo.and %1, %18 : !w
  %20 = stablehlo.convert %19 : (!w) -> !d
  %21 = stablehlo.and %2, %18 : !w
  %22 = stablehlo.convert %21 : (!w) -> !d
  %23 = stablehlo.compare NE, %16, %10, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.constant dense<0x800000> : !d
  %25 = stablehlo.add %20, %24 : !d
  %26 = stablehlo.constant dense<1> : !w
  %27 = stablehlo.subtract %16, %26 : !w
  %28 = stablehlo.select %23, %25, %20 : !b, !d
  %29 = stablehlo.select %23, %27, %16 : !b, !w
  %30 = stablehlo.compare NE, %17, %10, UNSIGNED : (!w, !w) -> !b
  %31 = stablehlo.add %22, %24 : !d
  %32 = stablehlo.subtract %17, %26 : !w
  %33 = stablehlo.select %30, %31, %22 : !b, !d
  %34 = stablehlo.select %30, %32, %17 : !b, !w
  %35 = stablehlo.subtract %29, %34 : !w
  %36 = stablehlo.constant dense<40> : !w
  %37 = stablehlo.divide %35, %36 : !w
  %38 = stablehlo.constant dense<0> : tensor<i32>
  %39 = stablehlo.constant dense<1> : tensor<i32>
  %40 = stablehlo.constant dense<7> : tensor<i32>
  %41:3 = stablehlo.while(%s41_0 = %38, %s41_1 = %10, %s41_2 = %28) : tensor<i32>, !w, !d
  cond {
    %42 = stablehlo.compare LT, %s41_0, %40, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %42 : tensor<i1>
  } do {
    %43 = func.call @asif_m64_shift_mod(%s41_2, %36, %33) : (!d, !w, !d) -> !d
    %44 = stablehlo.add %10, %s41_1 : !w
    %45 = stablehlo.bitcast_convert %44 : (!w) -> !s
    %46 = stablehlo.bitcast_convert %37 : (!w) -> !s
    %47 = stablehlo.compare LT, %45, %46, SIGNED : (!s, !s) -> !b
    %48 = stablehlo.select %47, %43, %s41_2 : !b, !d
    %49 = stablehlo.add %s41_0, %39 : tensor<i32>
    %50 = stablehlo.add %s41_1, %26 : !w
    stablehlo.return %49, %50, %48 : tensor<i32>, !w, !d
  }
  %51 = stablehlo.remainder %35, %36 : !w
  %52 = func.call @asif_m64_shift_mod(%41#2, %51, %33) : (!d, !w, !d) -> !d
  %53 = func.call @soft_of_u64(%52) : (!d) -> !d
  %54 = stablehlo.constant dense<874> : !w
  %55 = stablehlo.add %34, %54 : !w
  %56 = stablehlo.convert %55 : (!w) -> !d
  %57 = stablehlo.constant dense<52> : !d
  %58 = stablehlo.shift_left %56, %57 : !d
  %59 = func.call @soft_mul(%53, %58) : (!d, !d) -> !d
  %60 = func.call @soft_narrow(%59) : (!d) -> !w
  %61 = stablehlo.constant dense<0x80000000> : !w
  %62 = stablehlo.and %arg0, %61 : !w
  %63 = stablehlo.or %60, %62 : !w
  %64 = stablehlo.select %12, %14, %63 : !b, !w
  %65 = stablehlo.select %6, %arg0, %64 : !b, !w
  return %65 : !w
}

func.func private @soft32_add(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %arg1, %arg0 : !b, !w
  %5 = stablehlo.select %3, %arg0, %arg1 : !b, !w
  %6 = stablehlo.and %4, %0 : !w
  %7 = func.call @soft32_nan(%6) : (!w) -> !b
  %8 = stablehlo.constant dense<0x7fc00000> : !w
  %9 = stablehlo.constant dense<0x7f800000> : !w
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.xor %4, %5 : !w
  %12 = stablehlo.constant dense<0x80000000> : !w
  %13 = stablehlo.compare EQ, %11, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.select %13, %8, %4 : !b, !w
  %15:2 = func.call @soft32_part(%6) : (!w) -> (!w, !w)
  %16 = stablehlo.and %5, %0 : !w
  %17:2 = func.call @soft32_part(%16) : (!w) -> (!w, !w)
  %18 = stablehlo.constant dense<6> : !w
  %19 = stablehlo.shift_left %15#0, %18 : !w
  %20 = stablehlo.shift_left %17#0, %18 : !w
  %21 = stablehlo.subtract %15#1, %17#1 : !w
  %22 = func.call @soft32_odd(%20, %21) : (!w, !w) -> !w
  %23 = stablehlo.xor %4, %5 : !w
  %24 = stablehlo.and %23, %12 : !w
  %25 = stablehlo.constant dense<0> : !w
  %26 = stablehlo.compare EQ, %24, %25, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.add %19, %22 : !w
  %28 = stablehlo.subtract %19, %22 : !w
  %29 = stablehlo.select %26, %27, %28 : !b, !w
  %30 = stablehlo.compare EQ, %29, %25, UNSIGNED : (!w, !w) -> !b
  %31 = stablehlo.and %4, %5 : !w
  %32 = stablehlo.and %31, %12 : !w
  %33 = stablehlo.and %4, %12 : !w
  %34 = stablehlo.constant dense<1> : !w
  %35 = stablehlo.add %15#1, %34 : !w
  %36 = func.call @soft32_store(%29, %35) : (!w, !w) -> !w
  %37 = stablehlo.or %33, %36 : !w
  %38 = stablehlo.select %30, %32, %37 : !b, !w
  %39 = stablehlo.select %10, %14, %38 : !b, !w
  %40 = stablehlo.select %7, %8, %39 : !b, !w
  return %40 : !w
}

func.func private @as_if_hypotf_cr(%arg0: !w, %arg1: !w) -> !w {
  %0 = func.call @soft_widen(%arg0) : (!w) -> !d
  %1 = func.call @soft_widen(%arg0) : (!w) -> !d
  %2 = func.call @soft_mul(%0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_widen(%arg1) : (!w) -> !d
  %4 = func.call @soft_widen(%arg1) : (!w) -> !d
  %5 = func.call @soft_mul(%3, %4) : (!d, !d) -> !d
  %6 = func.call @soft_add(%2, %5) : (!d, !d) -> !d
  %7 = func.call @soft_sqrt(%6) : (!d) -> !d
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LE, %8, %7, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7fffffff> : !w
  %11 = stablehlo.and %arg0, %10 : !w
  %12 = stablehlo.constant dense<0x7f800000> : !w
  %13 = stablehlo.compare EQ, %11, %12, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.and %arg1, %10 : !w
  %15 = stablehlo.compare EQ, %14, %12, UNSIGNED : (!w, !w) -> !b
  %16 = func.call @soft32_add(%arg0, %arg1) : (!w, !w) -> !w
  %17 = stablehlo.select %15, %12, %16 : !b, !w
  %18 = stablehlo.select %13, %12, %17 : !b, !w
  %19 = stablehlo.constant dense<0xfffffff> : !d
  %20 = stablehlo.and %7, %19 : !d
  %21 = stablehlo.constant dense<0> : !d
  %22 = stablehlo.compare EQ, %20, %21, UNSIGNED : (!d, !d) -> !b
  %23 = func.call @soft_lt(%2, %5) : (!d, !d) -> !b
  %24 = stablehlo.select %23, %5, %2 : !b, !d
  %25 = func.call @soft_lt(%2, %5) : (!d, !d) -> !b
  %26 = stablehlo.select %25, %2, %5 : !b, !d
  %27 = func.call @soft_mul(%7, %7) : (!d, !d) -> !d
  %28 = func.call @soft_sub(%27, %24) : (!d, !d) -> !d
  %29 = func.call @soft_lt(%28, %26) : (!d, !d) -> !b
  %30 = stablehlo.constant dense<1> : !d
  %31 = stablehlo.add %7, %30 : !d
  %32 = func.call @soft_lt(%26, %28) : (!d, !d) -> !b
  %33 = stablehlo.subtract %7, %30 : !d
  %34 = stablehlo.select %32, %33, %7 : !b, !d
  %35 = stablehlo.select %29, %31, %34 : !b, !d
  %36 = stablehlo.select %22, %35, %7 : !b, !d
  %37 = func.call @soft_narrow(%36) : (!d) -> !w
  %38 = stablehlo.select %9, %18, %37 : !b, !w
  return %38 : !w
}

func.func private @soft_le(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare LE, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}

func.func private @soft_rint(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = func.call @soft_nan(%1) : (!d) -> !b
  %5 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %6 = stablehlo.constant dense<0x4330000000000000> : !d
  %7 = stablehlo.compare LE, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %9 = stablehlo.compare LE, %1, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %11 = stablehlo.compare LT, %1, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %3, %10 : !d
  %13 = stablehlo.constant dense<1075> : !d
  %14 = stablehlo.constant dense<52> : !d
  %15 = stablehlo.shift_right_logical %1, %14 : !d
  %16 = stablehlo.subtract %13, %15 : !d
  %17 = stablehlo.shift_right_logical %1, %16 : !d
  %18 = stablehlo.shift_left %17, %16 : !d
  %19 = stablehlo.subtract %1, %18 : !d
  %20 = stablehlo.constant dense<1> : !d
  %21 = stablehlo.subtract %16, %20 : !d
  %22 = stablehlo.shift_left %20, %21 : !d
  %23 = stablehlo.compare LT, %22, %19, UNSIGNED : (!d, !d) -> !b
  %24 = stablehlo.compare EQ, %19, %22, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.and %17, %20 : !d
  %26 = stablehlo.constant dense<0> : !d
  %27 = stablehlo.compare NE, %25, %26, UNSIGNED : (!d, !d) -> !b
  %28 = stablehlo.and %24, %27 : !b
  %29 = stablehlo.or %23, %28 : !b
  %30 = stablehlo.add %17, %20 : !d
  %31 = stablehlo.select %29, %30, %17 : !b, !d
  %32 = stablehlo.shift_left %31, %16 : !d
  %33 = stablehlo.or %3, %32 : !d
  %34 = stablehlo.select %11, %12, %33 : !b, !d
  %35 = stablehlo.select %9, %3, %34 : !b, !d
  %36 = stablehlo.select %7, %arg0, %35 : !b, !d
  %37 = stablehlo.select %4, %5, %36 : !b, !d
  return %37 : !d
}

func.func private @soft_to_i64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<52> : !d
  %3 = stablehlo.shift_right_logical %1, %2 : !d
  %4 = stablehlo.constant dense<0xfffffffffffff> : !d
  %5 = stablehlo.and %1, %4 : !d
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.or %5, %6 : !d
  %8 = stablehlo.constant dense<1023> : !d
  %9 = stablehlo.compare LT, %3, %8, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.constant dense<1075> : !d
  %12 = stablehlo.compare LT, %3, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.subtract %11, %3 : !d
  %14 = stablehlo.shift_right_logical %7, %13 : !d
  %15 = stablehlo.subtract %3, %11 : !d
  %16 = stablehlo.shift_left %7, %15 : !d
  %17 = stablehlo.select %12, %14, %16 : !b, !d
  %18 = stablehlo.select %9, %10, %17 : !b, !d
  %19 = stablehlo.compare EQ, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.subtract %10, %18 : !d
  %21 = stablehlo.select %19, %18, %20 : !b, !d
  return %21 : !d
}

func.func private @soft_to_i32(%arg0: !d) -> !w {
  %0 = func.call @soft_to_i64(%arg0) : (!d) -> !d
  %1 = stablehlo.convert %0 : (!d) -> !w
  return %1 : !w
}

func.func private @asif_m64_fast_two_sum(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %1 = func.call @soft_sub(%0, %arg0) : (!d, !d) -> !d
  %2 = func.call @soft_sub(%arg1, %1) : (!d, !d) -> !d
  return %0, %2 : !d, !d
}

func.func private @asif_m64_two_prod(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_mul(%arg0, %arg1) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%arg0, %arg1, %2) : (!d, !d, !d) -> !d
  return %0, %3 : !d, !d
}

func.func private @asif_m64_exp_core(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !d) {
  %0 = stablehlo.constant dense<[0x3ff0000000000000, 0x3ff0163da9fb3335, 0x3ff02c9a3e778061, 0x3ff04315e86e7f85, 0x3ff059b0d3158574, 0x3ff0706b29ddf6de, 0x3ff0874518759bc8, 0x3ff09e3ecac6f383, 0x3ff0b5586cf9890f, 0x3ff0cc922b7247f7, 0x3ff0e3ec32d3d1a2, 0x3ff0fb66affed31b, 0x3ff11301d0125b51, 0x3ff12abdc06c31cc, 0x3ff1429aaea92de0, 0x3ff15a98c8a58e51, 0x3ff172b83c7d517b, 0x3ff18af9388c8dea, 0x3ff1a35beb6fcb75, 0x3ff1bbe084045cd4, 0x3ff1d4873168b9aa, 0x3ff1ed5022fcd91d, 0x3ff2063b88628cd6, 0x3ff21f49917ddc96, 0x3ff2387a6e756238, 0x3ff251ce4fb2a63f, 0x3ff26b4565e27cdd, 0x3ff284dfe1f56381, 0x3ff29e9df51fdee1, 0x3ff2b87fd0dad990, 0x3ff2d285a6e4030b, 0x3ff2ecafa93e2f56, 0x3ff306fe0a31b715, 0x3ff32170fc4cd831, 0x3ff33c08b26416ff, 0x3ff356c55f929ff1, 0x3ff371a7373aa9cb, 0x3ff38cae6d05d866, 0x3ff3a7db34e59ff7, 0x3ff3c32dc313a8e5, 0x3ff3dea64c123422, 0x3ff3fa4504ac801c, 0x3ff4160a21f72e2a, 0x3ff431f5d950a897, 0x3ff44e086061892d, 0x3ff46a41ed1d0057, 0x3ff486a2b5c13cd0, 0x3ff4a32af0d7d3de, 0x3ff4bfdad5362a27, 0x3ff4dcb299fddd0d, 0x3ff4f9b2769d2ca7, 0x3ff516daa2cf6642, 0x3ff5342b569d4f82, 0x3ff551a4ca5d920f, 0x3ff56f4736b527da, 0x3ff58d12d497c7fd, 0x3ff5ab07dd485429, 0x3ff5c9268a5946b7, 0x3ff5e76f15ad2148, 0x3ff605e1b976dc09, 0x3ff6247eb03a5585, 0x3ff6434634ccc320, 0x3ff6623882552225, 0x3ff68155d44ca973, 0x3ff6a09e667f3bcd, 0x3ff6c012750bdabf, 0x3ff6dfb23c651a2f, 0x3ff6ff7df9519484, 0x3ff71f75e8ec5f74, 0x3ff73f9a48a58174, 0x3ff75feb564267c9, 0x3ff780694fde5d3f, 0x3ff7a11473eb0187, 0x3ff7c1ed0130c132, 0x3ff7e2f336cf4e62, 0x3ff80427543e1a12, 0x3ff82589994cce13, 0x3ff8471a4623c7ad, 0x3ff868d99b4492ed, 0x3ff88ac7d98a6699, 0x3ff8ace5422aa0db, 0x3ff8cf3216b5448c, 0x3ff8f1ae99157736, 0x3ff9145b0b91ffc6, 0x3ff93737b0cdc5e5, 0x3ff95a44cbc8520f, 0x3ff97d829fde4e50, 0x3ff9a0f170ca07ba, 0x3ff9c49182a3f090, 0x3ff9e86319e32323, 0x3ffa0c667b5de565, 0x3ffa309bec4a2d33, 0x3ffa5503b23e255d, 0x3ffa799e1330b358, 0x3ffa9e6b5579fdbf, 0x3ffac36bbfd3f37a, 0x3ffae89f995ad3ad, 0x3ffb0e07298db666, 0x3ffb33a2b84f15fb, 0x3ffb59728de5593a, 0x3ffb7f76f2fb5e47, 0x3ffba5b030a1064a, 0x3ffbcc1e904bc1d2, 0x3ffbf2c25bd71e09, 0x3ffc199bdd85529c, 0x3ffc40ab5fffd07a, 0x3ffc67f12e57d14b, 0x3ffc8f6d9406e7b5, 0x3ffcb720dcef9069, 0x3ffcdf0b555dc3fa, 0x3ffd072d4a07897c, 0x3ffd2f87080d89f2, 0x3ffd5818dcfba487, 0x3ffd80e316c98398, 0x3ffda9e603db3285, 0x3ffdd321f301b460, 0x3ffdfc97337b9b5f, 0x3ffe264614f5a129, 0x3ffe502ee78b3ff6, 0x3ffe7a51fbc74c83, 0x3ffea4afa2a490da, 0x3ffecf482d8e67f1, 0x3ffefa1bee615a27, 0x3fff252b376bba97, 0x3fff50765b6e4540, 0x3fff7bfdad9cbe14, 0x3fffa7c1819e90d8, 0x3fffd3c22b8f71f1]> : tensor<128xui64>
  %1 = stablehlo.reshape %arg2 : (!w) -> !w1
  %2 = "stablehlo.gather"(%0, %1) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<128xui64>, !w1) -> !d
  %3 = stablehlo.constant dense<128> : !w
  %4 = stablehlo.compare LT, %arg2, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0> : !d
  %6 = stablehlo.select %4, %2, %5 : !b, !d
  %7 = stablehlo.constant dense<[0, 0x3c9b61299ab8cdb7, 0xbc719083535b085d, 0xbc90a31c1977c96e, 0x3c8d73e2a475b465, 0xbc8c91dfe2b13c27, 0x3c6186be4bb284ff, 0x3c91487818316136, 0x3c98a62e4adc610b, 0x3c901edc16e24f71, 0x3c403a1727c57b53, 0xbc6b9bedc44ebd7b, 0xbc96c51039449b3a, 0xbc51b514b36ca5c7, 0xbc932fbf9af1369e, 0x3c82406ab9eeab0a, 0xbc819041b9d78a76, 0xbc911023d1970f6c, 0x3c8e5b4c7b4968e4, 0xbc995386352ef607, 0x3c9e016e00a2643c, 0xbc91df98027bb78c, 0x3c8dc775814a8495, 0x3c82a97e9494a5ee, 0x3c99b07eb6c70573, 0x3c8ac155bef4f4a4, 0x3c82bd339940e9d9, 0xbc9a4c3a8c3f0d7e, 0x3c8612e8afad1255, 0xbc410adcd6381aa4, 0x3c90024754db41d5, 0x3c71ca0f45d52383, 0x3c86f46ad23182e4, 0x3c8a9ce78e18047c, 0x3c932721843659a6, 0xbc8b5cee5c4e4628, 0xbc963aeabf42eae2, 0xbc9e958d3c9904bd, 0xbc75e436d661f5e3, 0xbc9efff8375d29c3, 0x3c8ada0911f09ebc, 0xbc97d023f956f9f3, 0xbc5ef3691c309278, 0xbc81c7dde35f7999, 0x3c489b7a04ef80d0, 0x3c9c944bd1648a76, 0x3c73c1a3b69062f0, 0x3c99cb62f3d1be56, 0x3c7d4397afec42e2, 0x3c98ecdbbc6a7833, 0xbc94b309d25957e3, 0xbc8f768569bd93ef, 0xbc807abe1db13cad, 0xbc8d689cefede59b, 0x3c99bb2c011d93ad, 0x3c8295e15b9a1de8, 0x3c96324c054647ad, 0x3c3c4b1b816986a2, 0x3c9ba6f93080e65e, 0xbc93e2429b56de47, 0xbc9383c17e40b497, 0xbc8c483c759d8933, 0xbc9bb60987591c34, 0x3c6038ae44f73e65, 0xbc9bdd3413b26456, 0xbc72895667ff0b0d, 0xbc6bbe3a683c88ab, 0xbc883c0f25860ef6, 0xbc816e4786887a99, 0xbc90a8d96c65d53c, 0xbc90245957316dd3, 0x3c9866b80a02162d, 0xbc841577ee04992f, 0x3c9f124cd1164dd6, 0x3c705d02ba15797e, 0xbc927c86626d972b, 0xbc9d4c1dd41532d8, 0xbc88d684a341cdfb, 0xbc9fc6f89bd4f6ba, 0x3c9994c2f37cb53a, 0x3c96e9f156864b27, 0xbc70d55e32e9e3aa, 0x3c85cc13a2e3976c, 0xbc9dd6792e582524, 0xbc675fc781b57ebc, 0xbc764b7c96a5f039, 0xbc9d185b7c1b85d1, 0xbc9173bd91cee632, 0x3c7c7c46b071f2be, 0x3c7824ca78e64c6e, 0xbc9359495d1cd533, 0x3c96305c7ddc36ab, 0xbc9d2f6edb8d41e1, 0x3c9bcb7ecac563c7, 0x3c90fac90ef7fd31, 0xbc8f9234cae76cd0, 0x3c97a1cd345dcc81, 0xbc9bdef54c80e425, 0xbc62805e3084d708, 0xbc9c71dfbbba6de3, 0xbc75584f7e54ac3b, 0xbc9efcd30e54292e, 0x3c823dd07a2d9e84, 0xbc9efdca3f6b9c73, 0x3c811065895048dd, 0x3c9b4537e083c60a, 0x3c92884dff483cad, 0x3c71acbc48805c44, 0x3c7503cbd1e949db, 0xbc8dd83b53829d72, 0xbc9cbc3743797a9c, 0xbc9d487b719d8578, 0x3c82ed02d75b3707, 0xbc911ec18beddfe8, 0x3c9c2300696db532, 0x3c92da5778f018c3, 0xbc91a5cd4f184b5c, 0xbc97b627817a1496, 0x3c839e8980a9cc8f, 0x3c92d522ca0c8de2, 0xbc9e9c23179c2893, 0xbc9c93f3b411ad8c, 0x3c9dc7f486a4b6b0, 0x3c93a1a5bf0d8e43, 0x3c99d3e12dd8a18b, 0xbc9dbb12d006350a, 0x3c874853f3a5931e, 0x3c62eb74966579e7]> : tensor<128xui64>
  %8 = stablehlo.reshape %arg2 : (!w) -> !w1
  %9 = "stablehlo.gather"(%7, %8) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<128xui64>, !w1) -> !d
  %10 = stablehlo.compare LT, %arg2, %3, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.select %10, %9, %5 : !b, !d
  %12 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %14 = func.call @soft_mul(%arg0, %13) : (!d, !d) -> !d
  %15 = stablehlo.constant dense<0x3fa5555555555555> : !d
  %16 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %17 = func.call @soft_fma(%arg0, %15, %16) : (!d, !d, !d) -> !d
  %18 = stablehlo.constant dense<0x3f56c16c16c16c17> : !d
  %19 = stablehlo.constant dense<0x3f81111111111111> : !d
  %20 = func.call @soft_fma(%arg0, %18, %19) : (!d, !d, !d) -> !d
  %21 = func.call @soft_mul(%arg0, %12) : (!d, !d) -> !d
  %22 = func.call @soft_fma(%12, %20, %17) : (!d, !d, !d) -> !d
  %23 = func.call @soft_fma(%arg1, %arg0, %arg1) : (!d, !d, !d) -> !d
  %24 = func.call @soft_fma(%21, %22, %23) : (!d, !d, !d) -> !d
  %25 = func.call @soft_fma(%14, %arg0, %24) : (!d, !d, !d) -> !d
  %26:2 = func.call @asif_m64_two_prod(%6, %arg0) : (!d, !d) -> (!d, !d)
  %27:2 = func.call @asif_m64_fast_two_sum(%6, %26#0) : (!d, !d) -> (!d, !d)
  %28 = func.call @soft_fma(%14, %arg0, %arg0) : (!d, !d, !d) -> !d
  %29 = func.call @soft_fma(%11, %28, %11) : (!d, !d, !d) -> !d
  %30 = func.call @soft_add(%29, %26#1) : (!d, !d) -> !d
  %31 = func.call @soft_add(%30, %27#1) : (!d, !d) -> !d
  %32 = func.call @soft_fma(%6, %25, %31) : (!d, !d, !d) -> !d
  return %27#0, %32 : !d, !d
}

func.func private @soft_eq(%arg0: !d, %arg1: !d) -> !b {
  %0 = func.call @soft_ordered(%arg0, %arg1) : (!d, !d) -> !b
  %1 = func.call @soft_key(%arg0) : (!d) -> !d
  %2 = func.call @soft_key(%arg1) : (!d) -> !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.and %0, %3 : !b
  return %4 : !b
}

func.func private @asif_m64_to_fix(%arg0: !d, %arg1: !d) -> (!d, !d, !w) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.constant dense<0xfffffffffffff> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x10000000000000> : !d
  %5 = stablehlo.or %3, %4 : !d
  %6 = stablehlo.constant dense<2159> : !d
  %7 = stablehlo.subtract %6, %1 : !d
  %8 = stablehlo.shift_left %7, %0 : !d
  %9 = func.call @soft_mul(%arg1, %8) : (!d, !d) -> !d
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9, %10 : !d
  %12 = stablehlo.constant dense<0x43e0000000000000> : !d
  %13 = func.call @soft_lt(%11, %12) : (!d, !d) -> !b
  %14 = func.call @soft_to_i64(%9) : (!d) -> !d
  %15 = stablehlo.constant dense<0> : !d
  %16 = stablehlo.select %13, %14, %15 : !b, !d
  %17 = stablehlo.constant dense<61> : !d
  %18 = stablehlo.shift_left %15, %17 : !d
  %19 = stablehlo.constant dense<3> : !d
  %20 = stablehlo.shift_right_logical %5, %19 : !d
  %21 = stablehlo.or %18, %20 : !d
  %22 = stablehlo.shift_left %5, %17 : !d
  %23 = stablehlo.bitcast_convert %16 : (!d) -> !l
  %24 = stablehlo.constant dense<63> : !l
  %25 = stablehlo.shift_right_arithmetic %23, %24 : !l
  %26 = stablehlo.bitcast_convert %25 : (!l) -> !d
  %27:2 = func.call @u128_add(%21, %22, %26, %16) : (!d, !d, !d, !d) -> (!d, !d)
  %28 = stablehlo.convert %1 : (!d) -> !w
  %29 = stablehlo.constant dense<1136> : !w
  %30 = stablehlo.subtract %28, %29 : !w
  return %27#0, %27#1, %30 : !d, !d, !w
}

func.func private @asif_m64_halves(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<128> : !w
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.constant dense<1> : !d
  %3 = stablehlo.or %arg0, %2 : !d
  %4 = stablehlo.count_leading_zeros %3 : !d
  %5 = stablehlo.convert %4 : (!d) -> !w
  %6 = stablehlo.subtract %0, %5 : !w
  %7 = stablehlo.add %arg2, %6 : !w
  %8 = stablehlo.constant dense<1021> : !w
  %9 = stablehlo.add %7, %8 : !w
  %10 = stablehlo.constant dense<54> : !w
  %11 = stablehlo.subtract %6, %10 : !w
  %12 = stablehlo.constant dense<0> : !w
  %13 = stablehlo.bitcast_convert %9 : (!w) -> !s
  %14 = stablehlo.bitcast_convert %12 : (!w) -> !s
  %15 = stablehlo.compare LT, %13, %14, SIGNED : (!s, !s) -> !b
  %16 = stablehlo.subtract %11, %9 : !w
  %17 = stablehlo.select %15, %16, %11 : !b, !w
  %18 = stablehlo.select %15, %12, %9 : !b, !w
  %19 = stablehlo.constant dense<127> : !w
  %20 = stablehlo.bitcast_convert %19 : (!w) -> !s
  %21 = stablehlo.bitcast_convert %17 : (!w) -> !s
  %22 = stablehlo.compare LT, %20, %21, SIGNED : (!s, !s) -> !b
  %23 = stablehlo.convert %17 : (!w) -> !d
  %24:2 = func.call @u128_shr(%arg0, %arg1, %23) : (!d, !d, !d) -> (!d, !d)
  %25 = stablehlo.select %22, %1, %24#1 : !b, !d
  %26 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %27 = stablehlo.convert %26 : (!s) -> !l
  %28 = stablehlo.bitcast_convert %27 : (!l) -> !d
  %29 = stablehlo.constant dense<53> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %30, %25 : !d
  return %31 : !d
}

func.func private @asif_m64_nearest(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = func.call @asif_m64_halves(%arg0, %arg1, %arg2) : (!d, !d, !w) -> !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.add %0, %1 : !d
  %3 = stablehlo.shift_right_logical %2, %1 : !d
  return %3 : !d
}

func.func private @asif_m64_mid(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.constant dense<0xfffffffffffff> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.constant dense<2> : !d
  %6 = stablehlo.constant dense<0> : !w
  %7 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<0x10000000000000> : !d
  %9 = stablehlo.or %4, %8 : !d
  %10 = stablehlo.select %7, %4, %9 : !b, !d
  %11 = stablehlo.multiply %5, %10 : !d
  %12 = stablehlo.constant dense<1> : !d
  %13 = stablehlo.add %11, %12 : !d
  %14 = stablehlo.or %13, %12 : !d
  %15 = stablehlo.count_leading_zeros %14 : !d
  %16 = stablehlo.convert %15 : (!d) -> !w
  %17 = stablehlo.convert %16 : (!w) -> !d
  %18 = stablehlo.shift_left %13, %17 : !d
  %19 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.constant dense<1> : !w
  %21 = stablehlo.select %19, %20, %2 : !b, !w
  %22 = stablehlo.constant dense<1076> : !w
  %23 = stablehlo.subtract %21, %22 : !w
  %24 = stablehlo.subtract %23, %16 : !w
  return %18, %24 : !d, !w
}

func.func private @asif_m64_power_hard_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x480000000000> : !d
  %4:2 = func.call @u128_sub(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.constant dense<true> : !b
  %12 = stablehlo.constant dense<false> : !b
  %13 = stablehlo.select %10, %11, %12 : !b, !b
  return %13, %6 : !b, !d
}

func.func private @asif_m64_power_round_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %1 = func.call @soft_add(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg1, %0) : (!d, !d) -> !d
  %4 = func.call @soft_add(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_eq(%2, %4) : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0xfffffc03> : !w
  %7 = stablehlo.bitcast_convert %6 : (!w) -> !s
  %8 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %9 = stablehlo.compare LE, %7, %8, SIGNED : (!s, !s) -> !b
  %10 = stablehlo.and %5, %9 : !b
  %11 = stablehlo.constant dense<1022> : !w
  %12 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %13 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %14 = stablehlo.compare LE, %12, %13, SIGNED : (!s, !s) -> !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %2, %20 : !d
  %22:2 = func.call @asif_m64_power_hard_0(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %23 = stablehlo.select %15, %21, %22#1 : !b, !d
  %24 = stablehlo.constant dense<true> : !b
  %25 = stablehlo.select %15, %24, %22#0 : !b, !b
  return %25, %23 : !b, !d
}

func.func private @as_if_exp_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4087500000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %5 = func.call @soft_le(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %23 = stablehlo.xor %22, %1 : !d
  %24 = func.call @soft_mul(%17, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%21, %24) : (!d, !d) -> (!d, !d)
  %26 = stablehlo.constant dense<127> : !w
  %27 = stablehlo.and %18, %26 : !w
  %28:2 = func.call @asif_m64_exp_core(%25#0, %25#1, %27) : (!d, !d, !w) -> (!d, !d)
  %29 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %30 = stablehlo.constant dense<7> : !s
  %31 = stablehlo.shift_right_arithmetic %29, %30 : !s
  %32 = stablehlo.bitcast_convert %31 : (!s) -> !w
  %33 = stablehlo.constant dense<0> : !w
  %34:2 = func.call @asif_m64_power_round_0(%28#0, %28#1, %32, %arg0, %8, %33) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %35 = stablehlo.select %7, %14, %34#1 : !b, !d
  %36 = stablehlo.constant dense<true> : !b
  %37 = stablehlo.select %7, %36, %34#0 : !b, !b
  return %37, %35 : !b, !d
}

func.func private @as_if_exp2_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4090cc0000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x4090000000000000> : !d
  %5 = func.call @soft_lt(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4060000000000000> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f80000000000000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3fe62e42fefa39ef> : !d
  %23 = func.call @soft_mul(%21, %22) : (!d, !d) -> !d
  %24 = stablehlo.xor %23, %1 : !d
  %25 = func.call @soft_fma(%21, %22, %24) : (!d, !d, !d) -> !d
  %26 = stablehlo.constant dense<0x3c7abc9e3b39803f> : !d
  %27 = func.call @soft_mul(%21, %26) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25, %27) : (!d, !d) -> !d
  %29 = stablehlo.constant dense<127> : !w
  %30 = stablehlo.and %18, %29 : !w
  %31:2 = func.call @asif_m64_exp_core(%23, %28, %30) : (!d, !d, !w) -> (!d, !d)
  %32 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %33 = stablehlo.constant dense<7> : !s
  %34 = stablehlo.shift_right_arithmetic %32, %33 : !s
  %35 = stablehlo.bitcast_convert %34 : (!s) -> !w
  %36 = stablehlo.constant dense<0x200000000000000> : !d
  %37 = stablehlo.constant dense<1> : !w
  %38:2 = func.call @asif_m64_power_round_0(%31#0, %31#1, %35, %arg0, %36, %37) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %39 = stablehlo.select %7, %14, %38#1 : !b, !d
  %40 = stablehlo.constant dense<true> : !b
  %41 = stablehlo.select %7, %40, %38#0 : !b, !b
  return %41, %39 : !b, !d
}

func.func private @as_if_exp10_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x40734413509f79fe> : !d
  %1 = func.call @soft_le(%arg0, %0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0x4074400000000000> : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %2, %3 : !d
  %5 = func.call @soft_lt(%4, %arg0) : (!d, !d) -> !b
  %6 = stablehlo.and %1, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4037000000000000> : !d
  %16 = func.call @soft_eq(%arg0, %15) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x44b52d02c7e14af6> : !d
  %18 = stablehlo.constant dense<0x407a934f0979a371> : !d
  %19 = func.call @soft_mul(%arg0, %18) : (!d, !d) -> !d
  %20 = func.call @soft_rint(%19) : (!d) -> !d
  %21 = func.call @soft_to_i32(%20) : (!d) -> !w
  %22 = stablehlo.constant dense<0x3f63441350a00000> : !d
  %23 = func.call @soft_mul(%20, %22) : (!d, !d) -> !d
  %24 = func.call @soft_sub(%arg0, %23) : (!d, !d) -> !d
  %25 = stablehlo.constant dense<0x40026bb1bbb55516> : !d
  %26:2 = func.call @asif_m64_two_prod(%24, %25) : (!d, !d) -> (!d, !d)
  %27 = stablehlo.constant dense<0x3d2348e4c44056f6> : !d
  %28 = stablehlo.constant dense<0x3caf48ad494ea3e9> : !d
  %29 = stablehlo.xor %28, %3 : !d
  %30 = func.call @soft_fma(%24, %29, %26#1) : (!d, !d, !d) -> !d
  %31 = func.call @soft_fma(%20, %27, %30) : (!d, !d, !d) -> !d
  %32:2 = func.call @asif_m64_fast_two_sum(%26#0, %31) : (!d, !d) -> (!d, !d)
  %33 = stablehlo.constant dense<127> : !w
  %34 = stablehlo.and %21, %33 : !w
  %35:2 = func.call @asif_m64_exp_core(%32#0, %32#1, %34) : (!d, !d, !w) -> (!d, !d)
  %36 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %37 = stablehlo.constant dense<7> : !s
  %38 = stablehlo.shift_right_arithmetic %36, %37 : !s
  %39 = stablehlo.bitcast_convert %38 : (!s) -> !w
  %40 = stablehlo.constant dense<0x280000000000000> : !d
  %41 = stablehlo.constant dense<3> : !w
  %42:2 = func.call @asif_m64_power_round_0(%35#0, %35#1, %39, %arg0, %40, %41) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %43 = stablehlo.select %16, %17, %42#1 : !b, !d
  %44 = stablehlo.constant dense<true> : !b
  %45 = stablehlo.select %16, %44, %42#0 : !b, !b
  %46 = stablehlo.select %7, %14, %43 : !b, !d
  %47 = stablehlo.select %7, %44, %45 : !b, !b
  return %47, %46 : !b, !d
}

func.func private @asif_m64_exp_parts(%arg0: !d) -> (!d, !d, !w) {
  %0 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = func.call @soft_to_i32(%2) : (!d) -> !w
  %4 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %5 = func.call @soft_mul(%2, %4) : (!d, !d) -> !d
  %6 = func.call @soft_sub(%arg0, %5) : (!d, !d) -> !d
  %7 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.xor %7, %8 : !d
  %10 = func.call @soft_mul(%2, %9) : (!d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%6, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<127> : !w
  %13 = stablehlo.and %3, %12 : !w
  %14:2 = func.call @asif_m64_exp_core(%11#0, %11#1, %13) : (!d, !d, !w) -> (!d, !d)
  %15 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %16 = stablehlo.constant dense<7> : !s
  %17 = stablehlo.shift_right_arithmetic %15, %16 : !s
  %18 = stablehlo.bitcast_convert %17 : (!s) -> !w
  return %14#0, %14#1, %18 : !d, !d, !w
}

func.func private @asif_m64_dd_code(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!d, !w) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.convert %arg3 : (!w) -> !d
  %3:2 = func.call @u128_shr(%1#0, %1#1, %2) : (!d, !d, !d) -> (!d, !d)
  %4:2 = func.call @u128_sub(%1#0, %1#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.constant dense<1> : !w
  %12 = stablehlo.constant dense<0> : !w
  %13 = stablehlo.select %10, %11, %12 : !b, !w
  return %6, %13 : !d, !w
}

func.func private @asif_m64_exp_far(%arg0: !d, %arg1: !w) -> (!d, !w) {
  %0:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %1 = stablehlo.subtract %0#2, %arg1 : !w
  %2 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %3 = func.call @soft_add(%0#1, %2) : (!d, !d) -> !d
  %4 = func.call @soft_add(%0#0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_sub(%0#1, %2) : (!d, !d) -> !d
  %6 = func.call @soft_add(%0#0, %5) : (!d, !d) -> !d
  %7 = func.call @soft_eq(%4, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1022> : !w
  %9 = stablehlo.bitcast_convert %1 : (!w) -> !s
  %10 = stablehlo.bitcast_convert %8 : (!w) -> !s
  %11 = stablehlo.compare LE, %9, %10, SIGNED : (!s, !s) -> !b
  %12 = stablehlo.and %7, %11 : !b
  %13 = stablehlo.bitcast_convert %1 : (!w) -> !s
  %14 = stablehlo.convert %13 : (!s) -> !l
  %15 = stablehlo.bitcast_convert %14 : (!l) -> !d
  %16 = stablehlo.constant dense<52> : !d
  %17 = stablehlo.shift_left %15, %16 : !d
  %18 = stablehlo.add %4, %17 : !d
  %19 = stablehlo.constant dense<1> : !w
  %20 = stablehlo.constant dense<69> : !w
  %21:2 = func.call @asif_m64_dd_code(%0#0, %0#1, %1, %20) : (!d, !d, !w, !w) -> (!d, !w)
  %22 = stablehlo.select %12, %18, %21#0 : !b, !d
  %23 = stablehlo.select %12, %19, %21#1 : !b, !w
  return %22, %23 : !d, !w
}

func.func private @asif_m64_expm1_ratio(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg0) : (!d, !d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3f81111111111111> : !d
  %2 = stablehlo.constant dense<0x3fa5555555555555> : !d
  %3 = func.call @soft_fma(%arg0, %1, %2) : (!d, !d, !d) -> !d
  %4 = stablehlo.constant dense<0x3f2a01a01a01a01a> : !d
  %5 = stablehlo.constant dense<0x3f56c16c16c16c17> : !d
  %6 = func.call @soft_fma(%arg0, %4, %5) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3ec71de3a556c734> : !d
  %8 = stablehlo.constant dense<0x3efa01a01a01a01a> : !d
  %9 = func.call @soft_fma(%arg0, %7, %8) : (!d, !d, !d) -> !d
  %10 = stablehlo.constant dense<0x3e5ae64567f544e4> : !d
  %11 = stablehlo.constant dense<0x3e927e4fb7789f5c> : !d
  %12 = func.call @soft_fma(%arg0, %10, %11) : (!d, !d, !d) -> !d
  %13 = func.call @soft_mul(%0#0, %0#0) : (!d, !d) -> !d
  %14 = func.call @soft_fma(%0#0, %12, %9) : (!d, !d, !d) -> !d
  %15 = func.call @soft_fma(%0#0, %6, %3) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%13, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %18:2 = func.call @asif_m64_two_prod(%0#0, %17) : (!d, !d) -> (!d, !d)
  %19 = stablehlo.constant dense<0x3c65555555555555> : !d
  %20 = func.call @soft_fma(%0#1, %17, %18#1) : (!d, !d, !d) -> !d
  %21 = func.call @soft_fma(%0#0, %19, %20) : (!d, !d, !d) -> !d
  %22 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %23 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %24 = func.call @soft_mul(%arg0, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%22, %24) : (!d, !d) -> (!d, !d)
  %26:2 = func.call @asif_m64_fast_two_sum(%25#0, %18#0) : (!d, !d) -> (!d, !d)
  %27 = func.call @soft_mul(%arg0, %0#0) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25#1, %21) : (!d, !d) -> !d
  %29 = func.call @soft_add(%26#1, %28) : (!d, !d) -> !d
  %30 = func.call @soft_fma(%27, %16, %29) : (!d, !d, !d) -> !d
  return %26#0, %30 : !d, !d
}

func.func private @asif_m64_dd_mul_d(%arg0: !d, %arg1: !d, %arg2: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_fma(%arg1, %arg2, %0#1) : (!d, !d, !d) -> !d
  return %0#0, %1 : !d, !d
}

func.func private @asif_m64_dd_norm(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  return %0#0, %0#1 : !d, !d
}

func.func private @asif_m64_expm1_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3fb0000000000000> : !d
  %3 = func.call @soft_lt(%1, %2) : (!d, !d) -> !b
  %4:2 = func.call @asif_m64_expm1_ratio(%arg0) : (!d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_mul_d(%4#0, %4#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_norm(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %8 = stablehlo.constant dense<1023> : !w
  %9 = stablehlo.add %7#2, %8 : !w
  %10 = stablehlo.bitcast_convert %9 : (!w) -> !s
  %11 = stablehlo.convert %10 : (!s) -> !l
  %12 = stablehlo.bitcast_convert %11 : (!l) -> !d
  %13 = stablehlo.constant dense<52> : !d
  %14 = stablehlo.shift_left %12, %13 : !d
  %15 = func.call @soft_mul(%7#0, %14) : (!d, !d) -> !d
  %16 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %17 = stablehlo.constant dense<0x8000000000000000> : !d
  %18 = stablehlo.xor %16, %17 : !d
  %19:2 = func.call @asif_m64_two_sum(%15, %18) : (!d, !d) -> (!d, !d)
  %20 = func.call @soft_fma(%7#1, %14, %19#1) : (!d, !d, !d) -> !d
  %21:2 = func.call @asif_m64_fast_two_sum(%19#0, %20) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.select %3, %6#0, %21#0 : !b, !d
  %23 = stablehlo.select %3, %6#1, %21#1 : !b, !d
  return %22, %23 : !d, !d
}

func.func private @asif_m64_dd_near(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !w) {
  %0 = stablehlo.constant dense<1023> : !w
  %1 = stablehlo.subtract %0, %arg2 : !w
  %2 = stablehlo.convert %1 : (!w) -> !d
  %3 = stablehlo.constant dense<52> : !d
  %4 = stablehlo.shift_left %2, %3 : !d
  %5 = func.call @soft_mul(%arg0, %4) : (!d, !d) -> !d
  %6 = func.call @soft_add(%arg1, %5) : (!d, !d) -> !d
  %7 = func.call @soft_add(%arg0, %6) : (!d, !d) -> !d
  %8 = func.call @soft_sub(%arg1, %5) : (!d, !d) -> !d
  %9 = func.call @soft_add(%arg0, %8) : (!d, !d) -> !d
  %10 = func.call @soft_eq(%7, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<1> : !w
  %12 = stablehlo.constant dense<0> : !w
  %13:2 = func.call @asif_m64_dd_code(%arg0, %arg1, %12, %arg2) : (!d, !d, !w, !w) -> (!d, !w)
  %14 = stablehlo.select %10, %7, %13#0 : !b, !d
  %15 = stablehlo.select %10, %11, %13#1 : !b, !w
  return %14, %15 : !d, !w
}

func.func private @asif_m64_expm1_guess(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4050000000000000> : !d
  %1 = func.call @soft_le(%0, %arg0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !w
  %3:2 = func.call @asif_m64_exp_far(%arg0, %2) : (!d, !w) -> (!d, !w)
  %4:2 = func.call @asif_m64_expm1_core(%arg0) : (!d) -> (!d, !d)
  %5 = stablehlo.constant dense<0> : !d
  %6 = func.call @soft_lt(%arg0, %5) : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x8000000000000000> : !d
  %8 = stablehlo.xor %4#0, %7 : !d
  %9 = stablehlo.select %6, %8, %4#0 : !b, !d
  %10 = func.call @soft_lt(%arg0, %5) : (!d, !d) -> !b
  %11 = stablehlo.xor %4#1, %7 : !d
  %12 = stablehlo.select %10, %11, %4#1 : !b, !d
  %13 = stablehlo.constant dense<65> : !w
  %14:2 = func.call @asif_m64_dd_near(%9, %12, %13) : (!d, !d, !w) -> (!d, !w)
  %15 = stablehlo.select %1, %3#0, %14#0 : !b, !d
  %16 = stablehlo.select %1, %3#1, %14#1 : !b, !w
  return %15, %16 : !d, !w
}

func.func private @as_if_expm1_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3c90000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x4043800000000000> : !d
  %7 = stablehlo.xor %6, %2 : !d
  %8 = func.call @soft_le(%7, %arg0) : (!d, !d) -> !b
  %9 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %10 = func.call @soft_le(%arg0, %9) : (!d, !d) -> !b
  %11 = stablehlo.and %8, %10 : !b
  %12 = stablehlo.not %11 : !b
  %13 = stablehlo.constant dense<0> : !d
  %14 = func.call @soft_lt(%13, %arg0) : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %16 = func.call @soft_lt(%arg0, %13) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %18 = stablehlo.xor %17, %2 : !d
  %19 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %20 = stablehlo.select %16, %18, %19 : !b, !d
  %21 = stablehlo.select %14, %15, %20 : !b, !d
  %22:2 = func.call @asif_m64_expm1_guess(%arg0) : (!d) -> (!d, !w)
  %23 = stablehlo.constant dense<0> : !w
  %24 = stablehlo.compare NE, %22#1, %23, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.or %3, %22#0 : !d
  %26 = stablehlo.constant dense<true> : !b
  %27 = stablehlo.constant dense<false> : !b
  %28 = stablehlo.select %24, %26, %27 : !b, !b
  %29 = stablehlo.select %12, %21, %25 : !b, !d
  %30 = stablehlo.select %12, %26, %28 : !b, !b
  %31 = stablehlo.select %5, %arg0, %29 : !b, !d
  %32 = stablehlo.select %5, %26, %30 : !b, !b
  return %32, %31 : !b, !d
}

func.func private @asif_m64_log_special(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<1> : !d
  %1 = stablehlo.shift_left %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0xfff0000000000000> : !d
  %5 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %8 = stablehlo.select %6, %arg0, %7 : !b, !d
  %9 = stablehlo.select %3, %4, %8 : !b, !d
  return %9 : !d
}

func.func private @soft_of_i64(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.subtract %2, %arg0 : !d
  %5 = stablehlo.select %3, %arg0, %4 : !b, !d
  %6 = func.call @soft_integer(%5, %1) : (!d, !d) -> !d
  return %6 : !d
}

func.func private @asif_m64_ln_reduce(%arg0: !d, %arg1: !d) -> (!d, !d, !d) {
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

func.func private @asif_m64_ln_tail(%arg0: !d, %arg1: !d) -> !d {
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

func.func private @asif_m64_ln(%arg0: !d, %arg1: !d) -> (!d, !d) {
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

func.func private @asif_m64_log_exact_0(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.xor %arg0, %1 : !d
  %3 = stablehlo.xor %arg1, %1 : !d
  %4:3 = func.call @asif_m64_to_fix(%2, %3) : (!d, !d) -> (!d, !d, !w)
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u128_sub(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_nearest(%6#0, %6#1, %4#2) : (!d, !d, !w) -> !d
  %8:2 = func.call @u128_add(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %9 = func.call @asif_m64_nearest(%8#0, %8#1, %4#2) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %7, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.add %1, %7 : !d
  %12 = stablehlo.constant dense<true> : !b
  %13 = stablehlo.constant dense<false> : !b
  %14 = stablehlo.select %10, %12, %13 : !b, !b
  return %14, %11 : !b, !d
}

func.func private @as_if_log_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9#0, %10 : !d
  %12 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %13 = func.call @soft_mul(%11, %12) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3b80000000000000> : !d
  %15 = func.call @soft_lt(%14, %13) : (!d, !d) -> !b
  %16 = stablehlo.select %15, %14, %13 : !b, !d
  %17 = func.call @soft_sub(%9#1, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%9#0, %17) : (!d, !d) -> !d
  %19 = func.call @soft_add(%9#1, %16) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#0, %19) : (!d, !d) -> !d
  %21 = func.call @soft_eq(%18, %20) : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0> : !w
  %23:2 = func.call @asif_m64_log_exact_0(%9#0, %9#1, %8#0, %8#1, %7, %22) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %24 = stablehlo.select %21, %18, %23#1 : !b, !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.select %21, %25, %23#0 : !b, !b
  %27 = stablehlo.select %6, %7, %24 : !b, !d
  %28 = stablehlo.select %6, %25, %26 : !b, !b
  %29 = stablehlo.select %3, %4, %27 : !b, !d
  %30 = stablehlo.select %3, %25, %28 : !b, !b
  return %30, %29 : !b, !d
}

func.func private @as_if_log2_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.compare EQ, %5#0, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1074> : !d
  %9 = stablehlo.subtract %5#1, %8 : !d
  %10 = func.call @soft_of_i64(%9) : (!d) -> !d
  %11:2 = func.call @asif_m64_ln(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3ff71547652b82fe> : !d
  %13:2 = func.call @asif_m64_two_prod(%11#0, %12) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<0x3c7777d0ffda0d24> : !d
  %15 = func.call @soft_fma(%11#1, %12, %13#1) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11#0, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %18 = stablehlo.and %13#0, %17 : !d
  %19 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %20 = func.call @soft_mul(%18, %19) : (!d, !d) -> !d
  %21 = stablehlo.constant dense<0x3b90000000000000> : !d
  %22 = func.call @soft_lt(%21, %20) : (!d, !d) -> !b
  %23 = stablehlo.select %22, %21, %20 : !b, !d
  %24 = func.call @soft_sub(%16, %23) : (!d, !d) -> !d
  %25 = func.call @soft_add(%13#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%16, %23) : (!d, !d) -> !d
  %27 = func.call @soft_add(%13#0, %26) : (!d, !d) -> !d
  %28 = func.call @soft_eq(%25, %27) : (!d, !d) -> !b
  %29 = stablehlo.constant dense<0x200000000000000> : !d
  %30 = stablehlo.constant dense<1> : !w
  %31:2 = func.call @asif_m64_log_exact_0(%13#0, %16, %5#0, %5#1, %29, %30) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %32 = stablehlo.select %28, %25, %31#1 : !b, !d
  %33 = stablehlo.constant dense<true> : !b
  %34 = stablehlo.select %28, %33, %31#0 : !b, !b
  %35 = stablehlo.select %7, %10, %32 : !b, !d
  %36 = stablehlo.select %7, %33, %34 : !b, !b
  %37 = stablehlo.select %3, %4, %35 : !b, !d
  %38 = stablehlo.select %3, %33, %36 : !b, !b
  return %38, %37 : !b, !d
}

func.func private @as_if_log10_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x3fdbcb7b1526e50e> : !d
  %11:2 = func.call @asif_m64_two_prod(%9#0, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3c695355baaafad3> : !d
  %13 = func.call @soft_fma(%9#1, %10, %11#1) : (!d, !d, !d) -> !d
  %14 = func.call @soft_fma(%9#0, %12, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %16 = stablehlo.and %11#0, %15 : !d
  %17 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %18 = func.call @soft_mul(%16, %17) : (!d, !d) -> !d
  %19 = stablehlo.constant dense<0x3b80000000000000> : !d
  %20 = func.call @soft_lt(%19, %18) : (!d, !d) -> !b
  %21 = stablehlo.select %20, %19, %18 : !b, !d
  %22 = func.call @soft_sub(%14, %21) : (!d, !d) -> !d
  %23 = func.call @soft_add(%11#0, %22) : (!d, !d) -> !d
  %24 = func.call @soft_add(%14, %21) : (!d, !d) -> !d
  %25 = func.call @soft_add(%11#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_eq(%23, %25) : (!d, !d) -> !b
  %27 = stablehlo.constant dense<0x280000000000000> : !d
  %28 = stablehlo.constant dense<3> : !w
  %29:2 = func.call @asif_m64_log_exact_0(%11#0, %14, %8#0, %8#1, %27, %28) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %30 = stablehlo.select %26, %23, %29#1 : !b, !d
  %31 = stablehlo.constant dense<true> : !b
  %32 = stablehlo.select %26, %31, %29#0 : !b, !b
  %33 = stablehlo.select %6, %7, %30 : !b, !d
  %34 = stablehlo.select %6, %31, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %31, %34 : !b, !b
  return %36, %35 : !b, !d
}

func.func private @asif_m64_log1p_ratio(%arg0: !d) -> (!d, !d) {
  %0 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %3 = func.call @soft_mul(%arg0, %2) : (!d, !d) -> !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6:2 = func.call @asif_m64_fast_two_sum(%1, %5) : (!d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_ln_tail(%arg0, %0) : (!d, !d) -> !d
  %8 = func.call @soft_fma(%0, %7, %6#1) : (!d, !d, !d) -> !d
  return %6#0, %8 : !d, !d
}

func.func private @asif_m64_log_dd(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0xfffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x10000000000000> : !d
  %3 = stablehlo.add %1, %2 : !d
  %4 = stablehlo.constant dense<52> : !d
  %5 = stablehlo.shift_right_logical %arg0, %4 : !d
  %6 = stablehlo.constant dense<51> : !d
  %7 = stablehlo.add %5, %6 : !d
  %8:2 = func.call @asif_m64_ln(%3, %7) : (!d, !d) -> (!d, !d)
  %9 = func.call @soft_div(%arg1, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_add(%8#1, %9) : (!d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%8#0, %10) : (!d, !d) -> (!d, !d)
  return %11#0, %11#1 : !d, !d
}

func.func private @asif_m64_log1p_dd(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3f80000000000000> : !d
  %3 = func.call @soft_lt(%1, %2) : (!d, !d) -> !b
  %4:2 = func.call @asif_m64_log1p_ratio(%arg0) : (!d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_mul_d(%4#0, %4#1, %arg0) : (!d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_norm(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<0x71f0000000000000> : !d
  %8 = func.call @soft_le(%7, %arg0) : (!d, !d) -> !b
  %9:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %10:2 = func.call @asif_m64_ln(%9#0, %9#1) : (!d, !d) -> (!d, !d)
  %11 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %12:2 = func.call @asif_m64_two_sum(%11, %arg0) : (!d, !d) -> (!d, !d)
  %13:2 = func.call @asif_m64_log_dd(%12#0, %12#1) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.select %8, %10#0, %13#0 : !b, !d
  %15 = stablehlo.select %8, %10#1, %13#1 : !b, !d
  %16 = stablehlo.select %3, %6#0, %14 : !b, !d
  %17 = stablehlo.select %3, %6#1, %15 : !b, !d
  return %16, %17 : !d, !d
}

func.func private @asif_m64_log1p_guess(%arg0: !d) -> (!d, !w) {
  %0:2 = func.call @asif_m64_log1p_dd(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0> : !d
  %2 = func.call @soft_lt(%arg0, %1) : (!d, !d) -> !b
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %0#0, %3 : !d
  %5 = stablehlo.select %2, %4, %0#0 : !b, !d
  %6 = func.call @soft_lt(%arg0, %1) : (!d, !d) -> !b
  %7 = stablehlo.xor %0#1, %3 : !d
  %8 = stablehlo.select %6, %7, %0#1 : !b, !d
  %9 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %10 = func.call @soft_lt(%5, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<64> : !w
  %12 = stablehlo.constant dense<69> : !w
  %13 = stablehlo.select %10, %11, %12 : !b, !w
  %14:2 = func.call @asif_m64_dd_near(%5, %8, %13) : (!d, !d, !w) -> (!d, !w)
  return %14#0, %14#1 : !d, !w
}

func.func private @as_if_log1p_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3c90000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LE, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0xbff0000000000000> : !d
  %9 = stablehlo.compare LE, %8, %arg0, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.or %7, %9 : !b
  %11 = stablehlo.compare EQ, %arg0, %6, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.compare EQ, %arg0, %8, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<0xfff0000000000000> : !d
  %14 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %15 = stablehlo.select %12, %13, %14 : !b, !d
  %16 = stablehlo.select %11, %arg0, %15 : !b, !d
  %17:2 = func.call @asif_m64_log1p_guess(%arg0) : (!d) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %3, %17#0 : !d
  %21 = stablehlo.constant dense<true> : !b
  %22 = stablehlo.constant dense<false> : !b
  %23 = stablehlo.select %19, %21, %22 : !b, !b
  %24 = stablehlo.select %10, %16, %20 : !b, !d
  %25 = stablehlo.select %10, %21, %23 : !b, !b
  %26 = stablehlo.select %5, %arg0, %24 : !b, !d
  %27 = stablehlo.select %5, %21, %25 : !b, !b
  return %27, %26 : !b, !d
}

func.func private @asif_m64_turn_bits(%arg0: !w, %arg1: !w) -> !d {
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

func.func private @asif_m64_quarter_turns(%arg0: !w, %arg1: !d) -> (!d, !d, !w, !w) {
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

func.func private @asif_m64_sine_core(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !d) {
  %0 = stablehlo.constant dense<256> : !w
  %1 = stablehlo.compare LT, %0, %arg2, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.select %1, %0, %arg2 : !b, !w
  %3 = stablehlo.constant dense<[0, 0x3f7921f0fe670071, 0x3f8921d1fcdec784, 0x3f92d936bbe30efd, 0x3f992155f7a3667e, 0x3f9f693731d1cf01, 0x3fa2d865759455cd, 0x3fa5fc00d290cd43, 0x3fa91f65f10dd814, 0x3fac428d12c0d7e3, 0x3faf656e79f820e0, 0x3fb1440134d709b3, 0x3fb2d52092ce19f6, 0x3fb4661179272096, 0x3fb5f6d00a9aa419, 0x3fb787586a5d5b21, 0x3fb917a6bc29b42c, 0x3fbaa7b724495c03, 0x3fbc3785c79ec2d5, 0x3fbdc70ecbae9fc9, 0x3fbf564e56a9730e, 0x3fc072a047ba831d, 0x3fc139f0cedaf577, 0x3fc20116d4ec7bcf, 0x3fc2c8106e8e613a, 0x3fc38edbb0cd8d14, 0x3fc45576b1293e5a, 0x3fc51bdf8597c5f2, 0x3fc5e214448b3fc6, 0x3fc6a81304f64ab2, 0x3fc76dd9de50bf31, 0x3fc83366e89c64c6, 0x3fc8f8b83c69a60b, 0x3fc9bdcbf2dc4366, 0x3fca82a025b00451, 0x3fcb4732ef3d6722, 0x3fcc0b826a7e4f63, 0x3fcccf8cb312b286, 0x3fcd934fe5454311, 0x3fce56ca1e101a1b, 0x3fcf19f97b215f1b, 0x3fcfdcdc1adfedf9, 0x3fd04fb80e37fdae, 0x3fd0b0d9cfdbdb90, 0x3fd111d262b1f677, 0x3fd172a0d7765177, 0x3fd1d3443f4cdb3e, 0x3fd233bbabc3bb71, 0x3fd294062ed59f06, 0x3fd2f422daec0387, 0x3fd35410c2e18152, 0x3fd3b3cefa0414b7, 0x3fd4135c94176601, 0x3fd472b8a5571054, 0x3fd4d1e24278e76a, 0x3fd530d880af3c24, 0x3fd58f9a75ab1fdd, 0x3fd5ee27379ea693, 0x3fd64c7ddd3f27c6, 0x3fd6aa9d7dc77e17, 0x3fd7088530fa459f, 0x3fd766340f2418f6, 0x3fd7c3a9311dcce7, 0x3fd820e3b04eaac4, 0x3fd87de2a6aea963, 0x3fd8daa52ec8a4b0, 0x3fd9372a63bc93d7, 0x3fd993716141bdff, 0x3fd9ef7943a8ed8a, 0x3fda4b4127dea1e5, 0x3fdaa6c82b6d3fca, 0x3fdb020d6c7f4009, 0x3fdb5d1009e15cc0, 0x3fdbb7cf2304bd01, 0x3fdc1249d8011ee7, 0x3fdc6c7f4997000b, 0x3fdcc66e9931c45e, 0x3fdd2016e8e9db5b, 0x3fdd79775b86e389, 0x3fddd28f1481cc58, 0x3fde2b5d3806f63b, 0x3fde83e0eaf85114, 0x3fdedc1952ef78d6, 0x3fdf3405963fd067, 0x3fdf8ba4dbf89aba, 0x3fdfe2f64be71210, 0x3fe01cfc874c3eb7, 0x3fe0485626ae221a, 0x3fe073879922ffee, 0x3fe09e907417c5e1, 0x3fe0c9704d5d898f, 0x3fe0f426bb2a8e7e, 0x3fe11eb3541b4b23, 0x3fe14915af336ceb, 0x3fe1734d63dedb49, 0x3fe19d5a09f2b9b8, 0x3fe1c73b39ae68c8, 0x3fe1f0f08bbc861b, 0x3fe21a799933eb59, 0x3fe243d5fb98ac1f, 0x3fe26d054cdd12df, 0x3fe2960727629ca8, 0x3fe2bedb25faf3ea, 0x3fe2e780e3e8ea17, 0x3fe30ff7fce17035, 0x3fe338400d0c8e57, 0x3fe36058b10659f3, 0x3fe3884185dfeb22, 0x3fe3affa292050b9, 0x3fe3d78238c58344, 0x3fe3fed9534556d4, 0x3fe425ff178e6bb1, 0x3fe44cf325091dd6, 0x3fe473b51b987347, 0x3fe49a449b9b0939, 0x3fe4c0a145ec0004, 0x3fe4e6cabbe3e5e9, 0x3fe50cc09f59a09b, 0x3fe5328292a35596, 0x3fe5581038975137, 0x3fe57d69348ceca0, 0x3fe5a28d2a5d7250, 0x3fe5c77bbe65018c, 0x3fe5ec3495837074, 0x3fe610b7551d2cdf, 0x3fe63503a31c1be9, 0x3fe6591925f0783d, 0x3fe67cf78491af10, 0x3fe6a09e667f3bcd, 0x3fe6c40d73c18275, 0x3fe6e74454eaa8af, 0x3fe70a42b3176d7a, 0x3fe72d0837efff96, 0x3fe74f948da8d28d, 0x3fe771e75f037261, 0x3fe79400574f55e5, 0x3fe7b5df226aafaf, 0x3fe7d7836cc33db2, 0x3fe7f8ece3571771, 0x3fe81a1b33b57acc, 0x3fe83b0e0bff976e, 0x3fe85bc51ae958cc, 0x3fe87c400fba2ebf, 0x3fe89c7e9a4dd4aa, 0x3fe8bc806b151741, 0x3fe8dc45331698cc, 0x3fe8fbcca3ef940d, 0x3fe91b166fd49da2, 0x3fe93a22499263fb, 0x3fe958efe48e6dd7, 0x3fe9777ef4c7d742, 0x3fe995cf2ed80d22, 0x3fe9b3e047f38741, 0x3fe9d1b1f5ea80d5, 0x3fe9ef43ef29af94, 0x3fea0c95eabaf937, 0x3fea29a7a0462782, 0x3fea4678c8119ac8, 0x3fea63091b02fae2, 0x3fea7f58529fe69d, 0x3fea9b66290ea1a3, 0x3feab7325916c0d4, 0x3fead2bc9e21d511, 0x3feaee04b43c1474, 0x3feb090a58150200, 0x3feb23cd470013b4, 0x3feb3e4d3ef55712, 0x3feb5889fe921405, 0x3feb728345196e3e, 0x3feb8c38d27504e9, 0x3feba5aa673590d2, 0x3febbed7c49380ea, 0x3febd7c0ac6f952a, 0x3febf064e15377dd, 0x3fec08c426725549, 0x3fec20de3fa971b0, 0x3fec38b2f180bdb1, 0x3fec5042012b6907, 0x3fec678b3488739b, 0x3fec7e8e52233cf3, 0x3fec954b213411f5, 0x3fecabc169a0b900, 0x3fecc1f0f3fcfc5c, 0x3fecd7d9898b32f6, 0x3feced7af43cc773, 0x3fed02d4feb2bd92, 0x3fed17e7743e35dc, 0x3fed2cb220e0ef9f, 0x3fed4134d14dc93a, 0x3fed556f52e93eb1, 0x3fed696173c9e68b, 0x3fed7d0b02b8ecf9, 0x3fed906bcf328d46, 0x3feda383a9668988, 0x3fedb6526238a09b, 0x3fedc8d7cb410260, 0x3feddb13b6ccc23c, 0x3feded05f7de47da, 0x3fedfeae622dbe2b, 0x3fee100cca2980ac, 0x3fee212104f686e5, 0x3fee31eae870ce25, 0x3fee426a4b2bc17e, 0x3fee529f04729ffc, 0x3fee6288ec48e112, 0x3fee7227db6a9744, 0x3fee817bab4cd10d, 0x3fee9084361df7f2, 0x3fee9f4156c62dda, 0x3feeadb2e8e7a88e, 0x3feebbd8c8df0b74, 0x3feec9b2d3c3bf84, 0x3feed740e7684963, 0x3feee482e25a9dbc, 0x3feef178a3e473c2, 0x3feefe220c0b95ec, 0x3fef0a7efb9230d7, 0x3fef168f53f7205d, 0x3fef2252f7763ada, 0x3fef2dc9c9089a9d, 0x3fef38f3ac64e589, 0x3fef43d085ff92dd, 0x3fef4e603b0b2f2d, 0x3fef58a2b1789e84, 0x3fef6297cff75cb0, 0x3fef6c3f7df5bbb7, 0x3fef7599a3a12077, 0x3fef7ea629e63d6e, 0x3fef8764fa714ba9, 0x3fef8fd5ffae41db, 0x3fef97f924c9099b, 0x3fef9fce55adb2c8, 0x3fefa7557f08a517, 0x3fefae8e8e46cfbb, 0x3fefb5797195d741, 0x3fefbc1617e44186, 0x3fefc26470e19fd3, 0x3fefc8646cfeb721, 0x3fefce15fd6da67b, 0x3fefd37914220b84, 0x3fefd88da3d12526, 0x3fefdd539ff1f456, 0x3fefe1cafcbd5b09, 0x3fefe5f3af2e3940, 0x3fefe9cdad01883a, 0x3fefed58ecb673c4, 0x3feff095658e71ad, 0x3feff3830f8d575c, 0x3feff621e3796d7e, 0x3feff871dadb81df, 0x3feffa72effef75d, 0x3feffc251df1d3f8, 0x3feffd886084cd0d, 0x3feffe9cb44b51a1, 0x3fefff62169b92db, 0x3fefffd8858e8a92, 0x3ff0000000000000]> : tensor<257xui64>
  %4 = stablehlo.reshape %2 : (!w) -> !w1
  %5 = "stablehlo.gather"(%3, %4) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<257xui64>, !w1) -> !d
  %6 = stablehlo.constant dense<257> : !w
  %7 = stablehlo.compare LT, %2, %6, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = stablehlo.select %7, %5, %8 : !b, !d
  %10 = stablehlo.constant dense<[0, 0x3bfab967fe6b7a9b, 0x3c29878ebe836d9d, 0x3c2b5f91ee371d64, 0xbbfb1d63091a0130, 0xbbd3fe9bc66286c7, 0x3c2686f65ba93ac0, 0x3c4a2669a693a8e1, 0xbc2912bd0d569a90, 0xbc389bc74b58c513, 0xbc22e1ebe392bffe, 0xbc5fec446daea6ad, 0xbc49a088a8bf6b2c, 0xbc54b109f2406c4c, 0xbc4f4022d03f6c9a, 0x3c55f7589f083399, 0xbc3e2718d26ed688, 0x3c5e5399ba0967b8, 0xbc24f39df133fb21, 0x3c32fda2d73295ee, 0x3c4a2704729ae56d, 0x3c519db1f70118ca, 0xbc6523434d1b3cfa, 0xbc6242c8e1053452, 0x3c513000a89a11e0, 0xbc6198c21fbf7718, 0xbc5285a24119f7b1, 0xbc29f9976af04aa5, 0x3c6531ff779ddac6, 0x3c5f0cd73fb5d8d4, 0x3c61d5eeec501b2f, 0xbc6192952df10db8, 0xbc626d19b9ff8d82, 0x3c69632d189956fe, 0xbc687905ffd084ad, 0x3c6bbe5d5d75cbd8, 0xbc1af1439e521935, 0x3c52382b0aecadf8, 0x3c675b92277107ad, 0x3c646ac3f9fd0227, 0xbc642deef11da2c4, 0xbc62dba4580ed7bb, 0xbc0412cdb72583cc, 0x3c53b3a7b8d1200d, 0x3c7824c20ab7aa9a, 0x3c622575f33366be, 0xbc6720d41c13519e, 0x3c799b04e23259ef, 0xbc75d28da2c4612d, 0xbc77501ba473da6f, 0xbc73cb002f96e062, 0x3c7f36dc4a9c2294, 0x3c70c97c4afa2518, 0xbc701ea0fe4dff23, 0x3c62417218792858, 0xbc7fab8e2103fbd6, 0xbc1efdc0d58cf620, 0x3c7634ff2fa75245, 0x3c510d2b4a664121, 0xbc738b470592c7b3, 0xbc744b19e0864c5d, 0x3c72b2adc9041b2c, 0x3c19a3f21ef3e8d9, 0xbc492379eb01c6b6, 0xbc672cedd3d5a610, 0xbc672eb2db8c621e, 0x3c6684319e5ad5b1, 0xbc715e8cce261c55, 0x3c66da81290bdbab, 0xbc7bec6f01bc22f1, 0xbc7d5f106ee5ccf7, 0x3c5414ae7e555208, 0x3c65b362cb974183, 0x3c69e1a5bd9269d4, 0xbc7813aabb515206, 0xbc7bec2669c68e74, 0x3c56850e59c37f8f, 0xbc6c8bce9d93efb8, 0x3c7550ec87bc0575, 0xbc4e7576fa6c944e, 0x3c5e0d891d3c6841, 0xbc67bc380ef24ba7, 0xbc7dd0f7c33edee6, 0x3c706846d44a238f, 0xbc32ec1fc1b776b8, 0xbc7297ab1ca2d7db, 0xbc734a35e7c2368c, 0x3c8b937d9091ff70, 0xbc8a5a014347406c, 0xbc8fe573741a9bd4, 0xbc88d3d7de6ee9b2, 0xbc8bb58fb774f8ee, 0xbc8ef23b69abe4f1, 0x3c7f3660558a0213, 0xbc87eef2ccc50575, 0xbc633656c68a1d4a, 0x3c8b25dd267f6600, 0xbc610d9dcafb74cb, 0xbc83a7b177c68fb2, 0x3c7c533d0a284a8d, 0xbc85da743ef3770c, 0x3c756d6c7af02d5c, 0xbc514981c796ee46, 0xbc8b19fafe36587a, 0xbc6efcc626f74a6f, 0xbc8abf2a5e95e6e5, 0xbc81fcb3a35857e7, 0xbc7a038026abe6b2, 0x3c7e3e25e3954964, 0xbc80219f5f0f79ce, 0x3c836916608c5061, 0x3c87b38d675140ca, 0x3c68076a2cfdc6b3, 0x3c6ca1953514e41b, 0xbc827ee16d719b94, 0x3c52630cfafceaa1, 0x3c63c293edceb327, 0x3c7693463a2c2e6f, 0xbc7a12eb89da0257, 0x3c84570d9efe26df, 0xbc875720992bfbb2, 0x3c857a25f8b13430, 0x3c8069ea9c0bc32a, 0x3c7dea89a9b8f727, 0xbc7251b352ff2a37, 0x3c61248f09e6587c, 0x3c8c3d64fbf5de23, 0x3c4750ab23477b61, 0xbc8bdd3413b26456, 0x3c625d4f802be257, 0xbc8dbc03c84e226e, 0xbc7d9e3fbe2e15a0, 0x3c80d4ef0f1d915c, 0x3c019900a3b9a3a2, 0x3c75cfce8d84068f, 0xbc80adadbdb4c65a, 0xbc70f537acdf0ad7, 0x3c7162715ef03f85, 0xbc89c8d8ce93c917, 0xbc85dea12d66bb66, 0xbc76f420f8ea3475, 0x3c845ba6478086cc, 0xbc82dabc0c3f64cd, 0x3c8db6ea04a8678f, 0xbc82c5e12ed1336d, 0x3c61d9fcd83634d7, 0xbc66dfa99c86f2f1, 0xbc63be953a7fe996, 0x3c83d419a920df0b, 0xbc8561335da0f4e7, 0xbc815479a240665e, 0x3c77783e907fbd7b, 0xbc830ee286712474, 0x3c8c5fadd5ffb36f, 0x3c7b1dfcb60445c2, 0xbc8e0ca3acbd049a, 0xbc7128bb015df175, 0x3c81b4c0dd3f212a, 0xbc7e911152248d10, 0xbc897a441584a179, 0x3c39f630e8b6dac8, 0x3c8a8b8c85baaa9b, 0xbc847fbe07bea548, 0xbc83a79a438bf8cc, 0xbc8926da300ffcce, 0x3c75a1bb35ad6d2e, 0xbc8eb6b8bf11a493, 0xbc6df49b307c8602, 0xbc8bc69f324e6d61, 0xbc81529abff40e45, 0x3c87ea4e370753b6, 0x3c4beacbd88500b4, 0xbc8825a732ac700a, 0x3c62156026a1e028, 0x3c5b157fd80e2946, 0xbc8b4ca2bab1322c, 0xbc76e0b1757c8d07, 0xbc65c058dd8eaba5, 0x3c6d86cac7c5ff5b, 0x3c6b2ad324aa35c1, 0xbc52fb761e946603, 0x3c8c42d3e10851d1, 0x3c7e57613b68f6ab, 0xbc6f2fa062496738, 0xbc5e7b6bb5ab58ae, 0x3c8195ff41bc55fe, 0xbc5101da3540130a, 0xbc7f07656d4e6652, 0xbc84ef5295d25af2, 0xbc880ed9233a9630, 0xbc7e8c61c6393d55, 0x3c8800f4ce65cd6e, 0x3c7457e610231ac2, 0xbc85811000b39d84, 0xbc7adee7eae69460, 0x3c76b7872773830d, 0x3c883c37c6107db3, 0xbc82cc4c1f8ba966, 0xbc8514ea88425567, 0xbc602d182acdf825, 0xbc8014c76c126527, 0xbc7bc7094538d678, 0x3c8a873889744882, 0x3c89075d6e6dfc8b, 0xbc616b56f2847754, 0x3c82128794da5a50, 0xbc7d0afe686b5e0a, 0x3c8cdfc7ce9dc3e9, 0x3c8760b1e2e3f81e, 0xbc892ec52ea226a3, 0x3c7c6c8c615e7277, 0x3c719119d358de05, 0x3c7e82c791f59cc2, 0xbc7b6066ef81af2a, 0x3c86310a67fe774f, 0x3c8c853b7bf7e0cd, 0x3c752c7adc6b4989, 0xbc626a6c1f015601, 0xbc820cb81c8d94ab, 0x3c45407460bdfc07, 0xbc7d7bafb51f72e6, 0xbc88fde71e361c05, 0xbc78ee01e695ac05, 0x3c71f4a188aa3680, 0x3c7562172a361fd3, 0x3c78561ce9d5ef5b, 0x3c884f31d743195c, 0x3c8ba92d57ebfedd, 0x3c7ab256778ffcb6, 0xbc78cfd77fd970d2, 0xbc8e2ae0eea5963b, 0x3c7f2a06fab9f9d1, 0xbc87a0a8ca13571f, 0xbc73a9e414732d97, 0x3c71bfac7397cc08, 0xbc458ec496dc4ecb, 0x3c81ec8668ecacee, 0x3c83143dc43a9b9d, 0xbc75dd6f830d4c09, 0x3c852e9d7b772791, 0xbc887df6378811c7, 0xbc7ab13cbbec1781, 0x3c6a23e3202a884e, 0x3c8b213f18c9cf17, 0x3c6521ecd0c67e35, 0xbc7e6e462a7ae686, 0x3c801a8ce18a4b9e, 0xbc795e1e79d335f7, 0xbc6c57bc2e24aa15, 0x3c78b1c676208aa4, 0xbc88b4cdcdb25956, 0x3c77a7d209f32d43, 0xbc81354d4556e4cb, 0x3c75b43366df6670, 0x3c85dda3c81fbd0d, 0x3c8359c71883bcf7, 0]> : tensor<257xui64>
  %11 = stablehlo.reshape %2 : (!w) -> !w1
  %12 = "stablehlo.gather"(%10, %11) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<257xui64>, !w1) -> !d
  %13 = stablehlo.compare LT, %2, %6, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.select %13, %12, %8 : !b, !d
  %15 = stablehlo.subtract %0, %2 : !w
  %16 = stablehlo.reshape %15 : (!w) -> !w1
  %17 = "stablehlo.gather"(%3, %16) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<257xui64>, !w1) -> !d
  %18 = stablehlo.compare LT, %15, %6, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.select %18, %17, %8 : !b, !d
  %20 = stablehlo.subtract %0, %2 : !w
  %21 = stablehlo.reshape %20 : (!w) -> !w1
  %22 = "stablehlo.gather"(%10, %21) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<257xui64>, !w1) -> !d
  %23 = stablehlo.compare LT, %20, %6, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.select %23, %22, %8 : !b, !d
  %25 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %26 = stablehlo.constant dense<0x3f56c16c16c16c17> : !d
  %27 = stablehlo.constant dense<0x8000000000000000> : !d
  %28 = stablehlo.xor %26, %27 : !d
  %29 = stablehlo.constant dense<0x3fa5555555555555> : !d
  %30 = func.call @soft_fma(%25, %28, %29) : (!d, !d, !d) -> !d
  %31 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %32 = stablehlo.xor %31, %27 : !d
  %33 = func.call @soft_fma(%25, %30, %32) : (!d, !d, !d) -> !d
  %34 = func.call @soft_mul(%25, %33) : (!d, !d) -> !d
  %35 = stablehlo.constant dense<0x3f2a01a01a01a01a> : !d
  %36 = stablehlo.xor %35, %27 : !d
  %37 = stablehlo.constant dense<0x3f81111111111111> : !d
  %38 = func.call @soft_fma(%25, %36, %37) : (!d, !d, !d) -> !d
  %39 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %40 = stablehlo.xor %39, %27 : !d
  %41 = func.call @soft_fma(%25, %38, %40) : (!d, !d, !d) -> !d
  %42 = func.call @soft_mul(%25, %41) : (!d, !d) -> !d
  %43:2 = func.call @asif_m64_two_prod(%19, %arg0) : (!d, !d) -> (!d, !d)
  %44:2 = func.call @asif_m64_fast_two_sum(%9, %43#0) : (!d, !d) -> (!d, !d)
  %45 = stablehlo.xor %9, %27 : !d
  %46 = func.call @soft_fma(%45, %arg0, %19) : (!d, !d, !d) -> !d
  %47 = func.call @soft_fma(%24, %arg0, %14) : (!d, !d, !d) -> !d
  %48 = func.call @soft_fma(%arg1, %46, %47) : (!d, !d, !d) -> !d
  %49 = func.call @soft_add(%43#1, %44#1) : (!d, !d) -> !d
  %50 = func.call @soft_add(%48, %49) : (!d, !d) -> !d
  %51 = func.call @soft_mul(%arg0, %42) : (!d, !d) -> !d
  %52 = func.call @soft_mul(%19, %51) : (!d, !d) -> !d
  %53 = func.call @soft_fma(%9, %34, %52) : (!d, !d, !d) -> !d
  %54 = func.call @soft_add(%53, %50) : (!d, !d) -> !d
  return %44#0, %54 : !d, !d
}

func.func private @asif_m64_sine_hard(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !w) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<2> : !d
  %4 = stablehlo.shift_right_logical %1#0, %3 : !d
  %5:2 = func.call @u128_sub(%1#0, %1#1, %2, %4) : (!d, !d, !d, !d) -> (!d, !d)
  %6 = stablehlo.add %1#2, %arg2 : !w
  %7 = func.call @asif_m64_nearest(%5#0, %5#1, %6) : (!d, !d, !w) -> !d
  %8:2 = func.call @u128_add(%1#0, %1#1, %2, %4) : (!d, !d, !d, !d) -> (!d, !d)
  %9 = stablehlo.add %1#2, %arg2 : !w
  %10 = func.call @asif_m64_nearest(%8#0, %8#1, %9) : (!d, !d, !w) -> !d
  %11 = stablehlo.compare EQ, %7, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.constant dense<1> : !w
  %13 = stablehlo.constant dense<0> : !w
  %14 = stablehlo.select %11, %12, %13 : !b, !w
  return %7, %14 : !d, !w
}

func.func private @asif_m64_sine_round(%arg0: !d, %arg1: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x3bd0000000000000> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_add(%arg1, %1) : (!d, !d) -> !d
  %3 = func.call @soft_add(%arg0, %2) : (!d, !d) -> !d
  %4 = func.call @soft_sub(%arg1, %1) : (!d, !d) -> !d
  %5 = func.call @soft_add(%arg0, %4) : (!d, !d) -> !d
  %6 = func.call @soft_eq(%3, %5) : (!d, !d) -> !b
  %7 = stablehlo.constant dense<1> : !w
  %8 = stablehlo.constant dense<0> : !w
  %9:2 = func.call @asif_m64_sine_hard(%arg0, %arg1, %8) : (!d, !d, !w) -> (!d, !w)
  %10 = stablehlo.select %6, %3, %9#0 : !b, !d
  %11 = stablehlo.select %6, %7, %9#1 : !b, !w
  return %10, %11 : !d, !w
}

func.func private @as_if_sin_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e50000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !w
  %8:4 = func.call @asif_m64_quarter_turns(%7, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %9 = stablehlo.convert %8#3 : (!w) -> !d
  %10 = stablehlo.constant dense<62> : !d
  %11 = stablehlo.shift_left %9, %10 : !d
  %12 = stablehlo.xor %arg0, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_sine_core(%8#0, %8#1, %8#2) : (!d, !d, !w) -> (!d, !d)
  %16:2 = func.call @asif_m64_sine_round(%15#0, %15#1) : (!d, !d) -> (!d, !w)
  %17 = stablehlo.compare NE, %16#1, %7, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.or %14, %16#0 : !d
  %19 = stablehlo.constant dense<true> : !b
  %20 = stablehlo.constant dense<false> : !b
  %21 = stablehlo.select %17, %19, %20 : !b, !b
  %22 = stablehlo.select %6, %arg0, %18 : !b, !d
  %23 = stablehlo.select %6, %19, %21 : !b, !b
  %24 = stablehlo.select %3, %4, %22 : !b, !d
  %25 = stablehlo.select %3, %19, %23 : !b, !b
  return %25, %24 : !b, !d
}

func.func private @as_if_cos_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e40000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %8 = stablehlo.constant dense<1> : !w
  %9:4 = func.call @asif_m64_quarter_turns(%8, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %10 = stablehlo.convert %9#3 : (!w) -> !d
  %11 = stablehlo.constant dense<62> : !d
  %12 = stablehlo.shift_left %10, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_sine_core(%9#0, %9#1, %9#2) : (!d, !d, !w) -> (!d, !d)
  %16:2 = func.call @asif_m64_sine_round(%15#0, %15#1) : (!d, !d) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.or %14, %16#0 : !d
  %20 = stablehlo.constant dense<true> : !b
  %21 = stablehlo.constant dense<false> : !b
  %22 = stablehlo.select %18, %20, %21 : !b, !b
  %23 = stablehlo.select %6, %7, %19 : !b, !d
  %24 = stablehlo.select %6, %20, %22 : !b, !b
  %25 = stablehlo.select %3, %4, %23 : !b, !d
  %26 = stablehlo.select %3, %20, %24 : !b, !b
  return %26, %25 : !b, !d
}

func.func private @asif_m64_dd_div(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0 = func.call @soft_div(%arg0, %arg2) : (!d, !d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%2, %arg2, %arg0) : (!d, !d, !d) -> !d
  %4 = stablehlo.xor %0, %1 : !d
  %5 = func.call @soft_add(%3, %arg1) : (!d, !d) -> !d
  %6 = func.call @soft_fma(%4, %arg3, %5) : (!d, !d, !d) -> !d
  %7 = func.call @soft_div(%6, %arg2) : (!d, !d) -> !d
  return %0, %7 : !d, !d
}

func.func private @asif_m64_tan_guess(%arg0: !d, %arg1: !d, %arg2: !w) -> (!d, !w) {
  %0:2 = func.call @asif_m64_sine_core(%arg0, %arg1, %arg2) : (!d, !d, !w) -> (!d, !d)
  %1:2 = func.call @asif_m64_dd_norm(%0#0, %0#1) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %arg0, %2 : !d
  %4 = stablehlo.xor %arg1, %2 : !d
  %5 = stablehlo.constant dense<256> : !w
  %6 = stablehlo.subtract %5, %arg2 : !w
  %7:2 = func.call @asif_m64_sine_core(%3, %4, %6) : (!d, !d, !w) -> (!d, !d)
  %8:2 = func.call @asif_m64_dd_norm(%7#0, %7#1) : (!d, !d) -> (!d, !d)
  %9:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %8#0, %8#1) : (!d, !d, !d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<65> : !w
  %11:2 = func.call @asif_m64_dd_near(%9#0, %9#1, %10) : (!d, !d, !w) -> (!d, !w)
  return %11#0, %11#1 : !d, !w
}

func.func private @as_if_tan_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e40000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !w
  %8:4 = func.call @asif_m64_quarter_turns(%7, %1) : (!w, !d) -> (!d, !d, !w, !w)
  %9 = stablehlo.convert %8#3 : (!w) -> !d
  %10 = stablehlo.constant dense<63> : !d
  %11 = stablehlo.shift_left %9, %10 : !d
  %12 = stablehlo.xor %arg0, %11 : !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.and %12, %13 : !d
  %15:2 = func.call @asif_m64_tan_guess(%8#0, %8#1, %8#2) : (!d, !d, !w) -> (!d, !w)
  %16 = stablehlo.compare NE, %15#1, %7, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %14, %15#0 : !d
  %18 = stablehlo.constant dense<true> : !b
  %19 = stablehlo.constant dense<false> : !b
  %20 = stablehlo.select %16, %18, %19 : !b, !b
  %21 = stablehlo.select %6, %arg0, %17 : !b, !d
  %22 = stablehlo.select %6, %18, %20 : !b, !b
  %23 = stablehlo.select %3, %4, %21 : !b, !d
  %24 = stablehlo.select %3, %18, %22 : !b, !b
  return %24, %23 : !b, !d
}

func.func private @asif_m64_half_turns(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x4340000000000000> : !d
  %1 = func.call @soft_le(%0, %arg0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = func.call @soft_rint(%arg0) : (!d) -> !d
  %4 = func.call @soft_sub(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_to_i64(%3) : (!d) -> !d
  %6 = stablehlo.constant dense<1> : !d
  %7 = stablehlo.and %5, %6 : !d
  %8 = stablehlo.select %1, %2, %4 : !b, !d
  %9 = stablehlo.select %1, %2, %7 : !b, !d
  return %8, %9 : !d, !d
}

func.func private @asif_m64_sinpi_tiny(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x7e70000000000000> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %3:2 = func.call @asif_m64_two_prod(%1, %2) : (!d, !d) -> (!d, !d)
  %4 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %5 = func.call @soft_fma(%1, %4, %3#1) : (!d, !d, !d) -> !d
  %6 = stablehlo.constant dense<0xfffffc18> : !w
  %7:2 = func.call @asif_m64_sine_hard(%3#0, %5, %6) : (!d, !d, !w) -> (!d, !w)
  return %7#0, %7#1 : !d, !w
}

func.func private @asif_m64_sinpi_guess(%arg0: !w, %arg1: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4080000000000000> : !d
  %1 = func.call @soft_mul(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f60000000000000> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg1) : (!d, !d, !d) -> !d
  %7 = func.call @soft_to_i32(%2) : (!d) -> !w
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %arg0, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.xor %6, %4 : !d
  %11 = stablehlo.select %9, %10, %6 : !b, !d
  %12 = stablehlo.compare NE, %arg0, %8, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<256> : !w
  %14 = stablehlo.subtract %13, %7 : !w
  %15 = stablehlo.select %12, %14, %7 : !b, !w
  %16 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %17:2 = func.call @asif_m64_two_prod(%11, %16) : (!d, !d) -> (!d, !d)
  %18 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %19 = func.call @soft_fma(%11, %18, %17#1) : (!d, !d, !d) -> !d
  %20:2 = func.call @asif_m64_sine_core(%17#0, %19, %15) : (!d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_sine_round(%20#0, %20#1) : (!d, !d) -> (!d, !w)
  return %21#0, %21#1 : !d, !w
}

func.func private @as_if_sinpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0> : !d
  %7 = func.call @soft_eq(%5#0, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.and %arg0, %8 : !d
  %10 = stablehlo.xor %arg0, %5#0 : !d
  %11 = stablehlo.constant dense<63> : !d
  %12 = stablehlo.shift_left %5#1, %11 : !d
  %13 = stablehlo.xor %10, %12 : !d
  %14 = stablehlo.and %13, %8 : !d
  %15 = stablehlo.and %5#0, %0 : !d
  %16 = stablehlo.constant dense<0x3c30000000000000> : !d
  %17 = func.call @soft_lt(%15, %16) : (!d, !d) -> !b
  %18:2 = func.call @asif_m64_sinpi_tiny(%15) : (!d) -> (!d, !w)
  %19 = stablehlo.constant dense<0> : !w
  %20:2 = func.call @asif_m64_sinpi_guess(%19, %15) : (!w, !d) -> (!d, !w)
  %21 = stablehlo.select %17, %18#0, %20#0 : !b, !d
  %22 = stablehlo.select %17, %18#1, %20#1 : !b, !w
  %23 = stablehlo.compare NE, %22, %19, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %14, %21 : !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %23, %25, %26 : !b, !b
  %28 = stablehlo.select %7, %9, %24 : !b, !d
  %29 = stablehlo.select %7, %25, %27 : !b, !b
  %30 = stablehlo.select %3, %4, %28 : !b, !d
  %31 = stablehlo.select %3, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}

func.func private @as_if_cospi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.and %5#0, %0 : !d
  %7 = stablehlo.constant dense<63> : !d
  %8 = stablehlo.shift_left %5#1, %7 : !d
  %9 = stablehlo.constant dense<0x3e20000000000000> : !d
  %10 = func.call @soft_lt(%6, %9) : (!d, !d) -> !b
  %11 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %12 = stablehlo.or %8, %11 : !d
  %13 = stablehlo.constant dense<1> : !w
  %14:2 = func.call @asif_m64_sinpi_guess(%13, %6) : (!w, !d) -> (!d, !w)
  %15 = stablehlo.constant dense<0> : !w
  %16 = stablehlo.compare NE, %14#1, %15, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %8, %14#0 : !d
  %18 = stablehlo.constant dense<true> : !b
  %19 = stablehlo.constant dense<false> : !b
  %20 = stablehlo.select %16, %18, %19 : !b, !b
  %21 = stablehlo.select %10, %12, %17 : !b, !d
  %22 = stablehlo.select %10, %18, %20 : !b, !b
  %23 = stablehlo.select %3, %4, %21 : !b, !d
  %24 = stablehlo.select %3, %18, %22 : !b, !b
  return %24, %23 : !b, !d
}

func.func private @asif_m64_tanpi_guess(%arg0: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x4080000000000000> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f60000000000000> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg0) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %8:2 = func.call @asif_m64_two_prod(%6, %7) : (!d, !d) -> (!d, !d)
  %9 = stablehlo.constant dense<0x3ca1a62633145c07> : !d
  %10 = func.call @soft_fma(%6, %9, %8#1) : (!d, !d, !d) -> !d
  %11 = func.call @soft_to_i32(%2) : (!d) -> !w
  %12:2 = func.call @asif_m64_tan_guess(%8#0, %10, %11) : (!d, !d, !w) -> (!d, !w)
  return %12#0, %12#1 : !d, !w
}

func.func private @as_if_tanpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %5:2 = func.call @asif_m64_half_turns(%1) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0> : !d
  %7 = func.call @soft_eq(%5#0, %6) : (!d, !d) -> !b
  %8 = stablehlo.constant dense<63> : !d
  %9 = stablehlo.shift_left %5#1, %8 : !d
  %10 = stablehlo.xor %arg0, %9 : !d
  %11 = stablehlo.constant dense<0x8000000000000000> : !d
  %12 = stablehlo.and %10, %11 : !d
  %13 = stablehlo.xor %arg0, %5#0 : !d
  %14 = stablehlo.and %13, %11 : !d
  %15 = stablehlo.and %5#0, %0 : !d
  %16 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %17 = func.call @soft_eq(%15, %16) : (!d, !d) -> !b
  %18 = stablehlo.or %14, %2 : !d
  %19 = stablehlo.constant dense<0x3c30000000000000> : !d
  %20 = func.call @soft_lt(%15, %19) : (!d, !d) -> !b
  %21:2 = func.call @asif_m64_sinpi_tiny(%15) : (!d) -> (!d, !w)
  %22:2 = func.call @asif_m64_tanpi_guess(%15) : (!d) -> (!d, !w)
  %23 = stablehlo.select %20, %21#0, %22#0 : !b, !d
  %24 = stablehlo.select %20, %21#1, %22#1 : !b, !w
  %25 = stablehlo.constant dense<0> : !w
  %26 = stablehlo.compare NE, %24, %25, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %14, %23 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %26, %28, %29 : !b, !b
  %31 = stablehlo.select %17, %18, %27 : !b, !d
  %32 = stablehlo.select %17, %28, %30 : !b, !b
  %33 = stablehlo.select %7, %12, %31 : !b, !d
  %34 = stablehlo.select %7, %28, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %28, %34 : !b, !b
  return %36, %35 : !b, !d
}

func.func private @asif_m64_dd_sqrt(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = func.call @soft_sqrt(%arg0) : (!d) -> !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_fma(%2, %0, %arg0) : (!d, !d, !d) -> !d
  %4 = func.call @soft_add(%3, %arg1) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %6 = func.call @soft_mul(%4, %5) : (!d, !d) -> !d
  %7 = func.call @soft_div(%6, %0) : (!d, !d) -> !d
  return %0, %7 : !d, !d
}

func.func private @asif_m64_atan_leg(%arg0: !d) -> (!d, !d) {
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

func.func private @asif_m64_atan_unit(%arg0: !d, %arg1: !d) -> (!d, !d) {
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

func.func private @asif_m64_atan_turn(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!d, !d) {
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

func.func private @asif_m64_atan_core(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !w) -> (!d, !d) {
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

func.func private @as_if_asin_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %8 = stablehlo.or %3, %7 : !d
  %9 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %11 = func.call @soft_div(%9, %10) : (!d, !d) -> !d
  %12 = stablehlo.select %6, %8, %11 : !b, !d
  %13 = stablehlo.constant dense<0x3e50000000000000> : !d
  %14 = stablehlo.compare LT, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0> : !d
  %16:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %17 = stablehlo.constant dense<0> : !w
  %18:2 = func.call @asif_m64_atan_core(%1, %15, %16#0, %16#1, %17) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %19 = stablehlo.constant dense<67> : !w
  %20:2 = func.call @asif_m64_dd_near(%18#0, %18#1, %19) : (!d, !d, !w) -> (!d, !w)
  %21 = stablehlo.compare NE, %20#1, %17, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.or %3, %20#0 : !d
  %23 = stablehlo.constant dense<true> : !b
  %24 = stablehlo.constant dense<false> : !b
  %25 = stablehlo.select %21, %23, %24 : !b, !b
  %26 = stablehlo.select %14, %arg0, %22 : !b, !d
  %27 = stablehlo.select %14, %23, %25 : !b, !b
  %28 = stablehlo.select %5, %12, %26 : !b, !d
  %29 = stablehlo.select %5, %23, %27 : !b, !b
  return %29, %28 : !b, !d
}

func.func private @as_if_acos_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.shift_right_logical %arg0, %2 : !d
  %4 = stablehlo.convert %3 : (!d) -> !w
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare LE, %5, %1, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %4, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %11 = stablehlo.constant dense<0> : !d
  %12 = stablehlo.select %9, %10, %11 : !b, !d
  %13 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %14 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %15 = func.call @soft_div(%13, %14) : (!d, !d) -> !d
  %16 = stablehlo.select %7, %12, %15 : !b, !d
  %17 = stablehlo.compare NE, %4, %8, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.constant dense<0x3c80000000000000> : !d
  %19 = stablehlo.constant dense<0x3ca0000000000000> : !d
  %20 = stablehlo.select %17, %18, %19 : !b, !d
  %21 = stablehlo.compare LT, %1, %20, UNSIGNED : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %23:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %24:2 = func.call @asif_m64_atan_core(%23#0, %23#1, %1, %11, %4) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %25 = stablehlo.constant dense<67> : !w
  %26:2 = func.call @asif_m64_dd_near(%24#0, %24#1, %25) : (!d, !d, !w) -> (!d, !w)
  %27 = stablehlo.compare NE, %26#1, %8, UNSIGNED : (!w, !w) -> !b
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %27, %28, %29 : !b, !b
  %31 = stablehlo.select %21, %22, %26#0 : !b, !d
  %32 = stablehlo.select %21, %28, %30 : !b, !b
  %33 = stablehlo.select %6, %16, %31 : !b, !d
  %34 = stablehlo.select %6, %28, %32 : !b, !b
  return %34, %33 : !b, !d
}

func.func private @asif_m64_atan_word(%arg0: !d) -> (!d, !d) {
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

func.func private @as_if_atan_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x4370000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %10 = stablehlo.or %3, %9 : !d
  %11 = stablehlo.select %7, %8, %10 : !b, !d
  %12 = stablehlo.constant dense<0x3e40000000000000> : !d
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14:2 = func.call @asif_m64_atan_word(%1) : (!d) -> (!d, !d)
  %15 = stablehlo.constant dense<67> : !w
  %16:2 = func.call @asif_m64_dd_near(%14#0, %14#1, %15) : (!d, !d, !w) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.or %3, %16#0 : !d
  %20 = stablehlo.constant dense<true> : !b
  %21 = stablehlo.constant dense<false> : !b
  %22 = stablehlo.select %18, %20, %21 : !b, !b
  %23 = stablehlo.select %13, %arg0, %19 : !b, !d
  %24 = stablehlo.select %13, %20, %22 : !b, !b
  %25 = stablehlo.select %5, %11, %23 : !b, !d
  %26 = stablehlo.select %5, %20, %24 : !b, !b
  return %26, %25 : !b, !d
}

func.func private @asif_m64_atanpi_tiny(%arg0: !d) -> (!d, !w) {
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

func.func private @asif_m64_dd_mul(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_prod(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_fma(%arg1, %arg2, %0#1) : (!d, !d, !d) -> !d
  %2 = func.call @soft_fma(%arg0, %arg3, %1) : (!d, !d, !d) -> !d
  return %0#0, %2 : !d, !d
}

func.func private @asif_m64_atan_half_turns(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3fd45f306dc9c883> : !d
  %1 = stablehlo.constant dense<0x3c76b01ec5417056> : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %1, %2 : !d
  %4:2 = func.call @asif_m64_dd_mul(%arg0, %arg1, %0, %3) : (!d, !d, !d, !d) -> (!d, !d)
  return %4#0, %4#1 : !d, !d
}

func.func private @as_if_asinpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.compare EQ, %1, %4, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %8 = stablehlo.or %3, %7 : !d
  %9 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %10 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %11 = func.call @soft_div(%9, %10) : (!d, !d) -> !d
  %12 = stablehlo.select %6, %8, %11 : !b, !d
  %13 = stablehlo.constant dense<0> : !d
  %14 = stablehlo.compare EQ, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<0x3db0000000000000> : !d
  %16 = stablehlo.compare LT, %1, %15, UNSIGNED : (!d, !d) -> !b
  %17:2 = func.call @asif_m64_atanpi_tiny(%1) : (!d) -> (!d, !w)
  %18:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %19 = stablehlo.constant dense<0> : !w
  %20:2 = func.call @asif_m64_atan_core(%1, %13, %18#0, %18#1, %19) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_atan_half_turns(%20#0, %20#1) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.constant dense<67> : !w
  %23:2 = func.call @asif_m64_dd_near(%21#0, %21#1, %22) : (!d, !d, !w) -> (!d, !w)
  %24 = stablehlo.select %16, %17#0, %23#0 : !b, !d
  %25 = stablehlo.select %16, %17#1, %23#1 : !b, !w
  %26 = stablehlo.compare NE, %25, %19, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %3, %24 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %26, %28, %29 : !b, !b
  %31 = stablehlo.select %14, %arg0, %27 : !b, !d
  %32 = stablehlo.select %14, %28, %30 : !b, !b
  %33 = stablehlo.select %5, %12, %31 : !b, !d
  %34 = stablehlo.select %5, %28, %32 : !b, !b
  return %34, %33 : !b, !d
}

func.func private @as_if_acospi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<63> : !d
  %3 = stablehlo.shift_right_logical %arg0, %2 : !d
  %4 = stablehlo.convert %3 : (!d) -> !w
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare LE, %5, %1, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare NE, %4, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0> : !d
  %11 = stablehlo.select %9, %5, %10 : !b, !d
  %12 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %13 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %14 = func.call @soft_div(%12, %13) : (!d, !d) -> !d
  %15 = stablehlo.select %7, %11, %14 : !b, !d
  %16 = stablehlo.constant dense<0x3c80000000000000> : !d
  %17 = stablehlo.compare LT, %1, %16, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %19:2 = func.call @asif_m64_atan_leg(%1) : (!d) -> (!d, !d)
  %20:2 = func.call @asif_m64_atan_core(%19#0, %19#1, %1, %10, %4) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %21:2 = func.call @asif_m64_atan_half_turns(%20#0, %20#1) : (!d, !d) -> (!d, !d)
  %22 = stablehlo.constant dense<67> : !w
  %23:2 = func.call @asif_m64_dd_near(%21#0, %21#1, %22) : (!d, !d, !w) -> (!d, !w)
  %24 = stablehlo.compare NE, %23#1, %8, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %24, %25, %26 : !b, !b
  %28 = stablehlo.select %17, %18, %23#0 : !b, !d
  %29 = stablehlo.select %17, %25, %27 : !b, !b
  %30 = stablehlo.select %6, %15, %28 : !b, !d
  %31 = stablehlo.select %6, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}

func.func private @as_if_atanpi_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x4370000000000000> : !d
  %5 = stablehlo.compare LE, %4, %1, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %9 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %10 = stablehlo.or %3, %9 : !d
  %11 = stablehlo.select %7, %8, %10 : !b, !d
  %12 = stablehlo.constant dense<0> : !d
  %13 = stablehlo.compare EQ, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %15 = stablehlo.compare EQ, %1, %14, UNSIGNED : (!d, !d) -> !b
  %16 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %17 = stablehlo.or %3, %16 : !d
  %18 = stablehlo.constant dense<0x3db0000000000000> : !d
  %19 = stablehlo.compare LT, %1, %18, UNSIGNED : (!d, !d) -> !b
  %20:2 = func.call @asif_m64_atanpi_tiny(%1) : (!d) -> (!d, !w)
  %21:2 = func.call @asif_m64_atan_word(%1) : (!d) -> (!d, !d)
  %22:2 = func.call @asif_m64_atan_half_turns(%21#0, %21#1) : (!d, !d) -> (!d, !d)
  %23 = stablehlo.constant dense<67> : !w
  %24:2 = func.call @asif_m64_dd_near(%22#0, %22#1, %23) : (!d, !d, !w) -> (!d, !w)
  %25 = stablehlo.select %19, %20#0, %24#0 : !b, !d
  %26 = stablehlo.select %19, %20#1, %24#1 : !b, !w
  %27 = stablehlo.constant dense<0> : !w
  %28 = stablehlo.compare NE, %26, %27, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.or %3, %25 : !d
  %30 = stablehlo.constant dense<true> : !b
  %31 = stablehlo.constant dense<false> : !b
  %32 = stablehlo.select %28, %30, %31 : !b, !b
  %33 = stablehlo.select %15, %17, %29 : !b, !d
  %34 = stablehlo.select %15, %30, %32 : !b, !b
  %35 = stablehlo.select %13, %arg0, %33 : !b, !d
  %36 = stablehlo.select %13, %30, %34 : !b, !b
  %37 = stablehlo.select %5, %11, %35 : !b, !d
  %38 = stablehlo.select %5, %30, %36 : !b, !b
  return %38, %37 : !b, !d
}

func.func private @asif_m64_dd_add(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_two_sum(%arg0, %arg2) : (!d, !d) -> (!d, !d)
  %1 = func.call @soft_add(%arg1, %arg3) : (!d, !d) -> !d
  %2 = func.call @soft_add(%0#1, %1) : (!d, !d) -> !d
  return %0#0, %2 : !d, !d
}

func.func private @asif_m64_sinh_dd(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_expm1_core(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0> : !d
  %3:2 = func.call @asif_m64_dd_add(%1, %2, %0#0, %0#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_div(%0#0, %0#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_add(%0#0, %0#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %7 = func.call @soft_mul(%5#0, %6) : (!d, !d) -> !d
  %8 = func.call @soft_mul(%5#1, %6) : (!d, !d) -> !d
  return %7, %8 : !d, !d
}

func.func private @as_if_sinh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3e50000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x408633ce8fb9f87d> : !d
  %7 = stablehlo.compare LT, %6, %1, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!d, !d) -> !b
  %10 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %11 = stablehlo.or %3, %8 : !d
  %12 = stablehlo.select %9, %10, %11 : !b, !d
  %13 = stablehlo.constant dense<0x4044000000000000> : !d
  %14 = func.call @soft_lt(%1, %13) : (!d, !d) -> !b
  %15:2 = func.call @asif_m64_sinh_dd(%1) : (!d) -> (!d, !d)
  %16 = stablehlo.constant dense<65> : !w
  %17:2 = func.call @asif_m64_dd_near(%15#0, %15#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<1> : !w
  %19:2 = func.call @asif_m64_exp_far(%1, %18) : (!d, !w) -> (!d, !w)
  %20 = stablehlo.select %14, %17#0, %19#0 : !b, !d
  %21 = stablehlo.select %14, %17#1, %19#1 : !b, !w
  %22 = stablehlo.constant dense<0> : !w
  %23 = stablehlo.compare NE, %21, %22, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.or %3, %20 : !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.constant dense<false> : !b
  %27 = stablehlo.select %23, %25, %26 : !b, !b
  %28 = stablehlo.select %7, %12, %24 : !b, !d
  %29 = stablehlo.select %7, %25, %27 : !b, !b
  %30 = stablehlo.select %5, %arg0, %28 : !b, !d
  %31 = stablehlo.select %5, %25, %29 : !b, !b
  return %31, %30 : !b, !d
}

func.func private @asif_m64_exp_dd(%arg0: !d) -> (!d, !d) {
  %0:3 = func.call @asif_m64_exp_parts(%arg0) : (!d) -> (!d, !d, !w)
  %1 = stablehlo.constant dense<1023> : !w
  %2 = stablehlo.add %0#2, %1 : !w
  %3 = stablehlo.bitcast_convert %2 : (!w) -> !s
  %4 = stablehlo.convert %3 : (!s) -> !l
  %5 = stablehlo.bitcast_convert %4 : (!l) -> !d
  %6 = stablehlo.constant dense<52> : !d
  %7 = stablehlo.shift_left %5, %6 : !d
  %8 = func.call @soft_mul(%0#0, %7) : (!d, !d) -> !d
  %9 = func.call @soft_mul(%0#1, %7) : (!d, !d) -> !d
  %10:2 = func.call @asif_m64_fast_two_sum(%8, %9) : (!d, !d) -> (!d, !d)
  return %10#0, %10#1 : !d, !d
}

func.func private @asif_m64_cosh_dd(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_exp_dd(%arg0) : (!d) -> (!d, !d)
  %1 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %2 = stablehlo.constant dense<0> : !d
  %3:2 = func.call @asif_m64_dd_div(%1, %2, %0#0, %0#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_add(%0#0, %0#1, %3#0, %3#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %6 = func.call @soft_mul(%4#0, %5) : (!d, !d) -> !d
  %7 = func.call @soft_mul(%4#1, %5) : (!d, !d) -> !d
  return %6, %7 : !d, !d
}

func.func private @as_if_cosh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3e40000000000000> : !d
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %5 = stablehlo.constant dense<0x408633ce8fb9f87d> : !d
  %6 = stablehlo.compare LT, %5, %1, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %8 = stablehlo.compare LT, %7, %1, UNSIGNED : (!d, !d) -> !b
  %9 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %10 = stablehlo.select %8, %9, %7 : !b, !d
  %11 = stablehlo.constant dense<0x4044000000000000> : !d
  %12 = func.call @soft_lt(%1, %11) : (!d, !d) -> !b
  %13:2 = func.call @asif_m64_cosh_dd(%1) : (!d) -> (!d, !d)
  %14 = stablehlo.constant dense<69> : !w
  %15:2 = func.call @asif_m64_dd_near(%13#0, %13#1, %14) : (!d, !d, !w) -> (!d, !w)
  %16 = stablehlo.constant dense<1> : !w
  %17:2 = func.call @asif_m64_exp_far(%1, %16) : (!d, !w) -> (!d, !w)
  %18 = stablehlo.select %12, %15#0, %17#0 : !b, !d
  %19 = stablehlo.select %12, %15#1, %17#1 : !b, !w
  %20 = stablehlo.constant dense<0> : !w
  %21 = stablehlo.compare NE, %19, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.constant dense<true> : !b
  %23 = stablehlo.constant dense<false> : !b
  %24 = stablehlo.select %21, %22, %23 : !b, !b
  %25 = stablehlo.select %6, %10, %18 : !b, !d
  %26 = stablehlo.select %6, %22, %24 : !b, !b
  %27 = stablehlo.select %3, %4, %25 : !b, !d
  %28 = stablehlo.select %3, %22, %26 : !b, !b
  return %28, %27 : !b, !d
}

func.func private @asif_m64_tanh_dd(%arg0: !d) -> (!d, !d) {
  %0 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %1:2 = func.call @asif_m64_expm1_core(%0) : (!d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x4000000000000000> : !d
  %3 = stablehlo.constant dense<0> : !d
  %4:2 = func.call @asif_m64_dd_add(%2, %3, %1#0, %1#1) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  return %5#0, %5#1 : !d, !d
}

func.func private @as_if_tanh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.and %arg0, %2 : !d
  %4 = stablehlo.constant dense<0x3e40000000000000> : !d
  %5 = stablehlo.compare LT, %1, %4, UNSIGNED : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0x4034000000000000> : !d
  %7 = func.call @soft_lt(%1, %6) : (!d, !d) -> !b
  %8 = stablehlo.not %7 : !b
  %9 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %10 = stablehlo.compare LT, %9, %1, UNSIGNED : (!d, !d) -> !b
  %11 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %12 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %13 = stablehlo.or %3, %12 : !d
  %14 = stablehlo.select %10, %11, %13 : !b, !d
  %15:2 = func.call @asif_m64_tanh_dd(%1) : (!d) -> (!d, !d)
  %16 = stablehlo.constant dense<65> : !w
  %17:2 = func.call @asif_m64_dd_near(%15#0, %15#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.or %3, %17#0 : !d
  %21 = stablehlo.constant dense<true> : !b
  %22 = stablehlo.constant dense<false> : !b
  %23 = stablehlo.select %19, %21, %22 : !b, !b
  %24 = stablehlo.select %8, %14, %20 : !b, !d
  %25 = stablehlo.select %8, %21, %23 : !b, !b
  %26 = stablehlo.select %5, %arg0, %24 : !b, !d
  %27 = stablehlo.select %5, %21, %25 : !b, !b
  return %27, %26 : !b, !d
}

func.func private @asif_m64_asinh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1 = stablehlo.constant dense<0> : !d
  %2:2 = func.call @asif_m64_two_prod(%arg0, %arg0) : (!d, !d) -> (!d, !d)
  %3:2 = func.call @asif_m64_dd_add(%0, %1, %2#0, %2#1) : (!d, !d, !d, !d) -> (!d, !d)
  %4:2 = func.call @asif_m64_dd_sqrt(%3#0, %3#1) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_add(%arg0, %1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_log_dd(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  return %6#0, %6#1 : !d, !d
}

func.func private @asif_m64_ln_twice(%arg0: !d) -> (!d, !d) {
  %0:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %1:2 = func.call @asif_m64_ln(%0#0, %0#1) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x3fe62e42fefa3800> : !d
  %3 = stablehlo.constant dense<0x3d2ef35793c76730> : !d
  %4:2 = func.call @asif_m64_dd_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_norm(%4#0, %4#1) : (!d, !d) -> (!d, !d)
  return %5#0, %5#1 : !d, !d
}

func.func private @as_if_asinh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %5 = stablehlo.constant dense<0x3e50000000000000> : !d
  %6 = stablehlo.compare LT, %1, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0x4270000000000000> : !d
  %8 = stablehlo.compare LT, %1, %7, UNSIGNED : (!d, !d) -> !b
  %9:2 = func.call @asif_m64_asinh_core(%1) : (!d) -> (!d, !d)
  %10:2 = func.call @asif_m64_ln_twice(%1) : (!d) -> (!d, !d)
  %11 = stablehlo.select %8, %9#0, %10#0 : !b, !d
  %12 = stablehlo.select %8, %9#1, %10#1 : !b, !d
  %13 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %14 = stablehlo.compare LT, %1, %13, UNSIGNED : (!d, !d) -> !b
  %15 = stablehlo.constant dense<64> : !w
  %16 = stablehlo.constant dense<70> : !w
  %17 = stablehlo.select %14, %15, %16 : !b, !w
  %18:2 = func.call @asif_m64_dd_near(%11, %12, %17) : (!d, !d, !w) -> (!d, !w)
  %19 = stablehlo.constant dense<0> : !w
  %20 = stablehlo.compare NE, %18#1, %19, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.xor %arg0, %1 : !d
  %22 = stablehlo.or %21, %18#0 : !d
  %23 = stablehlo.constant dense<true> : !b
  %24 = stablehlo.constant dense<false> : !b
  %25 = stablehlo.select %20, %23, %24 : !b, !b
  %26 = stablehlo.select %6, %arg0, %22 : !b, !d
  %27 = stablehlo.select %6, %23, %25 : !b, !b
  %28 = stablehlo.select %3, %4, %26 : !b, !d
  %29 = stablehlo.select %3, %23, %27 : !b, !b
  return %29, %28 : !b, !d
}

func.func private @asif_m64_acosh_special(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %4 = stablehlo.compare EQ, %arg0, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %6 = stablehlo.select %4, %arg0, %5 : !b, !d
  %7 = stablehlo.select %1, %2, %6 : !b, !d
  return %7 : !d
}

func.func private @asif_m64_acosh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1:2 = func.call @asif_m64_two_sum(%arg0, %0) : (!d, !d) -> (!d, !d)
  %2 = func.call @soft_sub(%arg0, %0) : (!d, !d) -> !d
  %3:2 = func.call @asif_m64_dd_mul_d(%1#0, %1#1, %2) : (!d, !d, !d) -> (!d, !d)
  %4 = stablehlo.constant dense<0> : !d
  %5:2 = func.call @asif_m64_dd_sqrt(%3#0, %3#1) : (!d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_dd_add(%arg0, %4, %5#0, %5#1) : (!d, !d, !d, !d) -> (!d, !d)
  %7:2 = func.call @asif_m64_log_dd(%6#0, %6#1) : (!d, !d) -> (!d, !d)
  return %7#0, %7#1 : !d, !d
}

func.func private @as_if_acosh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3fffffffffffffff> : !d
  %1 = stablehlo.constant dense<0x3ff0000000000001> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_acosh_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x4270000000000000> : !d
  %6 = stablehlo.compare LT, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7:2 = func.call @asif_m64_acosh_core(%arg0) : (!d) -> (!d, !d)
  %8:2 = func.call @asif_m64_ln_twice(%arg0) : (!d) -> (!d, !d)
  %9 = stablehlo.select %6, %7#0, %8#0 : !b, !d
  %10 = stablehlo.select %6, %7#1, %8#1 : !b, !d
  %11 = stablehlo.constant dense<0x3ff2000000000000> : !d
  %12 = stablehlo.compare LT, %arg0, %11, UNSIGNED : (!d, !d) -> !b
  %13 = stablehlo.constant dense<64> : !w
  %14 = stablehlo.constant dense<70> : !w
  %15 = stablehlo.select %12, %13, %14 : !b, !w
  %16:2 = func.call @asif_m64_dd_near(%9, %10, %15) : (!d, !d, !w) -> (!d, !w)
  %17 = stablehlo.constant dense<0> : !w
  %18 = stablehlo.compare NE, %16#1, %17, UNSIGNED : (!w, !w) -> !b
  %19 = stablehlo.constant dense<true> : !b
  %20 = stablehlo.constant dense<false> : !b
  %21 = stablehlo.select %18, %19, %20 : !b, !b
  %22 = stablehlo.select %3, %4, %16#0 : !b, !d
  %23 = stablehlo.select %3, %19, %21 : !b, !b
  return %23, %22 : !b, !d
}

func.func private @asif_m64_atanh_core(%arg0: !d) -> (!d, !d) {
  %0 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %1:2 = func.call @asif_m64_fast_two_sum(%0, %arg0) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x8000000000000000> : !d
  %3 = stablehlo.xor %arg0, %2 : !d
  %4:2 = func.call @asif_m64_fast_two_sum(%0, %3) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_dd_div(%1#0, %1#1, %4#0, %4#1) : (!d, !d, !d, !d) -> (!d, !d)
  %6:2 = func.call @asif_m64_log_dd(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %7 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %8 = func.call @soft_mul(%6#0, %7) : (!d, !d) -> !d
  %9 = func.call @soft_mul(%6#1, %7) : (!d, !d) -> !d
  return %8, %9 : !d, !d
}

func.func private @as_if_atanh_cr_0(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %3 = stablehlo.compare LE, %2, %1, UNSIGNED : (!d, !d) -> !b
  %4 = stablehlo.compare EQ, %1, %2, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x4000000000000000> : !d
  %6 = stablehlo.xor %arg0, %5 : !d
  %7 = stablehlo.constant dense<0x7ff8000000000000> : !d
  %8 = stablehlo.select %4, %6, %7 : !b, !d
  %9 = stablehlo.constant dense<0x3e40000000000000> : !d
  %10 = stablehlo.compare LT, %1, %9, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @asif_m64_atanh_core(%1) : (!d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %13 = stablehlo.compare LT, %1, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.constant dense<64> : !w
  %15 = stablehlo.constant dense<70> : !w
  %16 = stablehlo.select %13, %14, %15 : !b, !w
  %17:2 = func.call @asif_m64_dd_near(%11#0, %11#1, %16) : (!d, !d, !w) -> (!d, !w)
  %18 = stablehlo.constant dense<0> : !w
  %19 = stablehlo.compare NE, %17#1, %18, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.xor %arg0, %1 : !d
  %21 = stablehlo.or %20, %17#0 : !d
  %22 = stablehlo.constant dense<true> : !b
  %23 = stablehlo.constant dense<false> : !b
  %24 = stablehlo.select %19, %22, %23 : !b, !b
  %25 = stablehlo.select %10, %arg0, %21 : !b, !d
  %26 = stablehlo.select %10, %22, %24 : !b, !b
  %27 = stablehlo.select %3, %8, %25 : !b, !d
  %28 = stablehlo.select %3, %22, %26 : !b, !b
  return %28, %27 : !b, !d
}

func.func private @asif_m64_atan2_limit(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!d, !d) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x4002d97c7f3321d2> : !d
  %7 = stablehlo.constant dense<0x3fe921fb54442d18> : !d
  %8 = stablehlo.select %5, %6, %7 : !b, !d
  %9 = stablehlo.constant dense<0> : !d
  %10 = stablehlo.compare EQ, %arg0, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.or %10, %11 : !b
  %13 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %14 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %15 = stablehlo.select %13, %14, %9 : !b, !d
  %16 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %17 = stablehlo.select %12, %15, %16 : !b, !d
  %18 = stablehlo.select %3, %8, %17 : !b, !d
  return %18 : !d
}

func.func private @asif_m64_atan2_tiny(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<2> : !d
  %2 = stablehlo.shift_left %arg0, %1 : !d
  %3 = stablehlo.constant dense<1> : !d
  %4:2 = func.call @u128_sub(%2, %0, %0, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5:3 = func.call @u128_divide(%4#0, %4#1, %arg1) : (!d, !d, !d) -> (!d, !d, !d)
  %6 = stablehlo.constant dense<66> : !w
  %7 = stablehlo.subtract %arg2, %6 : !w
  %8 = func.call @asif_m64_nearest(%5#0, %5#1, %7) : (!d, !d, !w) -> !d
  return %8 : !d
}

func.func private @asif_m64_atan2_angle_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<60> : !w
  %1 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.constant dense<0x3ff921fb54442d18> : !d
  %5 = stablehlo.constant dense<0xffffffc3> : !w
  %6 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %7 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %8 = stablehlo.compare LT, %6, %7, SIGNED : (!s, !s) -> !b
  %9 = stablehlo.constant dense<0> : !w
  %10 = stablehlo.compare NE, %arg3, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.constant dense<0x400921fb54442d18> : !d
  %12 = func.call @asif_m64_atan2_tiny(%arg0, %arg1, %arg2) : (!d, !d, !w) -> !d
  %13 = stablehlo.select %10, %11, %12 : !b, !d
  %14 = stablehlo.constant dense<1022> : !w
  %15 = stablehlo.add %arg2, %14 : !w
  %16 = stablehlo.bitcast_convert %15 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %arg0, %20 : !d
  %22 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %23 = stablehlo.add %arg1, %22 : !d
  %24 = stablehlo.constant dense<0> : !d
  %25:2 = func.call @asif_m64_atan_core(%21, %24, %23, %24, %arg3) : (!d, !d, !d, !d, !w) -> (!d, !d)
  %26 = stablehlo.constant dense<67> : !w
  %27:2 = func.call @asif_m64_dd_near(%25#0, %25#1, %26) : (!d, !d, !w) -> (!d, !w)
  %28 = stablehlo.compare NE, %27#1, %9, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.constant dense<true> : !b
  %30 = stablehlo.constant dense<false> : !b
  %31 = stablehlo.select %28, %29, %30 : !b, !b
  %32 = stablehlo.select %8, %13, %27#0 : !b, !d
  %33 = stablehlo.select %8, %29, %31 : !b, !b
  %34 = stablehlo.select %3, %4, %32 : !b, !d
  %35 = stablehlo.select %3, %29, %33 : !b, !b
  return %35, %34 : !b, !d
}

func.func private @as_if_atan2_cr_0(%arg0: !d, %arg1: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.and %arg0, %3 : !d
  %5 = stablehlo.constant dense<63> : !d
  %6 = stablehlo.shift_right_logical %arg1, %5 : !d
  %7 = stablehlo.convert %6 : (!d) -> !w
  %8 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %9 = stablehlo.constant dense<1> : !d
  %10 = stablehlo.subtract %1, %9 : !d
  %11 = stablehlo.compare LE, %8, %10, UNSIGNED : (!d, !d) -> !b
  %12 = stablehlo.subtract %2, %9 : !d
  %13 = stablehlo.compare LE, %8, %12, UNSIGNED : (!d, !d) -> !b
  %14 = stablehlo.or %11, %13 : !b
  %15 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %16 = stablehlo.compare LT, %15, %1, UNSIGNED : (!d, !d) -> !b
  %17 = stablehlo.compare LT, %15, %2, UNSIGNED : (!d, !d) -> !b
  %18 = stablehlo.or %16, %17 : !b
  %19 = func.call @soft_add(%arg1, %arg0) : (!d, !d) -> !d
  %20 = func.call @asif_m64_atan2_limit(%1, %2, %7) : (!d, !d, !w) -> !d
  %21 = stablehlo.or %20, %4 : !d
  %22 = stablehlo.select %18, %19, %21 : !b, !d
  %23:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %24:2 = func.call @asif_m64_normalize(%2) : (!d) -> (!d, !d)
  %25 = stablehlo.convert %23#1 : (!d) -> !w
  %26 = stablehlo.convert %24#1 : (!d) -> !w
  %27 = stablehlo.subtract %25, %26 : !w
  %28:2 = func.call @asif_m64_atan2_angle_0(%23#0, %24#0, %27, %7) : (!d, !d, !w, !w) -> (!b, !d)
  %29 = stablehlo.or %28#1, %4 : !d
  %30 = stablehlo.constant dense<true> : !b
  %31 = stablehlo.constant dense<false> : !b
  %32 = stablehlo.select %28#0, %30, %31 : !b, !b
  %33 = stablehlo.select %14, %22, %29 : !b, !d
  %34 = stablehlo.select %14, %30, %32 : !b, !b
  return %34, %33 : !b, !d
}

func.func private @asif_m64_parity64(%arg0: !d) -> !w {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg0, %0 : !d
  %2 = stablehlo.convert %1 : (!d) -> !w
  %3 = stablehlo.constant dense<1023> : !w
  %4 = stablehlo.compare LT, %2, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.constant dense<1075> : !w
  %7 = stablehlo.compare LT, %6, %2, UNSIGNED : (!w, !w) -> !b
  %8 = stablehlo.constant dense<2> : !w
  %9 = stablehlo.constant dense<0xfffffffffffff> : !d
  %10 = stablehlo.and %arg0, %9 : !d
  %11 = stablehlo.constant dense<0x10000000000000> : !d
  %12 = stablehlo.or %10, %11 : !d
  %13 = stablehlo.subtract %6, %2 : !w
  %14 = stablehlo.constant dense<1> : !d
  %15 = stablehlo.convert %13 : (!w) -> !d
  %16 = stablehlo.shift_left %14, %15 : !d
  %17 = stablehlo.subtract %16, %14 : !d
  %18 = stablehlo.and %12, %17 : !d
  %19 = stablehlo.constant dense<0> : !d
  %20 = stablehlo.compare NE, %18, %19, UNSIGNED : (!d, !d) -> !b
  %21 = stablehlo.convert %13 : (!w) -> !d
  %22 = stablehlo.shift_right_logical %12, %21 : !d
  %23 = stablehlo.and %22, %14 : !d
  %24 = stablehlo.convert %23 : (!d) -> !w
  %25 = stablehlo.subtract %8, %24 : !w
  %26 = stablehlo.select %20, %5, %25 : !b, !w
  %27 = stablehlo.select %7, %8, %26 : !b, !w
  %28 = stablehlo.select %4, %5, %27 : !b, !w
  return %28 : !w
}

func.func private @asif_m64_pow_tail(%arg0: !d, %arg1: !d) -> !d {
  %0 = stablehlo.constant dense<0x3fc5555555555555> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %4 = func.call @soft_fma(%arg0, %2, %3) : (!d, !d, !d) -> !d
  %5 = stablehlo.constant dense<0x3fc0000000000000> : !d
  %6 = stablehlo.xor %5, %1 : !d
  %7 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %8 = func.call @soft_fma(%arg0, %6, %7) : (!d, !d, !d) -> !d
  %9 = stablehlo.constant dense<0x3fb999999999999a> : !d
  %10 = stablehlo.xor %9, %1 : !d
  %11 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %12 = func.call @soft_fma(%arg0, %10, %11) : (!d, !d, !d) -> !d
  %13 = func.call @soft_mul(%arg1, %arg1) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3fb745d1745d1746> : !d
  %15 = func.call @soft_fma(%arg1, %14, %12) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%arg1, %8, %4) : (!d, !d, !d) -> !d
  %17 = func.call @soft_fma(%13, %15, %16) : (!d, !d, !d) -> !d
  %18 = stablehlo.constant dense<0x3fd0000000000000> : !d
  %19 = stablehlo.xor %18, %1 : !d
  %20 = func.call @soft_mul(%arg1, %17) : (!d, !d) -> !d
  %21 = func.call @soft_fma(%arg0, %19, %20) : (!d, !d, !d) -> !d
  return %21 : !d
}

func.func private @asif_m64_pow_ln(%arg0: !d, %arg1: !d) -> (!d, !d) {
  %0:3 = func.call @asif_m64_ln_reduce(%arg0, %arg1) : (!d, !d) -> (!d, !d, !d)
  %1:2 = func.call @asif_m64_two_prod(%0#2, %0#2) : (!d, !d) -> (!d, !d)
  %2 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %3 = func.call @asif_m64_pow_tail(%0#2, %1#0) : (!d, !d) -> !d
  %4:2 = func.call @asif_m64_fast_two_sum(%2, %3) : (!d, !d) -> (!d, !d)
  %5:2 = func.call @asif_m64_two_prod(%0#2, %1#0) : (!d, !d) -> (!d, !d)
  %6 = func.call @soft_fma(%0#2, %1#1, %5#1) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3c75555555555555> : !d
  %8 = func.call @soft_add(%4#1, %7) : (!d, !d) -> !d
  %9:2 = func.call @asif_m64_dd_mul(%5#0, %6, %4#0, %8) : (!d, !d, !d, !d) -> (!d, !d)
  %10:2 = func.call @asif_m64_fast_two_sum(%0#0, %0#2) : (!d, !d) -> (!d, !d)
  %11 = stablehlo.constant dense<0x3fe0000000000000> : !d
  %12 = func.call @soft_mul(%1#0, %11) : (!d, !d) -> !d
  %13 = stablehlo.constant dense<0x8000000000000000> : !d
  %14 = stablehlo.xor %12, %13 : !d
  %15:2 = func.call @asif_m64_fast_two_sum(%10#0, %14) : (!d, !d) -> (!d, !d)
  %16:2 = func.call @asif_m64_fast_two_sum(%15#0, %9#0) : (!d, !d) -> (!d, !d)
  %17 = func.call @soft_add(%10#1, %15#1) : (!d, !d) -> !d
  %18 = func.call @soft_mul(%1#1, %11) : (!d, !d) -> !d
  %19 = func.call @soft_sub(%0#1, %18) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#1, %19) : (!d, !d) -> !d
  %21 = func.call @soft_add(%16#1, %20) : (!d, !d) -> !d
  %22 = func.call @soft_add(%17, %21) : (!d, !d) -> !d
  %23:2 = func.call @asif_m64_fast_two_sum(%16#0, %22) : (!d, !d) -> (!d, !d)
  return %23#0, %23#1 : !d, !d
}

func.func private @asif_m64_pow_exp(%arg0: !d, %arg1: !d) -> (!d, !w) {
  %0 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = func.call @soft_to_i32(%2) : (!d) -> !w
  %4 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %5 = func.call @soft_mul(%2, %4) : (!d, !d) -> !d
  %6 = func.call @soft_sub(%arg0, %5) : (!d, !d) -> !d
  %7 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %8 = stablehlo.constant dense<0x8000000000000000> : !d
  %9 = stablehlo.xor %7, %8 : !d
  %10 = func.call @soft_fma(%2, %9, %arg1) : (!d, !d, !d) -> !d
  %11:2 = func.call @asif_m64_fast_two_sum(%6, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<127> : !w
  %13 = stablehlo.and %3, %12 : !w
  %14:2 = func.call @asif_m64_exp_core(%11#0, %11#1, %13) : (!d, !d, !w) -> (!d, !d)
  %15 = stablehlo.bitcast_convert %3 : (!w) -> !s
  %16 = stablehlo.constant dense<7> : !s
  %17 = stablehlo.shift_right_arithmetic %15, %16 : !s
  %18 = stablehlo.bitcast_convert %17 : (!s) -> !w
  %19 = stablehlo.constant dense<0xfffffc03> : !w
  %20 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %21 = stablehlo.bitcast_convert %19 : (!w) -> !s
  %22 = stablehlo.compare LT, %20, %21, SIGNED : (!s, !s) -> !b
  %23 = stablehlo.constant dense<66> : !w
  %24:2 = func.call @asif_m64_dd_code(%14#0, %14#1, %18, %23) : (!d, !d, !w, !w) -> (!d, !w)
  %25:2 = func.call @asif_m64_dd_near(%14#0, %14#1, %23) : (!d, !d, !w) -> (!d, !w)
  %26 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %27 = stablehlo.convert %26 : (!s) -> !l
  %28 = stablehlo.bitcast_convert %27 : (!l) -> !d
  %29 = stablehlo.constant dense<52> : !d
  %30 = stablehlo.shift_left %28, %29 : !d
  %31 = stablehlo.add %25#0, %30 : !d
  %32 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %33 = stablehlo.compare LE, %32, %31, UNSIGNED : (!d, !d) -> !b
  %34 = stablehlo.constant dense<1> : !w
  %35 = stablehlo.select %33, %32, %31 : !b, !d
  %36 = stablehlo.select %33, %34, %25#1 : !b, !w
  %37 = stablehlo.select %22, %24#0, %35 : !b, !d
  %38 = stablehlo.select %22, %24#1, %36 : !b, !w
  return %37, %38 : !d, !w
}

func.func private @asif_m64_split64(%arg0: !d) -> (!d, !w) {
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

func.func private @asif_m64_mul_limb_32(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !d, %arg24: !d, %arg25: !d, %arg26: !d, %arg27: !d, %arg28: !d, %arg29: !d, %arg30: !d, %arg31: !d, %arg32: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<32> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:35 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %arg7, %s5_10 = %arg8, %s5_11 = %arg9, %s5_12 = %arg10, %s5_13 = %arg11, %s5_14 = %arg12, %s5_15 = %arg13, %s5_16 = %arg14, %s5_17 = %arg15, %s5_18 = %arg16, %s5_19 = %arg17, %s5_20 = %arg18, %s5_21 = %arg19, %s5_22 = %arg20, %s5_23 = %arg21, %s5_24 = %arg22, %s5_25 = %arg23, %s5_26 = %arg24, %s5_27 = %arg25, %s5_28 = %arg26, %s5_29 = %arg27, %s5_30 = %arg28, %s5_31 = %arg29, %s5_32 = %arg30, %s5_33 = %arg31, %s5_34 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %s5_9, %26 : !b, !d
    %30 = stablehlo.constant dense<8> : !w
    %31 = stablehlo.compare EQ, %s5_1, %30, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %s5_10, %29 : !b, !d
    %33 = stablehlo.constant dense<9> : !w
    %34 = stablehlo.compare EQ, %s5_1, %33, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %s5_11, %32 : !b, !d
    %36 = stablehlo.constant dense<10> : !w
    %37 = stablehlo.compare EQ, %s5_1, %36, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %s5_12, %35 : !b, !d
    %39 = stablehlo.constant dense<11> : !w
    %40 = stablehlo.compare EQ, %s5_1, %39, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %s5_13, %38 : !b, !d
    %42 = stablehlo.constant dense<12> : !w
    %43 = stablehlo.compare EQ, %s5_1, %42, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %s5_14, %41 : !b, !d
    %45 = stablehlo.constant dense<13> : !w
    %46 = stablehlo.compare EQ, %s5_1, %45, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %s5_15, %44 : !b, !d
    %48 = stablehlo.constant dense<14> : !w
    %49 = stablehlo.compare EQ, %s5_1, %48, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %s5_16, %47 : !b, !d
    %51 = stablehlo.constant dense<15> : !w
    %52 = stablehlo.compare EQ, %s5_1, %51, UNSIGNED : (!w, !w) -> !b
    %53 = stablehlo.select %52, %s5_17, %50 : !b, !d
    %54 = stablehlo.constant dense<16> : !w
    %55 = stablehlo.compare EQ, %s5_1, %54, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %s5_18, %53 : !b, !d
    %57 = stablehlo.constant dense<17> : !w
    %58 = stablehlo.compare EQ, %s5_1, %57, UNSIGNED : (!w, !w) -> !b
    %59 = stablehlo.select %58, %s5_19, %56 : !b, !d
    %60 = stablehlo.constant dense<18> : !w
    %61 = stablehlo.compare EQ, %s5_1, %60, UNSIGNED : (!w, !w) -> !b
    %62 = stablehlo.select %61, %s5_20, %59 : !b, !d
    %63 = stablehlo.constant dense<19> : !w
    %64 = stablehlo.compare EQ, %s5_1, %63, UNSIGNED : (!w, !w) -> !b
    %65 = stablehlo.select %64, %s5_21, %62 : !b, !d
    %66 = stablehlo.constant dense<20> : !w
    %67 = stablehlo.compare EQ, %s5_1, %66, UNSIGNED : (!w, !w) -> !b
    %68 = stablehlo.select %67, %s5_22, %65 : !b, !d
    %69 = stablehlo.constant dense<21> : !w
    %70 = stablehlo.compare EQ, %s5_1, %69, UNSIGNED : (!w, !w) -> !b
    %71 = stablehlo.select %70, %s5_23, %68 : !b, !d
    %72 = stablehlo.constant dense<22> : !w
    %73 = stablehlo.compare EQ, %s5_1, %72, UNSIGNED : (!w, !w) -> !b
    %74 = stablehlo.select %73, %s5_24, %71 : !b, !d
    %75 = stablehlo.constant dense<23> : !w
    %76 = stablehlo.compare EQ, %s5_1, %75, UNSIGNED : (!w, !w) -> !b
    %77 = stablehlo.select %76, %s5_25, %74 : !b, !d
    %78 = stablehlo.constant dense<24> : !w
    %79 = stablehlo.compare EQ, %s5_1, %78, UNSIGNED : (!w, !w) -> !b
    %80 = stablehlo.select %79, %s5_26, %77 : !b, !d
    %81 = stablehlo.constant dense<25> : !w
    %82 = stablehlo.compare EQ, %s5_1, %81, UNSIGNED : (!w, !w) -> !b
    %83 = stablehlo.select %82, %s5_27, %80 : !b, !d
    %84 = stablehlo.constant dense<26> : !w
    %85 = stablehlo.compare EQ, %s5_1, %84, UNSIGNED : (!w, !w) -> !b
    %86 = stablehlo.select %85, %s5_28, %83 : !b, !d
    %87 = stablehlo.constant dense<27> : !w
    %88 = stablehlo.compare EQ, %s5_1, %87, UNSIGNED : (!w, !w) -> !b
    %89 = stablehlo.select %88, %s5_29, %86 : !b, !d
    %90 = stablehlo.constant dense<28> : !w
    %91 = stablehlo.compare EQ, %s5_1, %90, UNSIGNED : (!w, !w) -> !b
    %92 = stablehlo.select %91, %s5_30, %89 : !b, !d
    %93 = stablehlo.constant dense<29> : !w
    %94 = stablehlo.compare EQ, %s5_1, %93, UNSIGNED : (!w, !w) -> !b
    %95 = stablehlo.select %94, %s5_31, %92 : !b, !d
    %96 = stablehlo.constant dense<30> : !w
    %97 = stablehlo.compare EQ, %s5_1, %96, UNSIGNED : (!w, !w) -> !b
    %98 = stablehlo.select %97, %s5_32, %95 : !b, !d
    %99 = stablehlo.constant dense<31> : !w
    %100 = stablehlo.compare EQ, %s5_1, %99, UNSIGNED : (!w, !w) -> !b
    %101 = stablehlo.select %100, %s5_33, %98 : !b, !d
    %102:2 = func.call @u64_mul_wide(%101, %arg32) : (!d, !d) -> (!d, !d)
    %103:2 = func.call @u128_add(%102#0, %102#1, %0, %s5_34) : (!d, !d, !d, !d) -> (!d, !d)
    %104 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %105 = stablehlo.select %104, %103#1, %s5_2 : !b, !d
    %106 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %107 = stablehlo.select %106, %103#1, %s5_3 : !b, !d
    %108 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %109 = stablehlo.select %108, %103#1, %s5_4 : !b, !d
    %110 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %111 = stablehlo.select %110, %103#1, %s5_5 : !b, !d
    %112 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %113 = stablehlo.select %112, %103#1, %s5_6 : !b, !d
    %114 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %115 = stablehlo.select %114, %103#1, %s5_7 : !b, !d
    %116 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %117 = stablehlo.select %116, %103#1, %s5_8 : !b, !d
    %118 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %119 = stablehlo.select %118, %103#1, %s5_9 : !b, !d
    %120 = stablehlo.compare EQ, %s5_1, %30, UNSIGNED : (!w, !w) -> !b
    %121 = stablehlo.select %120, %103#1, %s5_10 : !b, !d
    %122 = stablehlo.compare EQ, %s5_1, %33, UNSIGNED : (!w, !w) -> !b
    %123 = stablehlo.select %122, %103#1, %s5_11 : !b, !d
    %124 = stablehlo.compare EQ, %s5_1, %36, UNSIGNED : (!w, !w) -> !b
    %125 = stablehlo.select %124, %103#1, %s5_12 : !b, !d
    %126 = stablehlo.compare EQ, %s5_1, %39, UNSIGNED : (!w, !w) -> !b
    %127 = stablehlo.select %126, %103#1, %s5_13 : !b, !d
    %128 = stablehlo.compare EQ, %s5_1, %42, UNSIGNED : (!w, !w) -> !b
    %129 = stablehlo.select %128, %103#1, %s5_14 : !b, !d
    %130 = stablehlo.compare EQ, %s5_1, %45, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %103#1, %s5_15 : !b, !d
    %132 = stablehlo.compare EQ, %s5_1, %48, UNSIGNED : (!w, !w) -> !b
    %133 = stablehlo.select %132, %103#1, %s5_16 : !b, !d
    %134 = stablehlo.compare EQ, %s5_1, %51, UNSIGNED : (!w, !w) -> !b
    %135 = stablehlo.select %134, %103#1, %s5_17 : !b, !d
    %136 = stablehlo.compare EQ, %s5_1, %54, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %103#1, %s5_18 : !b, !d
    %138 = stablehlo.compare EQ, %s5_1, %57, UNSIGNED : (!w, !w) -> !b
    %139 = stablehlo.select %138, %103#1, %s5_19 : !b, !d
    %140 = stablehlo.compare EQ, %s5_1, %60, UNSIGNED : (!w, !w) -> !b
    %141 = stablehlo.select %140, %103#1, %s5_20 : !b, !d
    %142 = stablehlo.compare EQ, %s5_1, %63, UNSIGNED : (!w, !w) -> !b
    %143 = stablehlo.select %142, %103#1, %s5_21 : !b, !d
    %144 = stablehlo.compare EQ, %s5_1, %66, UNSIGNED : (!w, !w) -> !b
    %145 = stablehlo.select %144, %103#1, %s5_22 : !b, !d
    %146 = stablehlo.compare EQ, %s5_1, %69, UNSIGNED : (!w, !w) -> !b
    %147 = stablehlo.select %146, %103#1, %s5_23 : !b, !d
    %148 = stablehlo.compare EQ, %s5_1, %72, UNSIGNED : (!w, !w) -> !b
    %149 = stablehlo.select %148, %103#1, %s5_24 : !b, !d
    %150 = stablehlo.compare EQ, %s5_1, %75, UNSIGNED : (!w, !w) -> !b
    %151 = stablehlo.select %150, %103#1, %s5_25 : !b, !d
    %152 = stablehlo.compare EQ, %s5_1, %78, UNSIGNED : (!w, !w) -> !b
    %153 = stablehlo.select %152, %103#1, %s5_26 : !b, !d
    %154 = stablehlo.compare EQ, %s5_1, %81, UNSIGNED : (!w, !w) -> !b
    %155 = stablehlo.select %154, %103#1, %s5_27 : !b, !d
    %156 = stablehlo.compare EQ, %s5_1, %84, UNSIGNED : (!w, !w) -> !b
    %157 = stablehlo.select %156, %103#1, %s5_28 : !b, !d
    %158 = stablehlo.compare EQ, %s5_1, %87, UNSIGNED : (!w, !w) -> !b
    %159 = stablehlo.select %158, %103#1, %s5_29 : !b, !d
    %160 = stablehlo.compare EQ, %s5_1, %90, UNSIGNED : (!w, !w) -> !b
    %161 = stablehlo.select %160, %103#1, %s5_30 : !b, !d
    %162 = stablehlo.compare EQ, %s5_1, %93, UNSIGNED : (!w, !w) -> !b
    %163 = stablehlo.select %162, %103#1, %s5_31 : !b, !d
    %164 = stablehlo.compare EQ, %s5_1, %96, UNSIGNED : (!w, !w) -> !b
    %165 = stablehlo.select %164, %103#1, %s5_32 : !b, !d
    %166 = stablehlo.compare EQ, %s5_1, %99, UNSIGNED : (!w, !w) -> !b
    %167 = stablehlo.select %166, %103#1, %s5_33 : !b, !d
    %168 = stablehlo.add %s5_0, %2 : tensor<i32>
    %169 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %168, %169, %105, %107, %109, %111, %113, %115, %117, %119, %121, %123, %125, %127, %129, %131, %133, %135, %137, %139, %141, %143, %145, %147, %149, %151, %153, %155, %157, %159, %161, %163, %165, %167, %103#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#34, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8, %5#9, %5#10, %5#11, %5#12, %5#13, %5#14, %5#15, %5#16, %5#17, %5#18, %5#19, %5#20, %5#21, %5#22, %5#23, %5#24, %5#25, %5#26, %5#27, %5#28, %5#29, %5#30, %5#31, %5#32, %5#33 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_pow_tie(%arg0: !d, %arg1: !w, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !w {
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

func.func private @asif_m64_pow_near_0(%arg0: !d, %arg1: !d, %arg2: !d) -> (!b, !d) {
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

func.func private @as_if_pow_cr_0(%arg0: !d, %arg1: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.and %arg1, %0 : !d
  %3 = stablehlo.constant dense<0> : !d
  %4 = stablehlo.compare EQ, %2, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.or %4, %6 : !b
  %8 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!d, !d) -> !b
  %10 = stablehlo.compare LT, %8, %2, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft_add(%arg0, %arg1) : (!d, !d) -> !d
  %13 = func.call @asif_m64_parity64(%2) : (!d) -> !w
  %14 = stablehlo.constant dense<1> : !w
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.constant dense<0x8000000000000000> : !d
  %17 = stablehlo.and %arg0, %16 : !d
  %18 = stablehlo.select %15, %17, %3 : !b, !d
  %19 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!d, !d) -> !b
  %20 = stablehlo.constant dense<0> : !w
  %21 = stablehlo.compare NE, %13, %20, UNSIGNED : (!w, !w) -> !b
  %22 = stablehlo.and %19, %21 : !b
  %23 = stablehlo.or %18, %5 : !d
  %24 = stablehlo.compare EQ, %1, %3, UNSIGNED : (!d, !d) -> !b
  %25 = stablehlo.compare EQ, %1, %8, UNSIGNED : (!d, !d) -> !b
  %26 = stablehlo.or %24, %25 : !b
  %27 = stablehlo.constant dense<0x43f0000000000000> : !d
  %28 = stablehlo.compare LE, %27, %2, UNSIGNED : (!d, !d) -> !b
  %29 = stablehlo.or %26, %28 : !b
  %30 = stablehlo.compare LT, %5, %1, UNSIGNED : (!d, !d) -> !b
  %31 = stablehlo.select %30, %14, %20 : !b, !w
  %32 = stablehlo.bitcast_convert %31 : (!w) -> !s
  %33 = stablehlo.convert %32 : (!s) -> !l
  %34 = stablehlo.bitcast_convert %33 : (!l) -> !d
  %35 = stablehlo.constant dense<63> : !d
  %36 = stablehlo.shift_right_logical %arg1, %35 : !d
  %37 = stablehlo.xor %34, %36 : !d
  %38 = stablehlo.compare NE, %37, %3, UNSIGNED : (!d, !d) -> !b
  %39 = stablehlo.select %38, %8, %3 : !b, !d
  %40 = stablehlo.or %18, %39 : !d
  %41 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!d, !d) -> !b
  %42 = stablehlo.compare EQ, %13, %20, UNSIGNED : (!w, !w) -> !b
  %43 = stablehlo.and %41, %42 : !b
  %44 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %45 = func.call @soft_sub(%arg0, %arg0) : (!d, !d) -> !d
  %46 = func.call @soft_div(%44, %45) : (!d, !d) -> !d
  %47 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %48 = stablehlo.compare LT, %2, %47, UNSIGNED : (!d, !d) -> !b
  %49:2 = func.call @asif_m64_normalize(%1) : (!d) -> (!d, !d)
  %50:2 = func.call @asif_m64_pow_ln(%49#0, %49#1) : (!d, !d) -> (!d, !d)
  %51:2 = func.call @asif_m64_dd_mul_d(%50#0, %50#1, %arg1) : (!d, !d, !d) -> (!d, !d)
  %52 = stablehlo.constant dense<0x40862e6666666666> : !d
  %53 = func.call @soft_lt(%52, %51#0) : (!d, !d) -> !b
  %54 = stablehlo.or %18, %8 : !d
  %55 = stablehlo.constant dense<0x408749999999999a> : !d
  %56 = stablehlo.xor %55, %16 : !d
  %57 = func.call @soft_lt(%51#0, %56) : (!d, !d) -> !b
  %58:2 = func.call @asif_m64_pow_exp(%51#0, %51#1) : (!d, !d) -> (!d, !w)
  %59 = stablehlo.compare NE, %58#1, %20, UNSIGNED : (!w, !w) -> !b
  %60 = stablehlo.or %18, %58#0 : !d
  %61:2 = func.call @asif_m64_pow_near_0(%58#0, %1, %arg1) : (!d, !d, !d) -> (!b, !d)
  %62 = stablehlo.or %18, %61#1 : !d
  %63 = stablehlo.constant dense<true> : !b
  %64 = stablehlo.constant dense<false> : !b
  %65 = stablehlo.select %61#0, %63, %64 : !b, !b
  %66 = stablehlo.select %59, %60, %62 : !b, !d
  %67 = stablehlo.select %59, %63, %65 : !b, !b
  %68 = stablehlo.select %57, %18, %66 : !b, !d
  %69 = stablehlo.select %57, %63, %67 : !b, !b
  %70 = stablehlo.select %53, %54, %68 : !b, !d
  %71 = stablehlo.select %53, %63, %69 : !b, !b
  %72 = stablehlo.select %48, %5, %70 : !b, !d
  %73 = stablehlo.select %48, %63, %71 : !b, !b
  %74 = stablehlo.select %43, %46, %72 : !b, !d
  %75 = stablehlo.select %43, %63, %73 : !b, !b
  %76 = stablehlo.select %29, %40, %74 : !b, !d
  %77 = stablehlo.select %29, %63, %75 : !b, !b
  %78 = stablehlo.select %22, %23, %76 : !b, !d
  %79 = stablehlo.select %22, %63, %77 : !b, !b
  %80 = stablehlo.select %11, %12, %78 : !b, !d
  %81 = stablehlo.select %11, %63, %79 : !b, !b
  %82 = stablehlo.select %7, %5, %80 : !b, !d
  %83 = stablehlo.select %7, %63, %81 : !b, !b
  return %83, %82 : !b, !d
}

func.func private @asif_m64_parity32(%arg0: !w) -> !w {
  %0 = stablehlo.constant dense<23> : !w
  %1 = stablehlo.shift_right_logical %arg0, %0 : !w
  %2 = stablehlo.constant dense<127> : !w
  %3 = stablehlo.compare LT, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.constant dense<150> : !w
  %6 = stablehlo.compare LT, %5, %1, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.constant dense<2> : !w
  %8 = stablehlo.constant dense<0x7fffff> : !w
  %9 = stablehlo.and %arg0, %8 : !w
  %10 = stablehlo.constant dense<0x800000> : !w
  %11 = stablehlo.or %9, %10 : !w
  %12 = stablehlo.subtract %5, %1 : !w
  %13 = stablehlo.constant dense<1> : !w
  %14 = stablehlo.shift_left %13, %12 : !w
  %15 = stablehlo.subtract %14, %13 : !w
  %16 = stablehlo.and %11, %15 : !w
  %17 = stablehlo.compare NE, %16, %4, UNSIGNED : (!w, !w) -> !b
  %18 = stablehlo.shift_right_logical %11, %12 : !w
  %19 = stablehlo.and %18, %13 : !w
  %20 = stablehlo.subtract %7, %19 : !w
  %21 = stablehlo.select %17, %4, %20 : !b, !w
  %22 = stablehlo.select %6, %7, %21 : !b, !w
  %23 = stablehlo.select %3, %4, %22 : !b, !w
  return %23 : !w
}

func.func private @soft32_sub(%arg0: !w, %arg1: !w) -> !w {
  %0 = stablehlo.constant dense<0x80000000> : !w
  %1 = stablehlo.xor %arg1, %0 : !w
  %2 = func.call @soft32_add(%arg0, %1) : (!w, !w) -> !w
  return %2 : !w
}

func.func private @asif_m64_widen32(%arg0: !w) -> !d {
  %0 = stablehlo.convert %arg0 : (!w) -> !d
  %1 = stablehlo.constant dense<0x800000> : !d
  %2 = stablehlo.compare LE, %1, %0, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<29> : !d
  %4 = stablehlo.shift_left %0, %3 : !d
  %5 = stablehlo.constant dense<0x3800000000000000> : !d
  %6 = stablehlo.add %4, %5 : !d
  %7 = stablehlo.constant dense<1> : !d
  %8 = stablehlo.or %0, %7 : !d
  %9 = stablehlo.count_leading_zeros %8 : !d
  %10 = stablehlo.convert %9 : (!d) -> !w
  %11 = stablehlo.bitcast_convert %10 : (!w) -> !s
  %12 = stablehlo.convert %11 : (!s) -> !l
  %13 = stablehlo.bitcast_convert %12 : (!l) -> !d
  %14 = stablehlo.constant dense<936> : !d
  %15 = stablehlo.subtract %14, %13 : !d
  %16 = stablehlo.constant dense<52> : !d
  %17 = stablehlo.shift_left %15, %16 : !d
  %18 = stablehlo.constant dense<11> : !d
  %19 = stablehlo.subtract %13, %18 : !d
  %20 = stablehlo.shift_left %0, %19 : !d
  %21 = stablehlo.add %17, %20 : !d
  %22 = stablehlo.select %2, %6, %21 : !b, !d
  return %22 : !d
}

func.func private @asif_m64_exp_near(%arg0: !d) -> !d {
  %0 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %1 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %2 = func.call @soft_rint(%1) : (!d) -> !d
  %3 = stablehlo.constant dense<0x3f762e42fefa39ef> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%2, %5, %arg0) : (!d, !d, !d) -> !d
  %7 = func.call @soft_to_i32(%2) : (!d) -> !w
  %8 = stablehlo.constant dense<0> : !d
  %9 = stablehlo.constant dense<127> : !w
  %10 = stablehlo.and %7, %9 : !w
  %11:2 = func.call @asif_m64_exp_core(%6, %8, %10) : (!d, !d, !w) -> (!d, !d)
  %12 = func.call @soft_add(%11#0, %11#1) : (!d, !d) -> !d
  %13 = stablehlo.bitcast_convert %7 : (!w) -> !s
  %14 = stablehlo.constant dense<7> : !s
  %15 = stablehlo.shift_right_arithmetic %13, %14 : !s
  %16 = stablehlo.bitcast_convert %15 : (!s) -> !w
  %17 = stablehlo.constant dense<1023> : !w
  %18 = stablehlo.add %16, %17 : !w
  %19 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %20 = stablehlo.convert %19 : (!s) -> !l
  %21 = stablehlo.bitcast_convert %20 : (!l) -> !d
  %22 = stablehlo.constant dense<52> : !d
  %23 = stablehlo.shift_left %21, %22 : !d
  %24 = func.call @soft_mul(%12, %23) : (!d, !d) -> !d
  return %24 : !d
}

func.func private @asif_m64_split32(%arg0: !w) -> (!d, !w) {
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

func.func private @asif_m64_mul_limb_8(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<8> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:11 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %arg7, %s5_10 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %s5_9, %26 : !b, !d
    %30:2 = func.call @u64_mul_wide(%29, %arg8) : (!d, !d) -> (!d, !d)
    %31:2 = func.call @u128_add(%30#0, %30#1, %0, %s5_10) : (!d, !d, !d, !d) -> (!d, !d)
    %32 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %33 = stablehlo.select %32, %31#1, %s5_2 : !b, !d
    %34 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %31#1, %s5_3 : !b, !d
    %36 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %37 = stablehlo.select %36, %31#1, %s5_4 : !b, !d
    %38 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %39 = stablehlo.select %38, %31#1, %s5_5 : !b, !d
    %40 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %31#1, %s5_6 : !b, !d
    %42 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %43 = stablehlo.select %42, %31#1, %s5_7 : !b, !d
    %44 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %45 = stablehlo.select %44, %31#1, %s5_8 : !b, !d
    %46 = stablehlo.compare EQ, %s5_1, %27, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %31#1, %s5_9 : !b, !d
    %48 = stablehlo.add %s5_0, %2 : tensor<i32>
    %49 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %48, %49, %33, %35, %37, %39, %41, %43, %45, %47, %31#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#10, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8, %5#9 : !d, !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_powf_tie(%arg0: !d, %arg1: !w, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !w {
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

func.func private @asif_m64_powf_near_0(%arg0: !w, %arg1: !w, %arg2: !w) -> (!b, !w) {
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

func.func private @as_if_powf_cr_0(%arg0: !w, %arg1: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.constant dense<0> : !w
  %4 = stablehlo.compare EQ, %2, %3, UNSIGNED : (!w, !w) -> !b
  %5 = stablehlo.constant dense<0x3f800000> : !w
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!w, !w) -> !b
  %7 = stablehlo.or %4, %6 : !b
  %8 = stablehlo.constant dense<0x7f800000> : !w
  %9 = stablehlo.compare LT, %8, %1, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.compare LT, %8, %2, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = func.call @soft32_add(%arg0, %arg1) : (!w, !w) -> !w
  %13 = func.call @asif_m64_parity32(%2) : (!w) -> !w
  %14 = stablehlo.constant dense<1> : !w
  %15 = stablehlo.compare EQ, %13, %14, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.constant dense<0x80000000> : !w
  %17 = stablehlo.and %arg0, %16 : !w
  %18 = stablehlo.select %15, %17, %3 : !b, !w
  %19 = stablehlo.compare EQ, %1, %5, UNSIGNED : (!w, !w) -> !b
  %20 = stablehlo.compare NE, %13, %3, UNSIGNED : (!w, !w) -> !b
  %21 = stablehlo.and %19, %20 : !b
  %22 = stablehlo.or %18, %5 : !w
  %23 = stablehlo.compare EQ, %1, %3, UNSIGNED : (!w, !w) -> !b
  %24 = stablehlo.compare EQ, %1, %8, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.or %23, %24 : !b
  %26 = stablehlo.compare EQ, %2, %8, UNSIGNED : (!w, !w) -> !b
  %27 = stablehlo.or %25, %26 : !b
  %28 = stablehlo.compare LT, %5, %1, UNSIGNED : (!w, !w) -> !b
  %29 = stablehlo.select %28, %14, %3 : !b, !w
  %30 = stablehlo.constant dense<31> : !w
  %31 = stablehlo.shift_right_logical %arg1, %30 : !w
  %32 = stablehlo.xor %29, %31 : !w
  %33 = stablehlo.compare NE, %32, %3, UNSIGNED : (!w, !w) -> !b
  %34 = stablehlo.select %33, %8, %3 : !b, !w
  %35 = stablehlo.or %18, %34 : !w
  %36 = stablehlo.compare NE, %arg0, %1, UNSIGNED : (!w, !w) -> !b
  %37 = stablehlo.compare EQ, %13, %3, UNSIGNED : (!w, !w) -> !b
  %38 = stablehlo.and %36, %37 : !b
  %39 = func.call @soft32_sub(%arg0, %arg0) : (!w, !w) -> !w
  %40 = func.call @soft32_sub(%arg0, %arg0) : (!w, !w) -> !w
  %41 = func.call @soft32_div(%39, %40) : (!w, !w) -> !w
  %42 = func.call @asif_m64_widen32(%1) : (!w) -> !d
  %43:2 = func.call @asif_m64_normalize(%42) : (!d) -> (!d, !d)
  %44:2 = func.call @asif_m64_ln(%43#0, %43#1) : (!d, !d) -> (!d, !d)
  %45 = func.call @soft_widen(%arg1) : (!w) -> !d
  %46 = func.call @soft_mul(%45, %44#0) : (!d, !d) -> !d
  %47 = stablehlo.constant dense<0x4056400000000000> : !d
  %48 = func.call @soft_lt(%47, %46) : (!d, !d) -> !b
  %49 = stablehlo.or %18, %8 : !w
  %50 = stablehlo.constant dense<0x405a000000000000> : !d
  %51 = stablehlo.constant dense<0x8000000000000000> : !d
  %52 = stablehlo.xor %50, %51 : !d
  %53 = func.call @soft_lt(%46, %52) : (!d, !d) -> !b
  %54 = func.call @asif_m64_exp_near(%46) : (!d) -> !d
  %55 = stablehlo.constant dense<0x3feffffffffff800> : !d
  %56 = func.call @soft_mul(%54, %55) : (!d, !d) -> !d
  %57 = func.call @soft_narrow(%56) : (!d) -> !w
  %58 = stablehlo.constant dense<0x3ff0000000000400> : !d
  %59 = func.call @soft_mul(%54, %58) : (!d, !d) -> !d
  %60 = func.call @soft_narrow(%59) : (!d) -> !w
  %61 = stablehlo.compare EQ, %57, %60, UNSIGNED : (!w, !w) -> !b
  %62 = stablehlo.or %18, %57 : !w
  %63:2 = func.call @asif_m64_powf_near_0(%57, %1, %arg1) : (!w, !w, !w) -> (!b, !w)
  %64 = stablehlo.or %18, %63#1 : !w
  %65 = stablehlo.constant dense<true> : !b
  %66 = stablehlo.constant dense<false> : !b
  %67 = stablehlo.select %63#0, %65, %66 : !b, !b
  %68 = stablehlo.select %61, %62, %64 : !b, !w
  %69 = stablehlo.select %61, %65, %67 : !b, !b
  %70 = stablehlo.select %53, %18, %68 : !b, !w
  %71 = stablehlo.select %53, %65, %69 : !b, !b
  %72 = stablehlo.select %48, %49, %70 : !b, !w
  %73 = stablehlo.select %48, %65, %71 : !b, !b
  %74 = stablehlo.select %38, %41, %72 : !b, !w
  %75 = stablehlo.select %38, %65, %73 : !b, !b
  %76 = stablehlo.select %27, %35, %74 : !b, !w
  %77 = stablehlo.select %27, %65, %75 : !b, !b
  %78 = stablehlo.select %21, %22, %76 : !b, !w
  %79 = stablehlo.select %21, %65, %77 : !b, !b
  %80 = stablehlo.select %11, %12, %78 : !b, !w
  %81 = stablehlo.select %11, %65, %79 : !b, !b
  %82 = stablehlo.select %7, %5, %80 : !b, !w
  %83 = stablehlo.select %7, %65, %81 : !b, !b
  return %83, %82 : !b, !w
}

func.func private @asif_m64_atan2_edge(%arg0: !w, %arg1: !w, %arg2: !w) -> !w {
  %0 = stablehlo.constant dense<0x7f800000> : !w
  %1 = stablehlo.compare EQ, %arg0, %0, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!w, !w) -> !b
  %3 = stablehlo.and %1, %2 : !b
  %4 = stablehlo.constant dense<0> : !w
  %5 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.constant dense<0x4016cbe4> : !w
  %7 = stablehlo.constant dense<0x3f490fdb> : !w
  %8 = stablehlo.select %5, %6, %7 : !b, !w
  %9 = stablehlo.compare EQ, %arg0, %4, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.compare EQ, %arg1, %0, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.or %9, %10 : !b
  %12 = stablehlo.compare NE, %arg2, %4, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.constant dense<0x40490fdb> : !w
  %14 = stablehlo.select %12, %13, %4 : !b, !w
  %15 = stablehlo.constant dense<0x3fc90fdb> : !w
  %16 = stablehlo.select %11, %14, %15 : !b, !w
  %17 = stablehlo.select %3, %8, %16 : !b, !w
  return %17 : !w
}

func.func private @soft_of_u32(%arg0: !w) -> !d {
  %0 = stablehlo.convert %arg0 : (!w) -> !d
  %1 = stablehlo.constant dense<0> : !d
  %2 = func.call @soft_integer(%0, %1) : (!d, !d) -> !d
  return %2 : !d
}

func.func private @asif_m64_atan_series(%arg0: !d) -> !d {
  %0 = func.call @soft_mul(%arg0, %arg0) : (!d, !d) -> !d
  %1 = func.call @soft_mul(%0, %0) : (!d, !d) -> !d
  %2 = stablehlo.constant dense<0x3fc999999999999a> : !d
  %3 = stablehlo.constant dense<0x3fd5555555555555> : !d
  %4 = stablehlo.constant dense<0x8000000000000000> : !d
  %5 = stablehlo.xor %3, %4 : !d
  %6 = func.call @soft_fma(%0, %2, %5) : (!d, !d, !d) -> !d
  %7 = stablehlo.constant dense<0x3fbc71c71c71c71c> : !d
  %8 = stablehlo.constant dense<0x3fc2492492492492> : !d
  %9 = stablehlo.xor %8, %4 : !d
  %10 = func.call @soft_fma(%0, %7, %9) : (!d, !d, !d) -> !d
  %11 = stablehlo.constant dense<0x3fb3b13b13b13b14> : !d
  %12 = stablehlo.constant dense<0x3fb745d1745d1746> : !d
  %13 = stablehlo.xor %12, %4 : !d
  %14 = func.call @soft_fma(%0, %11, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x3fb1111111111111> : !d
  %16 = stablehlo.xor %15, %4 : !d
  %17 = func.call @soft_fma(%1, %16, %14) : (!d, !d, !d) -> !d
  %18 = func.call @soft_fma(%1, %17, %10) : (!d, !d, !d) -> !d
  %19 = func.call @soft_fma(%1, %18, %6) : (!d, !d, !d) -> !d
  %20 = func.call @soft_mul(%arg0, %0) : (!d, !d) -> !d
  %21 = func.call @soft_fma(%20, %19, %arg0) : (!d, !d, !d) -> !d
  return %21 : !d
}

func.func private @asif_m64_atan2_fast(%arg0: !d, %arg1: !d, %arg2: !w) -> !d {
  %0 = func.call @soft_lt(%arg1, %arg0) : (!d, !d) -> !b
  %1 = stablehlo.convert %0 : (!b) -> !w
  %2 = stablehlo.constant dense<0> : !w
  %3 = stablehlo.compare NE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %4 = stablehlo.select %3, %arg1, %arg0 : !b, !d
  %5 = stablehlo.compare NE, %1, %2, UNSIGNED : (!w, !w) -> !b
  %6 = stablehlo.select %5, %arg0, %arg1 : !b, !d
  %7 = stablehlo.constant dense<0x4020000000000000> : !d
  %8 = func.call @soft_mul(%7, %4) : (!d, !d) -> !d
  %9 = func.call @soft_lt(%6, %8) : (!d, !d) -> !b
  %10 = stablehlo.convert %9 : (!b) -> !w
  %11 = stablehlo.constant dense<0x4008000000000000> : !d
  %12 = func.call @soft_mul(%11, %6) : (!d, !d) -> !d
  %13 = func.call @soft_lt(%12, %8) : (!d, !d) -> !b
  %14 = stablehlo.convert %13 : (!b) -> !w
  %15 = stablehlo.add %10, %14 : !w
  %16 = stablehlo.constant dense<0x4014000000000000> : !d
  %17 = func.call @soft_mul(%16, %6) : (!d, !d) -> !d
  %18 = func.call @soft_lt(%17, %8) : (!d, !d) -> !b
  %19 = stablehlo.convert %18 : (!b) -> !w
  %20 = stablehlo.add %15, %19 : !w
  %21 = stablehlo.constant dense<0x401c000000000000> : !d
  %22 = func.call @soft_mul(%21, %6) : (!d, !d) -> !d
  %23 = func.call @soft_lt(%22, %8) : (!d, !d) -> !b
  %24 = stablehlo.convert %23 : (!b) -> !w
  %25 = stablehlo.add %20, %24 : !w
  %26 = func.call @soft_of_u32(%25) : (!w) -> !d
  %27 = stablehlo.constant dense<0x4010000000000000> : !d
  %28 = func.call @soft_mul(%27, %4) : (!d, !d) -> !d
  %29 = func.call @soft_mul(%26, %6) : (!d, !d) -> !d
  %30 = stablehlo.compare EQ, %1, %arg2, UNSIGNED : (!w, !w) -> !b
  %31 = func.call @soft_sub(%28, %29) : (!d, !d) -> !d
  %32 = func.call @soft_sub(%29, %28) : (!d, !d) -> !d
  %33 = stablehlo.select %30, %31, %32 : !b, !d
  %34 = func.call @soft_mul(%27, %6) : (!d, !d) -> !d
  %35 = func.call @soft_mul(%26, %4) : (!d, !d) -> !d
  %36 = func.call @soft_add(%34, %35) : (!d, !d) -> !d
  %37 = func.call @soft_div(%33, %36) : (!d, !d) -> !d
  %38 = stablehlo.constant dense<5> : !w
  %39 = stablehlo.constant dense<2> : !w
  %40 = stablehlo.multiply %39, %1 : !w
  %41 = stablehlo.add %40, %arg2 : !w
  %42 = stablehlo.multiply %38, %41 : !w
  %43 = stablehlo.add %42, %25 : !w
  %44 = stablehlo.constant dense<[0, 0x3fcf5b75f92c80dd, 0x3fddac670561bb4f, 0x3fe4978fa3269ee1, 0x3fe921fb54442d18, 0x400921fb54442d18, 0x40072c43f4b1650a, 0x40056c6e7397f5ae, 0x4003fc176b7a8560, 0x4002d97c7f3321d2, 0x3ff921fb54442d18, 0x3ff5368c951e9cfd, 0x3ff1b6e192ebbe44, 0x3fedac670561bb4f, 0x3fe921fb54442d18, 0x3ff921fb54442d18, 0x3ffd0d6a1369bd34, 0x4000468a8ace4df6, 0x4001b6e192ebbe44, 0x4002d97c7f3321d2]> : tensor<20xui64>
  %45 = stablehlo.reshape %43 : (!w) -> !w1
  %46 = "stablehlo.gather"(%44, %45) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<20xui64>, !w1) -> !d
  %47 = stablehlo.constant dense<20> : !w
  %48 = stablehlo.compare LT, %43, %47, UNSIGNED : (!w, !w) -> !b
  %49 = stablehlo.constant dense<0> : !d
  %50 = stablehlo.select %48, %46, %49 : !b, !d
  %51 = func.call @asif_m64_atan_series(%37) : (!d) -> !d
  %52 = func.call @soft_add(%50, %51) : (!d, !d) -> !d
  return %52 : !d
}

func.func private @asif_m64_atan2_slow_0(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x40490fdb> : !w
  %1 = stablehlo.compare LE, %0, %arg3, UNSIGNED : (!w, !w) -> !b
  %2 = stablehlo.constant dense<true> : !b
  %3 = stablehlo.constant dense<false> : !b
  %4 = stablehlo.select %1, %2, %3 : !b, !b
  return %4, %arg3 : !b, !w
}

func.func private @as_if_atan2f_cr_0(%arg0: !w, %arg1: !w) -> (!b, !w) {
  %0 = stablehlo.constant dense<0x7fffffff> : !w
  %1 = stablehlo.and %arg0, %0 : !w
  %2 = stablehlo.and %arg1, %0 : !w
  %3 = stablehlo.constant dense<0x80000000> : !w
  %4 = stablehlo.and %arg0, %3 : !w
  %5 = stablehlo.constant dense<31> : !w
  %6 = stablehlo.shift_right_logical %arg1, %5 : !w
  %7 = stablehlo.constant dense<0x7f7fffff> : !w
  %8 = stablehlo.constant dense<1> : !w
  %9 = stablehlo.subtract %1, %8 : !w
  %10 = stablehlo.compare LE, %7, %9, UNSIGNED : (!w, !w) -> !b
  %11 = stablehlo.subtract %2, %8 : !w
  %12 = stablehlo.compare LE, %7, %11, UNSIGNED : (!w, !w) -> !b
  %13 = stablehlo.or %10, %12 : !b
  %14 = stablehlo.constant dense<0x7f800000> : !w
  %15 = stablehlo.compare LT, %14, %1, UNSIGNED : (!w, !w) -> !b
  %16 = stablehlo.compare LT, %14, %2, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.or %15, %16 : !b
  %18 = stablehlo.constant dense<0x7fc00000> : !w
  %19 = func.call @asif_m64_atan2_edge(%1, %2, %6) : (!w, !w, !w) -> !w
  %20 = stablehlo.or %19, %4 : !w
  %21 = stablehlo.select %17, %18, %20 : !b, !w
  %22 = func.call @soft_widen(%1) : (!w) -> !d
  %23 = func.call @soft_widen(%2) : (!w) -> !d
  %24 = func.call @asif_m64_atan2_fast(%22, %23, %6) : (!d, !d, !w) -> !d
  %25 = stablehlo.constant dense<0x3feffffffffffff0> : !d
  %26 = func.call @soft_mul(%24, %25) : (!d, !d) -> !d
  %27 = func.call @soft_narrow(%26) : (!d) -> !w
  %28 = stablehlo.constant dense<0x3ff0000000000008> : !d
  %29 = func.call @soft_mul(%24, %28) : (!d, !d) -> !d
  %30 = func.call @soft_narrow(%29) : (!d) -> !w
  %31 = stablehlo.compare EQ, %27, %30, UNSIGNED : (!w, !w) -> !b
  %32 = stablehlo.or %27, %4 : !w
  %33 = stablehlo.constant dense<0x3e60000000000000> : !d
  %34 = func.call @soft_lt(%24, %33) : (!d, !d) -> !b
  %35 = func.call @soft_div(%22, %23) : (!d, !d) -> !d
  %36 = stablehlo.constant dense<1> : !d
  %37 = stablehlo.subtract %35, %36 : !d
  %38 = func.call @soft_narrow(%37) : (!d) -> !w
  %39 = stablehlo.or %38, %4 : !w
  %40:2 = func.call @asif_m64_atan2_slow_0(%22, %23, %6, %27) : (!d, !d, !w, !w) -> (!b, !w)
  %41 = stablehlo.or %40#1, %4 : !w
  %42 = stablehlo.constant dense<true> : !b
  %43 = stablehlo.constant dense<false> : !b
  %44 = stablehlo.select %40#0, %42, %43 : !b, !b
  %45 = stablehlo.select %34, %39, %41 : !b, !w
  %46 = stablehlo.select %34, %42, %44 : !b, !b
  %47 = stablehlo.select %31, %32, %45 : !b, !w
  %48 = stablehlo.select %31, %42, %46 : !b, !b
  %49 = stablehlo.select %13, %21, %47 : !b, !w
  %50 = stablehlo.select %13, %42, %48 : !b, !b
  return %50, %49 : !b, !w
}

func.func private @asif_m64_ln_ratio_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<5> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:9 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<32> : !d
    %7 = stablehlo.subtract %arg7, %6 : !d
    %8 = stablehlo.convert %s4_1 : (!w) -> !d
    %9 = stablehlo.constant dense<5> : !d
    %10 = stablehlo.multiply %7, %9 : !d
    %11 = stablehlo.add %10, %8 : !d
    %12 = stablehlo.constant dense<[0, 0, 0, 0, 0, 0x8a38a3ffec979e9d, 0xdf6c758fe3673dcd, 0xaefae14cddf35ad1, 0x3e3f04f1ef229fae, 0x7e0a6c39e0cc013, 0x6172da6bde861006, 0x71851f0a96f69849, 0xd3474d3375b52596, 0xbe64b8b775997898, 0xf85186008b15330, 0x284ac3feba4a6521, 0x812f38a034b59afd, 0x50c1ef65087fdf23, 0xe499b9ed19b640ce, 0x16f0d28ae56b4b9b, 0x9e05a342cfca2ad7, 0xdd0897c1ff917c95, 0xb94ebc4017f6f957, 0xea87ffe1fe9e155d, 0x1e27076e2af2e5e9, 0xbdef2e4cc81786ff, 0x3603f226de50d341, 0xfbc9070f7e29fbad, 0xbb8e203edf4d109, 0x252aa5f03fea4698, 0xedbafdfd023311f9, 0xc0acfed6d928291d, 0xd55c7355fdf3e631, 0xe7c4140e424775fc, 0x2bfe60e14f27a790, 0x9ba61844978b7d19, 0x13daa19ed7f0a39d, 0xa0bed3cf71766947, 0x8260ea71712cec4c, 0x32a4b539e8ad68ec, 0xa192a8fd7cdd3baa, 0x70f133f564bfc746, 0xc765ea7411adc1b1, 0x4bb03de5ff734495, 0x391fef8f35344358, 0xe9c83e0f6589e221, 0x165f74d56916ddaa, 0x40584455b22c817b, 0xaa8cd86f29a59412, 0x3f7230dabc7c551a, 0x499727b2dc48152f, 0xc3c8dc3995940f17, 0x67d04a43c19f534, 0x731f55c41b8b823f, 0x459d72aeae98380e, 0xf5fc616e20cd5936, 0x4cf267553164478e, 0x77ad6fb226f15213, 0xb3246a14206cf37b, 0x4ba38aeb8474c270, 0xaf120d6ebba85f7d, 0xb5eeb55ca973fc98, 0x72cd24c00b44393c, 0x2decdeccf1cd1057, 0x51862f08717b09f4, 0x3f984c404ca76681, 0x4df9cbb7645143dc, 0x80b4a6b429a4bb09, 0x36383dc7fe1159f3, 0x5746f6fd60272942, 0x505d2dc14ac65d2a, 0xbc92784d23446f02, 0xdde10dcea59757bb, 0x89314feb4fbde5aa, 0x5ce75fdaef401a73, 0x2fbbd96820267cbf, 0x501f739cc6f53831, 0xc63281b40515a31f, 0x9c620440f055b3ff, 0x6268ce1b05096ad6, 0xc2df0cb19edaebb7, 0xb38ad78ec59e3b60, 0x7d20ffb34547d7c2, 0xda35d9bd01488606, 0x67cc8fb2fe612fca, 0xf528ac22e8c5ff87, 0xaa8920b12b96a198, 0x53ab4d08603cf111, 0xfbb6aba63878ef20, 0x6d13ddef323d8a32, 0x432551faf9ba7754, 0xe1e267eac97f8e8d, 0x8ecbd4e8235b8362, 0x97607bcbfee6892b, 0x723fdf1e6a6886b0, 0x2451e71d7d60fbbe, 0x250ff6995c94d3aa, 0x50684ce6bafcfd59, 0x989a927476e1fe9f, 0x7751a813071282fb, 0xc07f81b3669c3df9, 0xea5ce16b9dfd6268, 0x649117429ec747b1, 0x720ec44c73d75cf5, 0x7c4a3d7ebc1bb2cd, 0xba664483605037f, 0xa25591cfd7258b51, 0x4b8b8c4c34ebb89e, 0xe34aebf73ffe346e, 0x812a952d2e87f634, 0x60e4aff46ea5168f, 0x90936f50c52fb7f6, 0x366fbbf35d3ed11a, 0xc4bdd99effe69b64, 0x85f39721295415b4, 0x50a4b66c38859b27, 0x26dfe9520e33c3df, 0x3a330f341cf1faee, 0x799d1cb2f14054ed, 0x8aa61e97a6af4d4c, 0x6e709121ab58d60f, 0x9a4b1c065ba0cde2, 0xca4f4817696ad39f, 0x62cd2f9f1e35f2e7, 0x8f42faf3820681ef, 0xb09a0aaea10dfdb1, 0x7437d6659ec6647e, 0x527d7309433bbdf4, 0xc1f9edcb438ffc03, 0x93caf0944d88d75b, 0xd3bc93b7e748ff9a, 0x4042089c636df445, 0xb7013338119ba91, 0xac850fab36cdee18, 0x983eb99a7885f0fd, 0xbc176f0ab57fe9db, 0x41e7a8452170e2c2, 0x1717c9e700413260, 0x221301b6f8c38f62, 0x9c9f069ab150cd4e, 0x6471b5af1bb82762, 0x247c0b842a5e02a7, 0x4486ea2756f59974, 0x25e617a300bbca9c, 0xa0ec7f4233957323, 0x23bd3235db555408, 0x5bf1a66c84ebc206, 0x6f7191d8af47e744, 0x3dfa3d3761b6316e, 0xa527c2ed81f5d811, 0xca138ee03e381ca3, 0xa388b63329d4eb53, 0xd0920f6a4c39b31e, 0xbe4578ad97aea7be, 0xa9516932de2d5773, 0xc7634647b2300e7, 0x7753b3c85b324a78, 0x839e04578161ccf7, 0x4d552f811cd40845, 0xad6a0261acf967d9, 0xe7b876206debac98, 0x8a0d175b8baafa2b, 0x40f343267298b62d, 0xc9e3b39803f2f6af, 0xb17217f7d1cf79ab]> : tensor<165xui64>
    %13 = stablehlo.reshape %11 : (!d) -> !d1
    %14 = "stablehlo.gather"(%12, %13) <{dimension_numbers = #row, slice_sizes = array<i64: 1>}> : (tensor<165xui64>, !d1) -> !d
    %15 = stablehlo.constant dense<33> : !d
    %16 = stablehlo.compare LT, %7, %15, UNSIGNED : (!d, !d) -> !b
    %17 = stablehlo.compare LT, %8, %9, UNSIGNED : (!d, !d) -> !b
    %18 = stablehlo.and %16, %17 : !b
    %19 = stablehlo.constant dense<0> : !d
    %20 = stablehlo.select %18, %14, %19 : !b, !d
    %21 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %22 = stablehlo.select %21, %20, %s4_2 : !b, !d
    %23 = stablehlo.constant dense<1> : !w
    %24 = stablehlo.compare EQ, %s4_1, %23, UNSIGNED : (!w, !w) -> !b
    %25 = stablehlo.select %24, %20, %s4_3 : !b, !d
    %26 = stablehlo.constant dense<2> : !w
    %27 = stablehlo.compare EQ, %s4_1, %26, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %20, %s4_4 : !b, !d
    %29 = stablehlo.constant dense<3> : !w
    %30 = stablehlo.compare EQ, %s4_1, %29, UNSIGNED : (!w, !w) -> !b
    %31 = stablehlo.select %30, %20, %s4_5 : !b, !d
    %32 = stablehlo.constant dense<4> : !w
    %33 = stablehlo.compare EQ, %s4_1, %32, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %20, %s4_6 : !b, !d
    %35 = stablehlo.constant dense<5> : !w
    %36 = stablehlo.compare EQ, %s4_1, %35, UNSIGNED : (!w, !w) -> !b
    %37 = stablehlo.select %36, %20, %s4_7 : !b, !d
    %38 = stablehlo.constant dense<6> : !w
    %39 = stablehlo.compare EQ, %s4_1, %38, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %20, %s4_8 : !b, !d
    %41 = stablehlo.add %s4_0, %1 : tensor<i32>
    %42 = stablehlo.add %s4_1, %23 : !w
    stablehlo.return %41, %42, %22, %25, %28, %31, %34, %37, %40 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %4#8 : !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_div_limb_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.or %0, %0 : !d
  %2 = stablehlo.or %0, %arg6 : !d
  %3:3 = func.call @u128_divide(%1, %2, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %4:3 = func.call @u128_divide(%1, %2, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %5 = stablehlo.or %4#2, %0 : !d
  %6 = stablehlo.or %0, %arg5 : !d
  %7:3 = func.call @u128_divide(%5, %6, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %8:3 = func.call @u128_divide(%5, %6, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %9 = stablehlo.or %8#2, %0 : !d
  %10 = stablehlo.or %0, %arg4 : !d
  %11:3 = func.call @u128_divide(%9, %10, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %12:3 = func.call @u128_divide(%9, %10, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %13 = stablehlo.or %12#2, %0 : !d
  %14 = stablehlo.or %0, %arg3 : !d
  %15:3 = func.call @u128_divide(%13, %14, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %16:3 = func.call @u128_divide(%13, %14, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %17 = stablehlo.or %16#2, %0 : !d
  %18 = stablehlo.or %0, %arg2 : !d
  %19:3 = func.call @u128_divide(%17, %18, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %20:3 = func.call @u128_divide(%17, %18, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %21 = stablehlo.or %20#2, %0 : !d
  %22 = stablehlo.or %0, %arg1 : !d
  %23:3 = func.call @u128_divide(%21, %22, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %24:3 = func.call @u128_divide(%21, %22, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %25 = stablehlo.or %24#2, %0 : !d
  %26 = stablehlo.or %0, %arg0 : !d
  %27:3 = func.call @u128_divide(%25, %26, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  %28:3 = func.call @u128_divide(%25, %26, %arg7) : (!d, !d, !d) -> (!d, !d, !d)
  return %28#2, %27#1, %23#1, %19#1, %15#1, %11#1, %7#1, %3#1 : !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_mul_limb_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27:2 = func.call @u64_mul_wide(%26, %arg7) : (!d, !d) -> (!d, !d)
    %28:2 = func.call @u128_add(%27#0, %27#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %29 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %28#1, %s5_2 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %28#1, %s5_3 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %28#1, %s5_4 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %28#1, %s5_5 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %28#1, %s5_6 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %28#1, %s5_7 : !b, !d
    %41 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %42 = stablehlo.select %41, %28#1, %s5_8 : !b, !d
    %43 = stablehlo.add %s5_0, %2 : tensor<i32>
    %44 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %43, %44, %30, %32, %34, %36, %38, %40, %42, %28#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_copy_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<7> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:9 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<0> : !d
    %7 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %arg7, %6 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %arg8, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %arg9, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %arg10, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %arg11, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %arg12, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %arg13, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %26, %s4_2 : !b, !d
    %29 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %26, %s4_3 : !b, !d
    %31 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %26, %s4_4 : !b, !d
    %33 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %26, %s4_5 : !b, !d
    %35 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %26, %s4_6 : !b, !d
    %37 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %26, %s4_7 : !b, !d
    %39 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %26, %s4_8 : !b, !d
    %41 = stablehlo.add %s4_0, %1 : tensor<i32>
    %42 = stablehlo.add %s4_1, %9 : !w
    stablehlo.return %41, %42, %28, %30, %32, %34, %36, %38, %40 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %4#8 : !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_add_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %arg7, %0 : !b, !d
    %29 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %arg8, %28 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %arg9, %30 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %arg10, %32 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %arg11, %34 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %arg12, %36 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %arg13, %38 : !b, !d
    %41:2 = func.call @u128_add(%0, %26, %0, %40) : (!d, !d, !d, !d) -> (!d, !d)
    %42:2 = func.call @u128_add(%41#0, %41#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %43 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %42#1, %s5_2 : !b, !d
    %45 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %46 = stablehlo.select %45, %42#1, %s5_3 : !b, !d
    %47 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.select %47, %42#1, %s5_4 : !b, !d
    %49 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %42#1, %s5_5 : !b, !d
    %51 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %42#1, %s5_6 : !b, !d
    %53 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %42#1, %s5_7 : !b, !d
    %55 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %42#1, %s5_8 : !b, !d
    %57 = stablehlo.add %s5_0, %2 : tensor<i32>
    %58 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %57, %58, %44, %46, %48, %50, %52, %54, %56, %42#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_mul_5(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : tensor<i32>
  %1 = stablehlo.constant dense<1> : tensor<i32>
  %2 = stablehlo.constant dense<10> : tensor<i32>
  %3 = stablehlo.constant dense<0> : !w
  %4:12 = stablehlo.while(%s4_0 = %0, %s4_1 = %3, %s4_2 = %arg0, %s4_3 = %arg1, %s4_4 = %arg2, %s4_5 = %arg3, %s4_6 = %arg4, %s4_7 = %arg5, %s4_8 = %arg6, %s4_9 = %arg7, %s4_10 = %arg8, %s4_11 = %arg9) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %5 = stablehlo.compare LT, %s4_0, %2, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %5 : tensor<i1>
  } do {
    %6 = stablehlo.constant dense<0> : !d
    %7 = stablehlo.compare EQ, %s4_1, %3, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %6, %s4_2 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s4_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %6, %s4_3 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s4_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %6, %s4_4 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s4_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %6, %s4_5 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s4_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %6, %s4_6 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s4_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %6, %s4_7 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s4_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %6, %s4_8 : !b, !d
    %27 = stablehlo.constant dense<7> : !w
    %28 = stablehlo.compare EQ, %s4_1, %27, UNSIGNED : (!w, !w) -> !b
    %29 = stablehlo.select %28, %6, %s4_9 : !b, !d
    %30 = stablehlo.constant dense<8> : !w
    %31 = stablehlo.compare EQ, %s4_1, %30, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %6, %s4_10 : !b, !d
    %33 = stablehlo.constant dense<9> : !w
    %34 = stablehlo.compare EQ, %s4_1, %33, UNSIGNED : (!w, !w) -> !b
    %35 = stablehlo.select %34, %6, %s4_11 : !b, !d
    %36 = stablehlo.add %s4_0, %1 : tensor<i32>
    %37 = stablehlo.add %s4_1, %9 : !w
    stablehlo.return %36, %37, %8, %11, %14, %17, %20, %23, %26, %29, %32, %35 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  %38 = stablehlo.constant dense<5> : tensor<i32>
  %39:12 = stablehlo.while(%s39_0 = %0, %s39_1 = %3, %s39_2 = %4#2, %s39_3 = %4#3, %s39_4 = %4#4, %s39_5 = %4#5, %s39_6 = %4#6, %s39_7 = %4#7, %s39_8 = %4#8, %s39_9 = %4#9, %s39_10 = %4#10, %s39_11 = %4#11) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %40 = stablehlo.compare LT, %s39_0, %38, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %40 : tensor<i1>
  } do {
    %41 = stablehlo.constant dense<0> : !d
    %42:13 = stablehlo.while(%s42_0 = %0, %s42_1 = %3, %s42_2 = %s39_2, %s42_3 = %s39_3, %s42_4 = %s39_4, %s42_5 = %s39_5, %s42_6 = %s39_6, %s42_7 = %s39_7, %s42_8 = %s39_8, %s42_9 = %s39_9, %s42_10 = %s39_10, %s42_11 = %s39_11, %s42_12 = %41) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
    cond {
      %43 = stablehlo.compare LT, %s42_0, %38, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
      stablehlo.return %43 : tensor<i1>
    } do {
      %44 = stablehlo.compare EQ, %s39_1, %3, UNSIGNED : (!w, !w) -> !b
      %45 = stablehlo.select %44, %arg10, %41 : !b, !d
      %46 = stablehlo.constant dense<1> : !w
      %47 = stablehlo.compare EQ, %s39_1, %46, UNSIGNED : (!w, !w) -> !b
      %48 = stablehlo.select %47, %arg11, %45 : !b, !d
      %49 = stablehlo.constant dense<2> : !w
      %50 = stablehlo.compare EQ, %s39_1, %49, UNSIGNED : (!w, !w) -> !b
      %51 = stablehlo.select %50, %arg12, %48 : !b, !d
      %52 = stablehlo.constant dense<3> : !w
      %53 = stablehlo.compare EQ, %s39_1, %52, UNSIGNED : (!w, !w) -> !b
      %54 = stablehlo.select %53, %arg13, %51 : !b, !d
      %55 = stablehlo.constant dense<4> : !w
      %56 = stablehlo.compare EQ, %s39_1, %55, UNSIGNED : (!w, !w) -> !b
      %57 = stablehlo.select %56, %arg14, %54 : !b, !d
      %58 = stablehlo.constant dense<5> : !w
      %59 = stablehlo.compare EQ, %s39_1, %58, UNSIGNED : (!w, !w) -> !b
      %60 = stablehlo.select %59, %arg15, %57 : !b, !d
      %61 = stablehlo.constant dense<6> : !w
      %62 = stablehlo.compare EQ, %s39_1, %61, UNSIGNED : (!w, !w) -> !b
      %63 = stablehlo.select %62, %arg16, %60 : !b, !d
      %64 = stablehlo.compare EQ, %s42_1, %3, UNSIGNED : (!w, !w) -> !b
      %65 = stablehlo.select %64, %arg17, %41 : !b, !d
      %66 = stablehlo.compare EQ, %s42_1, %46, UNSIGNED : (!w, !w) -> !b
      %67 = stablehlo.select %66, %arg18, %65 : !b, !d
      %68 = stablehlo.compare EQ, %s42_1, %49, UNSIGNED : (!w, !w) -> !b
      %69 = stablehlo.select %68, %arg19, %67 : !b, !d
      %70 = stablehlo.compare EQ, %s42_1, %52, UNSIGNED : (!w, !w) -> !b
      %71 = stablehlo.select %70, %arg20, %69 : !b, !d
      %72 = stablehlo.compare EQ, %s42_1, %55, UNSIGNED : (!w, !w) -> !b
      %73 = stablehlo.select %72, %arg21, %71 : !b, !d
      %74 = stablehlo.compare EQ, %s42_1, %58, UNSIGNED : (!w, !w) -> !b
      %75 = stablehlo.select %74, %arg22, %73 : !b, !d
      %76 = stablehlo.compare EQ, %s42_1, %61, UNSIGNED : (!w, !w) -> !b
      %77 = stablehlo.select %76, %arg23, %75 : !b, !d
      %78:2 = func.call @u64_mul_wide(%63, %77) : (!d, !d) -> (!d, !d)
      %79 = stablehlo.add %s39_1, %s42_1 : !w
      %80 = stablehlo.compare EQ, %79, %3, UNSIGNED : (!w, !w) -> !b
      %81 = stablehlo.select %80, %s42_2, %41 : !b, !d
      %82 = stablehlo.compare EQ, %79, %46, UNSIGNED : (!w, !w) -> !b
      %83 = stablehlo.select %82, %s42_3, %81 : !b, !d
      %84 = stablehlo.compare EQ, %79, %49, UNSIGNED : (!w, !w) -> !b
      %85 = stablehlo.select %84, %s42_4, %83 : !b, !d
      %86 = stablehlo.compare EQ, %79, %52, UNSIGNED : (!w, !w) -> !b
      %87 = stablehlo.select %86, %s42_5, %85 : !b, !d
      %88 = stablehlo.compare EQ, %79, %55, UNSIGNED : (!w, !w) -> !b
      %89 = stablehlo.select %88, %s42_6, %87 : !b, !d
      %90 = stablehlo.compare EQ, %79, %58, UNSIGNED : (!w, !w) -> !b
      %91 = stablehlo.select %90, %s42_7, %89 : !b, !d
      %92 = stablehlo.compare EQ, %79, %61, UNSIGNED : (!w, !w) -> !b
      %93 = stablehlo.select %92, %s42_8, %91 : !b, !d
      %94 = stablehlo.constant dense<7> : !w
      %95 = stablehlo.compare EQ, %79, %94, UNSIGNED : (!w, !w) -> !b
      %96 = stablehlo.select %95, %s42_9, %93 : !b, !d
      %97 = stablehlo.constant dense<8> : !w
      %98 = stablehlo.compare EQ, %79, %97, UNSIGNED : (!w, !w) -> !b
      %99 = stablehlo.select %98, %s42_10, %96 : !b, !d
      %100 = stablehlo.constant dense<9> : !w
      %101 = stablehlo.compare EQ, %79, %100, UNSIGNED : (!w, !w) -> !b
      %102 = stablehlo.select %101, %s42_11, %99 : !b, !d
      %103:2 = func.call @u128_add(%78#0, %78#1, %41, %102) : (!d, !d, !d, !d) -> (!d, !d)
      %104:2 = func.call @u128_add(%103#0, %103#1, %41, %s42_12) : (!d, !d, !d, !d) -> (!d, !d)
      %105 = stablehlo.add %s39_1, %s42_1 : !w
      %106 = stablehlo.compare EQ, %105, %3, UNSIGNED : (!w, !w) -> !b
      %107 = stablehlo.select %106, %104#1, %s42_2 : !b, !d
      %108 = stablehlo.compare EQ, %105, %46, UNSIGNED : (!w, !w) -> !b
      %109 = stablehlo.select %108, %104#1, %s42_3 : !b, !d
      %110 = stablehlo.compare EQ, %105, %49, UNSIGNED : (!w, !w) -> !b
      %111 = stablehlo.select %110, %104#1, %s42_4 : !b, !d
      %112 = stablehlo.compare EQ, %105, %52, UNSIGNED : (!w, !w) -> !b
      %113 = stablehlo.select %112, %104#1, %s42_5 : !b, !d
      %114 = stablehlo.compare EQ, %105, %55, UNSIGNED : (!w, !w) -> !b
      %115 = stablehlo.select %114, %104#1, %s42_6 : !b, !d
      %116 = stablehlo.compare EQ, %105, %58, UNSIGNED : (!w, !w) -> !b
      %117 = stablehlo.select %116, %104#1, %s42_7 : !b, !d
      %118 = stablehlo.compare EQ, %105, %61, UNSIGNED : (!w, !w) -> !b
      %119 = stablehlo.select %118, %104#1, %s42_8 : !b, !d
      %120 = stablehlo.compare EQ, %105, %94, UNSIGNED : (!w, !w) -> !b
      %121 = stablehlo.select %120, %104#1, %s42_9 : !b, !d
      %122 = stablehlo.compare EQ, %105, %97, UNSIGNED : (!w, !w) -> !b
      %123 = stablehlo.select %122, %104#1, %s42_10 : !b, !d
      %124 = stablehlo.compare EQ, %105, %100, UNSIGNED : (!w, !w) -> !b
      %125 = stablehlo.select %124, %104#1, %s42_11 : !b, !d
      %126 = stablehlo.add %s42_0, %1 : tensor<i32>
      %127 = stablehlo.add %s42_1, %46 : !w
      stablehlo.return %126, %127, %107, %109, %111, %113, %115, %117, %119, %121, %123, %125, %104#0 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
    }
    %128 = stablehlo.constant dense<5> : !w
    %129 = stablehlo.add %s39_1, %128 : !w
    %130 = stablehlo.compare EQ, %129, %3, UNSIGNED : (!w, !w) -> !b
    %131 = stablehlo.select %130, %42#12, %42#2 : !b, !d
    %132 = stablehlo.constant dense<1> : !w
    %133 = stablehlo.compare EQ, %129, %132, UNSIGNED : (!w, !w) -> !b
    %134 = stablehlo.select %133, %42#12, %42#3 : !b, !d
    %135 = stablehlo.constant dense<2> : !w
    %136 = stablehlo.compare EQ, %129, %135, UNSIGNED : (!w, !w) -> !b
    %137 = stablehlo.select %136, %42#12, %42#4 : !b, !d
    %138 = stablehlo.constant dense<3> : !w
    %139 = stablehlo.compare EQ, %129, %138, UNSIGNED : (!w, !w) -> !b
    %140 = stablehlo.select %139, %42#12, %42#5 : !b, !d
    %141 = stablehlo.constant dense<4> : !w
    %142 = stablehlo.compare EQ, %129, %141, UNSIGNED : (!w, !w) -> !b
    %143 = stablehlo.select %142, %42#12, %42#6 : !b, !d
    %144 = stablehlo.compare EQ, %129, %128, UNSIGNED : (!w, !w) -> !b
    %145 = stablehlo.select %144, %42#12, %42#7 : !b, !d
    %146 = stablehlo.constant dense<6> : !w
    %147 = stablehlo.compare EQ, %129, %146, UNSIGNED : (!w, !w) -> !b
    %148 = stablehlo.select %147, %42#12, %42#8 : !b, !d
    %149 = stablehlo.constant dense<7> : !w
    %150 = stablehlo.compare EQ, %129, %149, UNSIGNED : (!w, !w) -> !b
    %151 = stablehlo.select %150, %42#12, %42#9 : !b, !d
    %152 = stablehlo.constant dense<8> : !w
    %153 = stablehlo.compare EQ, %129, %152, UNSIGNED : (!w, !w) -> !b
    %154 = stablehlo.select %153, %42#12, %42#10 : !b, !d
    %155 = stablehlo.constant dense<9> : !w
    %156 = stablehlo.compare EQ, %129, %155, UNSIGNED : (!w, !w) -> !b
    %157 = stablehlo.select %156, %42#12, %42#11 : !b, !d
    %158 = stablehlo.add %s39_0, %1 : tensor<i32>
    %159 = stablehlo.add %s39_1, %132 : !w
    stablehlo.return %158, %159, %131, %134, %137, %140, %143, %145, %148, %151, %154, %157 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %39#2, %39#3, %39#4, %39#5, %39#6, %39#7, %39#8, %39#9, %39#10, %39#11 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_two_atanh_27_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<2> : !d
  %2 = stablehlo.multiply %1, %arg7 : !d
  %3:8 = func.call @asif_m64_div_limb_7(%0, %0, %0, %0, %0, %2, %0, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %4:8 = func.call @asif_m64_div_limb_7(%0, %0, %0, %0, %0, %arg7, %0, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %5:8 = func.call @asif_m64_mul_limb_7(%4#1, %4#2, %4#3, %4#4, %4#5, %4#6, %4#7, %arg7) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %6:8 = func.call @asif_m64_div_limb_7(%5#1, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %arg8) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %7 = stablehlo.constant dense<0> : tensor<i32>
  %8 = stablehlo.constant dense<1> : tensor<i32>
  %9 = stablehlo.constant dense<27> : tensor<i32>
  %10 = stablehlo.constant dense<0> : !w
  %11:33 = stablehlo.while(%s11_0 = %7, %s11_1 = %10, %s11_2 = %0, %s11_3 = %0, %s11_4 = %0, %s11_5 = %0, %s11_6 = %0, %s11_7 = %0, %s11_8 = %0, %s11_9 = %arg0, %s11_10 = %arg1, %s11_11 = %arg2, %s11_12 = %arg3, %s11_13 = %arg4, %s11_14 = %arg5, %s11_15 = %arg6, %s11_16 = %0, %s11_17 = %0, %s11_18 = %0, %s11_19 = %0, %s11_20 = %0, %s11_21 = %0, %s11_22 = %0, %s11_23 = %0, %s11_24 = %0, %s11_25 = %0, %s11_26 = %3#1, %s11_27 = %3#2, %s11_28 = %3#3, %s11_29 = %3#4, %s11_30 = %3#5, %s11_31 = %3#6, %s11_32 = %3#7) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %12 = stablehlo.compare LT, %s11_0, %9, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %12 : tensor<i1>
  } do {
    %13:7 = func.call @asif_m64_copy_7(%s11_2, %s11_3, %s11_4, %s11_5, %s11_6, %s11_7, %s11_8, %s11_26, %s11_27, %s11_28, %s11_29, %s11_30, %s11_31, %s11_32) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
    %14 = stablehlo.constant dense<2> : !w
    %15 = stablehlo.multiply %14, %s11_1 : !w
    %16 = stablehlo.constant dense<1> : !w
    %17 = stablehlo.add %15, %16 : !w
    %18 = stablehlo.convert %17 : (!w) -> !d
    %19:8 = func.call @asif_m64_div_limb_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %18) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
    %20:8 = func.call @asif_m64_add_7(%s11_9, %s11_10, %s11_11, %s11_12, %s11_13, %s11_14, %s11_15, %19#1, %19#2, %19#3, %19#4, %19#5, %19#6, %19#7) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
    %21:10 = func.call @asif_m64_mul_5(%s11_16, %s11_17, %s11_18, %s11_19, %s11_20, %s11_21, %s11_22, %s11_23, %s11_24, %s11_25, %s11_26, %s11_27, %s11_28, %s11_29, %s11_30, %s11_31, %s11_32, %6#1, %6#2, %6#3, %6#4, %6#5, %6#6, %6#7) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
    %22 = stablehlo.constant dense<5> : tensor<i32>
    %23:9 = stablehlo.while(%s23_0 = %7, %s23_1 = %10, %s23_2 = %s11_26, %s23_3 = %s11_27, %s23_4 = %s11_28, %s23_5 = %s11_29, %s23_6 = %s11_30, %s23_7 = %s11_31, %s23_8 = %s11_32) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
    cond {
      %24 = stablehlo.compare LT, %s23_0, %22, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
      stablehlo.return %24 : tensor<i1>
    } do {
      %25 = stablehlo.constant dense<5> : !w
      %26 = stablehlo.add %s23_1, %25 : !w
      %27 = stablehlo.compare EQ, %26, %10, UNSIGNED : (!w, !w) -> !b
      %28 = stablehlo.select %27, %21#0, %0 : !b, !d
      %29 = stablehlo.compare EQ, %26, %16, UNSIGNED : (!w, !w) -> !b
      %30 = stablehlo.select %29, %21#1, %28 : !b, !d
      %31 = stablehlo.compare EQ, %26, %14, UNSIGNED : (!w, !w) -> !b
      %32 = stablehlo.select %31, %21#2, %30 : !b, !d
      %33 = stablehlo.constant dense<3> : !w
      %34 = stablehlo.compare EQ, %26, %33, UNSIGNED : (!w, !w) -> !b
      %35 = stablehlo.select %34, %21#3, %32 : !b, !d
      %36 = stablehlo.constant dense<4> : !w
      %37 = stablehlo.compare EQ, %26, %36, UNSIGNED : (!w, !w) -> !b
      %38 = stablehlo.select %37, %21#4, %35 : !b, !d
      %39 = stablehlo.compare EQ, %26, %25, UNSIGNED : (!w, !w) -> !b
      %40 = stablehlo.select %39, %21#5, %38 : !b, !d
      %41 = stablehlo.constant dense<6> : !w
      %42 = stablehlo.compare EQ, %26, %41, UNSIGNED : (!w, !w) -> !b
      %43 = stablehlo.select %42, %21#6, %40 : !b, !d
      %44 = stablehlo.constant dense<7> : !w
      %45 = stablehlo.compare EQ, %26, %44, UNSIGNED : (!w, !w) -> !b
      %46 = stablehlo.select %45, %21#7, %43 : !b, !d
      %47 = stablehlo.constant dense<8> : !w
      %48 = stablehlo.compare EQ, %26, %47, UNSIGNED : (!w, !w) -> !b
      %49 = stablehlo.select %48, %21#8, %46 : !b, !d
      %50 = stablehlo.constant dense<9> : !w
      %51 = stablehlo.compare EQ, %26, %50, UNSIGNED : (!w, !w) -> !b
      %52 = stablehlo.select %51, %21#9, %49 : !b, !d
      %53 = stablehlo.compare EQ, %s23_1, %10, UNSIGNED : (!w, !w) -> !b
      %54 = stablehlo.select %53, %52, %s23_2 : !b, !d
      %55 = stablehlo.compare EQ, %s23_1, %16, UNSIGNED : (!w, !w) -> !b
      %56 = stablehlo.select %55, %52, %s23_3 : !b, !d
      %57 = stablehlo.compare EQ, %s23_1, %14, UNSIGNED : (!w, !w) -> !b
      %58 = stablehlo.select %57, %52, %s23_4 : !b, !d
      %59 = stablehlo.compare EQ, %s23_1, %33, UNSIGNED : (!w, !w) -> !b
      %60 = stablehlo.select %59, %52, %s23_5 : !b, !d
      %61 = stablehlo.compare EQ, %s23_1, %36, UNSIGNED : (!w, !w) -> !b
      %62 = stablehlo.select %61, %52, %s23_6 : !b, !d
      %63 = stablehlo.compare EQ, %s23_1, %25, UNSIGNED : (!w, !w) -> !b
      %64 = stablehlo.select %63, %52, %s23_7 : !b, !d
      %65 = stablehlo.compare EQ, %s23_1, %41, UNSIGNED : (!w, !w) -> !b
      %66 = stablehlo.select %65, %52, %s23_8 : !b, !d
      %67 = stablehlo.add %s23_0, %8 : tensor<i32>
      %68 = stablehlo.add %s23_1, %16 : !w
      stablehlo.return %67, %68, %54, %56, %58, %60, %62, %64, %66 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
    }
    %69 = stablehlo.add %s11_0, %8 : tensor<i32>
    %70 = stablehlo.add %s11_1, %16 : !w
    stablehlo.return %69, %70, %19#1, %19#2, %19#3, %19#4, %19#5, %19#6, %19#7, %20#1, %20#2, %20#3, %20#4, %20#5, %20#6, %20#7, %21#0, %21#1, %21#2, %21#3, %21#4, %21#5, %21#6, %21#7, %21#8, %21#9, %23#2, %23#3, %23#4, %23#5, %23#6, %23#7, %23#8 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %11#9, %11#10, %11#11, %11#12, %11#13, %11#14, %11#15 : !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_ln_mantissa_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<52> : !d
  %1 = stablehlo.shift_right_logical %arg7, %0 : !d
  %2:7 = func.call @asif_m64_ln_ratio_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %1) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %3 = stablehlo.constant dense<5> : !d
  %4 = stablehlo.shift_left %arg7, %3 : !d
  %5 = stablehlo.constant dense<57> : !d
  %6 = stablehlo.shift_left %1, %5 : !d
  %7 = stablehlo.subtract %4, %6 : !d
  %8 = stablehlo.shift_left %arg7, %3 : !d
  %9 = stablehlo.shift_left %1, %5 : !d
  %10 = stablehlo.add %8, %9 : !d
  %11:7 = func.call @asif_m64_two_atanh_27_7(%2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %7, %10) : (!d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  return %11#0, %11#1, %11#2, %11#3, %11#4, %11#5, %11#6 : !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_shr_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !w) -> (!d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<64> : !w
  %1 = stablehlo.divide %arg7, %0 : !w
  %2 = stablehlo.remainder %arg7, %0 : !w
  %3 = stablehlo.constant dense<0> : tensor<i32>
  %4 = stablehlo.constant dense<1> : tensor<i32>
  %5 = stablehlo.constant dense<7> : tensor<i32>
  %6 = stablehlo.constant dense<0> : !w
  %7:9 = stablehlo.while(%s7_0 = %3, %s7_1 = %6, %s7_2 = %arg0, %s7_3 = %arg1, %s7_4 = %arg2, %s7_5 = %arg3, %s7_6 = %arg4, %s7_7 = %arg5, %s7_8 = %arg6) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  cond {
    %8 = stablehlo.compare LT, %s7_0, %5, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %8 : tensor<i1>
  } do {
    %9 = stablehlo.add %s7_1, %1 : !w
    %10 = stablehlo.constant dense<7> : !w
    %11 = stablehlo.compare LT, %9, %10, UNSIGNED : (!w, !w) -> !b
    %12 = stablehlo.add %s7_1, %1 : !w
    %13 = stablehlo.constant dense<0> : !d
    %14 = stablehlo.compare EQ, %12, %6, UNSIGNED : (!w, !w) -> !b
    %15 = stablehlo.select %14, %s7_2, %13 : !b, !d
    %16 = stablehlo.constant dense<1> : !w
    %17 = stablehlo.compare EQ, %12, %16, UNSIGNED : (!w, !w) -> !b
    %18 = stablehlo.select %17, %s7_3, %15 : !b, !d
    %19 = stablehlo.constant dense<2> : !w
    %20 = stablehlo.compare EQ, %12, %19, UNSIGNED : (!w, !w) -> !b
    %21 = stablehlo.select %20, %s7_4, %18 : !b, !d
    %22 = stablehlo.constant dense<3> : !w
    %23 = stablehlo.compare EQ, %12, %22, UNSIGNED : (!w, !w) -> !b
    %24 = stablehlo.select %23, %s7_5, %21 : !b, !d
    %25 = stablehlo.constant dense<4> : !w
    %26 = stablehlo.compare EQ, %12, %25, UNSIGNED : (!w, !w) -> !b
    %27 = stablehlo.select %26, %s7_6, %24 : !b, !d
    %28 = stablehlo.constant dense<5> : !w
    %29 = stablehlo.compare EQ, %12, %28, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %s7_7, %27 : !b, !d
    %31 = stablehlo.constant dense<6> : !w
    %32 = stablehlo.compare EQ, %12, %31, UNSIGNED : (!w, !w) -> !b
    %33 = stablehlo.select %32, %s7_8, %30 : !b, !d
    %34 = stablehlo.select %11, %33, %13 : !b, !d
    %35 = stablehlo.add %s7_1, %1 : !w
    %36 = stablehlo.add %35, %16 : !w
    %37 = stablehlo.compare LT, %36, %10, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.add %s7_1, %1 : !w
    %39 = stablehlo.add %38, %16 : !w
    %40 = stablehlo.compare EQ, %39, %6, UNSIGNED : (!w, !w) -> !b
    %41 = stablehlo.select %40, %s7_2, %13 : !b, !d
    %42 = stablehlo.compare EQ, %39, %16, UNSIGNED : (!w, !w) -> !b
    %43 = stablehlo.select %42, %s7_3, %41 : !b, !d
    %44 = stablehlo.compare EQ, %39, %19, UNSIGNED : (!w, !w) -> !b
    %45 = stablehlo.select %44, %s7_4, %43 : !b, !d
    %46 = stablehlo.compare EQ, %39, %22, UNSIGNED : (!w, !w) -> !b
    %47 = stablehlo.select %46, %s7_5, %45 : !b, !d
    %48 = stablehlo.compare EQ, %39, %25, UNSIGNED : (!w, !w) -> !b
    %49 = stablehlo.select %48, %s7_6, %47 : !b, !d
    %50 = stablehlo.compare EQ, %39, %28, UNSIGNED : (!w, !w) -> !b
    %51 = stablehlo.select %50, %s7_7, %49 : !b, !d
    %52 = stablehlo.compare EQ, %39, %31, UNSIGNED : (!w, !w) -> !b
    %53 = stablehlo.select %52, %s7_8, %51 : !b, !d
    %54 = stablehlo.select %37, %53, %13 : !b, !d
    %55 = stablehlo.compare EQ, %2, %6, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.convert %2 : (!w) -> !d
    %57 = stablehlo.shift_right_logical %34, %56 : !d
    %58 = stablehlo.subtract %0, %2 : !w
    %59 = stablehlo.convert %58 : (!w) -> !d
    %60 = stablehlo.shift_left %54, %59 : !d
    %61 = stablehlo.or %57, %60 : !d
    %62 = stablehlo.select %55, %34, %61 : !b, !d
    %63 = stablehlo.compare EQ, %s7_1, %6, UNSIGNED : (!w, !w) -> !b
    %64 = stablehlo.select %63, %62, %s7_2 : !b, !d
    %65 = stablehlo.compare EQ, %s7_1, %16, UNSIGNED : (!w, !w) -> !b
    %66 = stablehlo.select %65, %62, %s7_3 : !b, !d
    %67 = stablehlo.compare EQ, %s7_1, %19, UNSIGNED : (!w, !w) -> !b
    %68 = stablehlo.select %67, %62, %s7_4 : !b, !d
    %69 = stablehlo.compare EQ, %s7_1, %22, UNSIGNED : (!w, !w) -> !b
    %70 = stablehlo.select %69, %62, %s7_5 : !b, !d
    %71 = stablehlo.compare EQ, %s7_1, %25, UNSIGNED : (!w, !w) -> !b
    %72 = stablehlo.select %71, %62, %s7_6 : !b, !d
    %73 = stablehlo.compare EQ, %s7_1, %28, UNSIGNED : (!w, !w) -> !b
    %74 = stablehlo.select %73, %62, %s7_7 : !b, !d
    %75 = stablehlo.compare EQ, %s7_1, %31, UNSIGNED : (!w, !w) -> !b
    %76 = stablehlo.select %75, %62, %s7_8 : !b, !d
    %77 = stablehlo.add %s7_0, %4 : tensor<i32>
    %78 = stablehlo.add %s7_1, %16 : !w
    stablehlo.return %77, %78, %64, %66, %68, %70, %72, %74, %76 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d
  }
  return %7#2, %7#3, %7#4, %7#5, %7#6, %7#7, %7#8 : !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_ln_term_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d, %arg14: !d, %arg15: !d, %arg16: !d, %arg17: !d, %arg18: !d, %arg19: !d, %arg20: !d, %arg21: !d, %arg22: !d, %arg23: !w, %arg24: !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1:7 = func.call @asif_m64_copy_7(%0, %0, %0, %0, %0, %0, %0, %arg14, %arg15, %arg16, %arg17, %arg18, %arg19, %arg20) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %2:8 = func.call @asif_m64_mul_limb_7(%1#0, %1#1, %1#2, %1#3, %1#4, %1#5, %1#6, %arg21) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %3:8 = func.call @asif_m64_mul_limb_7(%2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %2#7, %arg22) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %4:7 = func.call @asif_m64_shr_7(%3#1, %3#2, %3#3, %3#4, %3#5, %3#6, %3#7, %arg23) : (!d, !d, !d, !d, !d, !d, !d, !w) -> (!d, !d, !d, !d, !d, !d, !d)
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.compare NE, %arg24, %5, UNSIGNED : (!w, !w) -> !b
  %7:8 = func.call @asif_m64_add_7(%arg7, %arg8, %arg9, %arg10, %arg11, %arg12, %arg13, %4#0, %4#1, %4#2, %4#3, %4#4, %4#5, %4#6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %8:8 = func.call @asif_m64_add_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6, %4#0, %4#1, %4#2, %4#3, %4#4, %4#5, %4#6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %9 = stablehlo.select %6, %7#1, %arg7 : !b, !d
  %10 = stablehlo.select %6, %7#2, %arg8 : !b, !d
  %11 = stablehlo.select %6, %7#3, %arg9 : !b, !d
  %12 = stablehlo.select %6, %7#4, %arg10 : !b, !d
  %13 = stablehlo.select %6, %7#5, %arg11 : !b, !d
  %14 = stablehlo.select %6, %7#6, %arg12 : !b, !d
  %15 = stablehlo.select %6, %7#7, %arg13 : !b, !d
  %16 = stablehlo.select %6, %arg0, %8#1 : !b, !d
  %17 = stablehlo.select %6, %arg1, %8#2 : !b, !d
  %18 = stablehlo.select %6, %arg2, %8#3 : !b, !d
  %19 = stablehlo.select %6, %arg3, %8#4 : !b, !d
  %20 = stablehlo.select %6, %arg4, %8#5 : !b, !d
  %21 = stablehlo.select %6, %arg5, %8#6 : !b, !d
  %22 = stablehlo.select %6, %arg6, %8#7 : !b, !d
  return %16, %17, %18, %19, %20, %21, %22, %9, %10, %11, %12, %13, %14, %15 : !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_ln_abs(%arg0: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !w
  %1 = stablehlo.bitcast_convert %arg0 : (!w) -> !s
  %2 = stablehlo.bitcast_convert %0 : (!w) -> !s
  %3 = stablehlo.compare LT, %1, %2, SIGNED : (!s, !s) -> !b
  %4 = stablehlo.subtract %0, %arg0 : !w
  %5 = stablehlo.select %3, %4, %arg0 : !b, !w
  %6 = stablehlo.convert %5 : (!w) -> !d
  return %6 : !d
}

func.func private @asif_m64_sub_7(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !d, %arg6: !d, %arg7: !d, %arg8: !d, %arg9: !d, %arg10: !d, %arg11: !d, %arg12: !d, %arg13: !d) -> (!d, !d, !d, !d, !d, !d, !d, !d) {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<0> : tensor<i32>
  %2 = stablehlo.constant dense<1> : tensor<i32>
  %3 = stablehlo.constant dense<7> : tensor<i32>
  %4 = stablehlo.constant dense<0> : !w
  %5:10 = stablehlo.while(%s5_0 = %1, %s5_1 = %4, %s5_2 = %arg0, %s5_3 = %arg1, %s5_4 = %arg2, %s5_5 = %arg3, %s5_6 = %arg4, %s5_7 = %arg5, %s5_8 = %arg6, %s5_9 = %0) : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  cond {
    %6 = stablehlo.compare LT, %s5_0, %3, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %6 : tensor<i1>
  } do {
    %7 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %8 = stablehlo.select %7, %s5_2, %0 : !b, !d
    %9 = stablehlo.constant dense<1> : !w
    %10 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %11 = stablehlo.select %10, %s5_3, %8 : !b, !d
    %12 = stablehlo.constant dense<2> : !w
    %13 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %14 = stablehlo.select %13, %s5_4, %11 : !b, !d
    %15 = stablehlo.constant dense<3> : !w
    %16 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %17 = stablehlo.select %16, %s5_5, %14 : !b, !d
    %18 = stablehlo.constant dense<4> : !w
    %19 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %20 = stablehlo.select %19, %s5_6, %17 : !b, !d
    %21 = stablehlo.constant dense<5> : !w
    %22 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %23 = stablehlo.select %22, %s5_7, %20 : !b, !d
    %24 = stablehlo.constant dense<6> : !w
    %25 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %26 = stablehlo.select %25, %s5_8, %23 : !b, !d
    %27 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %28 = stablehlo.select %27, %arg7, %0 : !b, !d
    %29 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %30 = stablehlo.select %29, %arg8, %28 : !b, !d
    %31 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %32 = stablehlo.select %31, %arg9, %30 : !b, !d
    %33 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %34 = stablehlo.select %33, %arg10, %32 : !b, !d
    %35 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %36 = stablehlo.select %35, %arg11, %34 : !b, !d
    %37 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %38 = stablehlo.select %37, %arg12, %36 : !b, !d
    %39 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %40 = stablehlo.select %39, %arg13, %38 : !b, !d
    %41:2 = func.call @u128_sub(%0, %26, %0, %40) : (!d, !d, !d, !d) -> (!d, !d)
    %42:2 = func.call @u128_sub(%41#0, %41#1, %0, %s5_9) : (!d, !d, !d, !d) -> (!d, !d)
    %43 = stablehlo.compare EQ, %s5_1, %4, UNSIGNED : (!w, !w) -> !b
    %44 = stablehlo.select %43, %42#1, %s5_2 : !b, !d
    %45 = stablehlo.compare EQ, %s5_1, %9, UNSIGNED : (!w, !w) -> !b
    %46 = stablehlo.select %45, %42#1, %s5_3 : !b, !d
    %47 = stablehlo.compare EQ, %s5_1, %12, UNSIGNED : (!w, !w) -> !b
    %48 = stablehlo.select %47, %42#1, %s5_4 : !b, !d
    %49 = stablehlo.compare EQ, %s5_1, %15, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %42#1, %s5_5 : !b, !d
    %51 = stablehlo.compare EQ, %s5_1, %18, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %42#1, %s5_6 : !b, !d
    %53 = stablehlo.compare EQ, %s5_1, %21, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %42#1, %s5_7 : !b, !d
    %55 = stablehlo.compare EQ, %s5_1, %24, UNSIGNED : (!w, !w) -> !b
    %56 = stablehlo.select %55, %42#1, %s5_8 : !b, !d
    %57 = stablehlo.constant dense<1> : !d
    %58 = stablehlo.and %42#0, %57 : !d
    %59 = stablehlo.add %s5_0, %2 : tensor<i32>
    %60 = stablehlo.add %s5_1, %9 : !w
    stablehlo.return %59, %60, %44, %46, %48, %50, %52, %54, %56, %58 : tensor<i32>, !w, !d, !d, !d, !d, !d, !d, !d, !d
  }
  return %5#9, %5#2, %5#3, %5#4, %5#5, %5#6, %5#7, %5#8 : !d, !d, !d, !d, !d, !d, !d, !d
}

func.func private @asif_m64_ln_try_7(%arg0: !w, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> !d {
  %0 = stablehlo.constant dense<0> : !d
  %1 = stablehlo.constant dense<64> : !d
  %2:7 = func.call @asif_m64_ln_ratio_7(%0, %0, %0, %0, %0, %0, %0, %1) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %3:7 = func.call @asif_m64_ln_mantissa_7(%0, %0, %0, %0, %0, %0, %0, %arg5) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %4 = stablehlo.constant dense<1> : !d
  %5 = stablehlo.constant dense<0> : !w
  %6 = stablehlo.constant dense<1> : !w
  %7:14 = func.call @asif_m64_ln_term_7(%0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %0, %3#0, %3#1, %3#2, %3#3, %3#4, %3#5, %3#6, %4, %4, %5, %6) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %8 = func.call @asif_m64_ln_abs(%arg6) : (!w) -> !d
  %9 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %10 = stablehlo.bitcast_convert %arg6 : (!w) -> !s
  %11 = stablehlo.compare LE, %9, %10, SIGNED : (!s, !s) -> !b
  %12 = stablehlo.select %11, %6, %5 : !b, !w
  %13:14 = func.call @asif_m64_ln_term_7(%7#0, %7#1, %7#2, %7#3, %7#4, %7#5, %7#6, %7#7, %7#8, %7#9, %7#10, %7#11, %7#12, %7#13, %2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %8, %4, %5, %12) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %14 = stablehlo.compare EQ, %arg3, %0, UNSIGNED : (!d, !d) -> !b
  %15:14 = func.call @asif_m64_ln_term_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %13#7, %13#8, %13#9, %13#10, %13#11, %13#12, %13#13, %0, %0, %0, %0, %0, %4, %0, %4, %arg1, %arg2, %arg0) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %16:7 = func.call @asif_m64_ln_mantissa_7(%0, %0, %0, %0, %0, %0, %0, %arg3) : (!d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d)
  %17:14 = func.call @asif_m64_ln_term_7(%13#0, %13#1, %13#2, %13#3, %13#4, %13#5, %13#6, %13#7, %13#8, %13#9, %13#10, %13#11, %13#12, %13#13, %16#0, %16#1, %16#2, %16#3, %16#4, %16#5, %16#6, %4, %arg1, %arg2, %arg0) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %18 = func.call @asif_m64_ln_abs(%arg4) : (!w) -> !d
  %19 = stablehlo.bitcast_convert %arg4 : (!w) -> !s
  %20 = stablehlo.bitcast_convert %5 : (!w) -> !s
  %21 = stablehlo.compare LT, %19, %20, SIGNED : (!s, !s) -> !b
  %22 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!w, !w) -> !b
  %23 = stablehlo.select %22, %6, %5 : !b, !w
  %24 = stablehlo.select %21, %23, %arg0 : !b, !w
  %25:14 = func.call @asif_m64_ln_term_7(%17#0, %17#1, %17#2, %17#3, %17#4, %17#5, %17#6, %17#7, %17#8, %17#9, %17#10, %17#11, %17#12, %17#13, %2#0, %2#1, %2#2, %2#3, %2#4, %2#5, %2#6, %18, %arg1, %arg2, %24) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !w, !w) -> (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d)
  %26 = stablehlo.select %14, %15#0, %25#0 : !b, !d
  %27 = stablehlo.select %14, %15#1, %25#1 : !b, !d
  %28 = stablehlo.select %14, %15#2, %25#2 : !b, !d
  %29 = stablehlo.select %14, %15#3, %25#3 : !b, !d
  %30 = stablehlo.select %14, %15#4, %25#4 : !b, !d
  %31 = stablehlo.select %14, %15#5, %25#5 : !b, !d
  %32 = stablehlo.select %14, %15#6, %25#6 : !b, !d
  %33 = stablehlo.select %14, %15#7, %25#7 : !b, !d
  %34 = stablehlo.select %14, %15#8, %25#8 : !b, !d
  %35 = stablehlo.select %14, %15#9, %25#9 : !b, !d
  %36 = stablehlo.select %14, %15#10, %25#10 : !b, !d
  %37 = stablehlo.select %14, %15#11, %25#11 : !b, !d
  %38 = stablehlo.select %14, %15#12, %25#12 : !b, !d
  %39 = stablehlo.select %14, %15#13, %25#13 : !b, !d
  %40:8 = func.call @asif_m64_sub_7(%26, %27, %28, %29, %30, %31, %32, %33, %34, %35, %36, %37, %38, %39) : (!d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d, !d) -> (!d, !d, !d, !d, !d, !d, !d, !d)
  %41 = stablehlo.subtract %0, %40#0 : !d
  %42 = stablehlo.constant dense<0> : tensor<i32>
  %43 = stablehlo.constant dense<1> : tensor<i32>
  %44 = stablehlo.constant dense<5> : tensor<i32>
  %45:3 = stablehlo.while(%s45_0 = %42, %s45_1 = %5, %s45_2 = %0) : tensor<i32>, !w, !d
  cond {
    %46 = stablehlo.compare LT, %s45_0, %44, SIGNED : (tensor<i32>, tensor<i32>) -> tensor<i1>
    stablehlo.return %46 : tensor<i1>
  } do {
    %47 = stablehlo.constant dense<2> : !w
    %48 = stablehlo.add %47, %s45_1 : !w
    %49 = stablehlo.compare EQ, %48, %5, UNSIGNED : (!w, !w) -> !b
    %50 = stablehlo.select %49, %40#1, %0 : !b, !d
    %51 = stablehlo.compare EQ, %48, %6, UNSIGNED : (!w, !w) -> !b
    %52 = stablehlo.select %51, %40#2, %50 : !b, !d
    %53 = stablehlo.compare EQ, %48, %47, UNSIGNED : (!w, !w) -> !b
    %54 = stablehlo.select %53, %40#3, %52 : !b, !d
    %55 = stablehlo.constant dense<3> : !w
    %56 = stablehlo.compare EQ, %48, %55, UNSIGNED : (!w, !w) -> !b
    %57 = stablehlo.select %56, %40#4, %54 : !b, !d
    %58 = stablehlo.constant dense<4> : !w
    %59 = stablehlo.compare EQ, %48, %58, UNSIGNED : (!w, !w) -> !b
    %60 = stablehlo.select %59, %40#5, %57 : !b, !d
    %61 = stablehlo.constant dense<5> : !w
    %62 = stablehlo.compare EQ, %48, %61, UNSIGNED : (!w, !w) -> !b
    %63 = stablehlo.select %62, %40#6, %60 : !b, !d
    %64 = stablehlo.constant dense<6> : !w
    %65 = stablehlo.compare EQ, %48, %64, UNSIGNED : (!w, !w) -> !b
    %66 = stablehlo.select %65, %40#7, %63 : !b, !d
    %67 = stablehlo.xor %66, %41 : !d
    %68 = stablehlo.or %s45_2, %67 : !d
    %69 = stablehlo.add %s45_0, %43 : tensor<i32>
    %70 = stablehlo.add %s45_1, %6 : !w
    stablehlo.return %69, %70, %68 : tensor<i32>, !w, !d
  }
  %71 = stablehlo.compare EQ, %45#2, %0, UNSIGNED : (!d, !d) -> !b
  %72 = stablehlo.add %4, %40#0 : !d
  %73 = stablehlo.select %71, %0, %72 : !b, !d
  return %73 : !d
}

func.func private @asif_m64_ln_side_1(%arg0: !w, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !w, %arg5: !d, %arg6: !w) -> (!b, !w) {
  %0 = func.call @asif_m64_ln_try_7(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5, %arg6) : (!w, !d, !w, !d, !w, !d, !w) -> !d
  %1 = stablehlo.constant dense<0> : !d
  %2 = stablehlo.compare NE, %0, %1, UNSIGNED : (!d, !d) -> !b
  %3 = stablehlo.constant dense<1> : !d
  %4 = stablehlo.compare EQ, %0, %3, UNSIGNED : (!d, !d) -> !b
  %5 = stablehlo.convert %4 : (!b) -> !w
  %6 = stablehlo.constant dense<true> : !b
  %7 = stablehlo.constant dense<false> : !b
  %8 = stablehlo.select %2, %6, %7 : !b, !b
  return %8, %5 : !b, !w
}

func.func private @asif_m64_power_near_1(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_mid(%arg0) : (!d) -> (!d, !w)
  %1 = stablehlo.constant dense<52> : !d
  %2 = stablehlo.shift_right_logical %arg1, %1 : !d
  %3 = stablehlo.convert %2 : (!d) -> !w
  %4 = stablehlo.constant dense<2047> : !w
  %5 = stablehlo.and %3, %4 : !w
  %6 = stablehlo.constant dense<0xfffffffffffff> : !d
  %7 = stablehlo.and %arg1, %6 : !d
  %8 = stablehlo.constant dense<0> : !w
  %9 = stablehlo.compare EQ, %5, %8, UNSIGNED : (!w, !w) -> !b
  %10 = stablehlo.constant dense<0x10000000000000> : !d
  %11 = stablehlo.or %7, %10 : !d
  %12 = stablehlo.select %9, %7, %11 : !b, !d
  %13 = stablehlo.constant dense<63> : !d
  %14 = stablehlo.shift_right_logical %arg1, %13 : !d
  %15 = stablehlo.convert %14 : (!d) -> !w
  %16 = stablehlo.compare EQ, %5, %8, UNSIGNED : (!w, !w) -> !b
  %17 = stablehlo.constant dense<1074> : !w
  %18 = stablehlo.constant dense<1075> : !w
  %19 = stablehlo.subtract %18, %5 : !w
  %20 = stablehlo.select %16, %17, %19 : !b, !w
  %21 = stablehlo.constant dense<6> : !d
  %22 = stablehlo.shift_right_logical %0#0, %21 : !d
  %23 = stablehlo.constant dense<63> : !w
  %24 = stablehlo.add %0#1, %23 : !w
  %25:2 = func.call @asif_m64_ln_side_1(%15, %12, %20, %arg2, %arg3, %22, %24) : (!w, !d, !w, !d, !w, !d, !w) -> (!b, !w)
  %26 = stablehlo.convert %25#1 : (!w) -> !d
  %27 = stablehlo.add %arg0, %26 : !d
  %28 = stablehlo.constant dense<true> : !b
  %29 = stablehlo.constant dense<false> : !b
  %30 = stablehlo.select %25#0, %28, %29 : !b, !b
  return %30, %27 : !b, !d
}

func.func private @asif_m64_power_hard_1(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0:2 = func.call @asif_m64_fast_two_sum(%arg0, %arg1) : (!d, !d) -> (!d, !d)
  %1:3 = func.call @asif_m64_to_fix(%0#0, %0#1) : (!d, !d) -> (!d, !d, !w)
  %2 = stablehlo.constant dense<0> : !d
  %3 = stablehlo.constant dense<0x480000000000> : !d
  %4:2 = func.call @u128_sub(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %5 = stablehlo.add %1#2, %arg2 : !w
  %6 = func.call @asif_m64_nearest(%4#0, %4#1, %5) : (!d, !d, !w) -> !d
  %7:2 = func.call @u128_add(%1#0, %1#1, %2, %3) : (!d, !d, !d, !d) -> (!d, !d)
  %8 = stablehlo.add %1#2, %arg2 : !w
  %9 = func.call @asif_m64_nearest(%7#0, %7#1, %8) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %6, %9, UNSIGNED : (!d, !d) -> !b
  %11:2 = func.call @asif_m64_power_near_1(%6, %arg3, %arg4, %arg5) : (!d, !d, !d, !w) -> (!b, !d)
  %12 = stablehlo.select %10, %6, %11#1 : !b, !d
  %13 = stablehlo.constant dense<true> : !b
  %14 = stablehlo.select %10, %13, %11#0 : !b, !b
  return %14, %12 : !b, !d
}

func.func private @asif_m64_power_round_1(%arg0: !d, %arg1: !d, %arg2: !w, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x3ba5000000000000> : !d
  %1 = func.call @soft_add(%arg1, %0) : (!d, !d) -> !d
  %2 = func.call @soft_add(%arg0, %1) : (!d, !d) -> !d
  %3 = func.call @soft_sub(%arg1, %0) : (!d, !d) -> !d
  %4 = func.call @soft_add(%arg0, %3) : (!d, !d) -> !d
  %5 = func.call @soft_eq(%2, %4) : (!d, !d) -> !b
  %6 = stablehlo.constant dense<0xfffffc03> : !w
  %7 = stablehlo.bitcast_convert %6 : (!w) -> !s
  %8 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %9 = stablehlo.compare LE, %7, %8, SIGNED : (!s, !s) -> !b
  %10 = stablehlo.and %5, %9 : !b
  %11 = stablehlo.constant dense<1022> : !w
  %12 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %13 = stablehlo.bitcast_convert %11 : (!w) -> !s
  %14 = stablehlo.compare LE, %12, %13, SIGNED : (!s, !s) -> !b
  %15 = stablehlo.and %10, %14 : !b
  %16 = stablehlo.bitcast_convert %arg2 : (!w) -> !s
  %17 = stablehlo.convert %16 : (!s) -> !l
  %18 = stablehlo.bitcast_convert %17 : (!l) -> !d
  %19 = stablehlo.constant dense<52> : !d
  %20 = stablehlo.shift_left %18, %19 : !d
  %21 = stablehlo.add %2, %20 : !d
  %22:2 = func.call @asif_m64_power_hard_1(%arg0, %arg1, %arg2, %arg3, %arg4, %arg5) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %23 = stablehlo.select %15, %21, %22#1 : !b, !d
  %24 = stablehlo.constant dense<true> : !b
  %25 = stablehlo.select %15, %24, %22#0 : !b, !b
  return %25, %23 : !b, !d
}

func.func private @as_if_exp_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4087500000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x40862e42fefa39ef> : !d
  %5 = func.call @soft_le(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x40671547652b82fe> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f762e42fefa0000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3d0cf79abc9e3b3a> : !d
  %23 = stablehlo.xor %22, %1 : !d
  %24 = func.call @soft_mul(%17, %23) : (!d, !d) -> !d
  %25:2 = func.call @asif_m64_fast_two_sum(%21, %24) : (!d, !d) -> (!d, !d)
  %26 = stablehlo.constant dense<127> : !w
  %27 = stablehlo.and %18, %26 : !w
  %28:2 = func.call @asif_m64_exp_core(%25#0, %25#1, %27) : (!d, !d, !w) -> (!d, !d)
  %29 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %30 = stablehlo.constant dense<7> : !s
  %31 = stablehlo.shift_right_arithmetic %29, %30 : !s
  %32 = stablehlo.bitcast_convert %31 : (!s) -> !w
  %33 = stablehlo.constant dense<0> : !w
  %34:2 = func.call @asif_m64_power_round_1(%28#0, %28#1, %32, %arg0, %8, %33) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %35 = stablehlo.select %7, %14, %34#1 : !b, !d
  %36 = stablehlo.constant dense<true> : !b
  %37 = stablehlo.select %7, %36, %34#0 : !b, !b
  return %37, %35 : !b, !d
}

func.func private @as_if_exp2_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x4090cc0000000000> : !d
  %1 = stablehlo.constant dense<0x8000000000000000> : !d
  %2 = stablehlo.xor %0, %1 : !d
  %3 = func.call @soft_lt(%2, %arg0) : (!d, !d) -> !b
  %4 = stablehlo.constant dense<0x4090000000000000> : !d
  %5 = func.call @soft_lt(%arg0, %4) : (!d, !d) -> !b
  %6 = stablehlo.and %3, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4060000000000000> : !d
  %16 = func.call @soft_mul(%arg0, %15) : (!d, !d) -> !d
  %17 = func.call @soft_rint(%16) : (!d) -> !d
  %18 = func.call @soft_to_i32(%17) : (!d) -> !w
  %19 = stablehlo.constant dense<0x3f80000000000000> : !d
  %20 = func.call @soft_mul(%17, %19) : (!d, !d) -> !d
  %21 = func.call @soft_sub(%arg0, %20) : (!d, !d) -> !d
  %22 = stablehlo.constant dense<0x3fe62e42fefa39ef> : !d
  %23 = func.call @soft_mul(%21, %22) : (!d, !d) -> !d
  %24 = stablehlo.xor %23, %1 : !d
  %25 = func.call @soft_fma(%21, %22, %24) : (!d, !d, !d) -> !d
  %26 = stablehlo.constant dense<0x3c7abc9e3b39803f> : !d
  %27 = func.call @soft_mul(%21, %26) : (!d, !d) -> !d
  %28 = func.call @soft_add(%25, %27) : (!d, !d) -> !d
  %29 = stablehlo.constant dense<127> : !w
  %30 = stablehlo.and %18, %29 : !w
  %31:2 = func.call @asif_m64_exp_core(%23, %28, %30) : (!d, !d, !w) -> (!d, !d)
  %32 = stablehlo.bitcast_convert %18 : (!w) -> !s
  %33 = stablehlo.constant dense<7> : !s
  %34 = stablehlo.shift_right_arithmetic %32, %33 : !s
  %35 = stablehlo.bitcast_convert %34 : (!s) -> !w
  %36 = stablehlo.constant dense<0x200000000000000> : !d
  %37 = stablehlo.constant dense<1> : !w
  %38:2 = func.call @asif_m64_power_round_1(%31#0, %31#1, %35, %arg0, %36, %37) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %39 = stablehlo.select %7, %14, %38#1 : !b, !d
  %40 = stablehlo.constant dense<true> : !b
  %41 = stablehlo.select %7, %40, %38#0 : !b, !b
  return %41, %39 : !b, !d
}

func.func private @as_if_exp10_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x40734413509f79fe> : !d
  %1 = func.call @soft_le(%arg0, %0) : (!d, !d) -> !b
  %2 = stablehlo.constant dense<0x4074400000000000> : !d
  %3 = stablehlo.constant dense<0x8000000000000000> : !d
  %4 = stablehlo.xor %2, %3 : !d
  %5 = func.call @soft_lt(%4, %arg0) : (!d, !d) -> !b
  %6 = stablehlo.and %1, %5 : !b
  %7 = stablehlo.not %6 : !b
  %8 = stablehlo.constant dense<0> : !d
  %9 = func.call @soft_lt(%8, %arg0) : (!d, !d) -> !b
  %10 = stablehlo.constant dense<0x7ff0000000000000> : !d
  %11 = func.call @soft_lt(%arg0, %8) : (!d, !d) -> !b
  %12 = func.call @soft_add(%arg0, %arg0) : (!d, !d) -> !d
  %13 = stablehlo.select %11, %8, %12 : !b, !d
  %14 = stablehlo.select %9, %10, %13 : !b, !d
  %15 = stablehlo.constant dense<0x4037000000000000> : !d
  %16 = func.call @soft_eq(%arg0, %15) : (!d, !d) -> !b
  %17 = stablehlo.constant dense<0x44b52d02c7e14af6> : !d
  %18 = stablehlo.constant dense<0x407a934f0979a371> : !d
  %19 = func.call @soft_mul(%arg0, %18) : (!d, !d) -> !d
  %20 = func.call @soft_rint(%19) : (!d) -> !d
  %21 = func.call @soft_to_i32(%20) : (!d) -> !w
  %22 = stablehlo.constant dense<0x3f63441350a00000> : !d
  %23 = func.call @soft_mul(%20, %22) : (!d, !d) -> !d
  %24 = func.call @soft_sub(%arg0, %23) : (!d, !d) -> !d
  %25 = stablehlo.constant dense<0x40026bb1bbb55516> : !d
  %26:2 = func.call @asif_m64_two_prod(%24, %25) : (!d, !d) -> (!d, !d)
  %27 = stablehlo.constant dense<0x3d2348e4c44056f6> : !d
  %28 = stablehlo.constant dense<0x3caf48ad494ea3e9> : !d
  %29 = stablehlo.xor %28, %3 : !d
  %30 = func.call @soft_fma(%24, %29, %26#1) : (!d, !d, !d) -> !d
  %31 = func.call @soft_fma(%20, %27, %30) : (!d, !d, !d) -> !d
  %32:2 = func.call @asif_m64_fast_two_sum(%26#0, %31) : (!d, !d) -> (!d, !d)
  %33 = stablehlo.constant dense<127> : !w
  %34 = stablehlo.and %21, %33 : !w
  %35:2 = func.call @asif_m64_exp_core(%32#0, %32#1, %34) : (!d, !d, !w) -> (!d, !d)
  %36 = stablehlo.bitcast_convert %21 : (!w) -> !s
  %37 = stablehlo.constant dense<7> : !s
  %38 = stablehlo.shift_right_arithmetic %36, %37 : !s
  %39 = stablehlo.bitcast_convert %38 : (!s) -> !w
  %40 = stablehlo.constant dense<0x280000000000000> : !d
  %41 = stablehlo.constant dense<3> : !w
  %42:2 = func.call @asif_m64_power_round_1(%35#0, %35#1, %39, %arg0, %40, %41) : (!d, !d, !w, !d, !d, !w) -> (!b, !d)
  %43 = stablehlo.select %16, %17, %42#1 : !b, !d
  %44 = stablehlo.constant dense<true> : !b
  %45 = stablehlo.select %16, %44, %42#0 : !b, !b
  %46 = stablehlo.select %7, %14, %43 : !b, !d
  %47 = stablehlo.select %7, %44, %45 : !b, !b
  return %47, %46 : !b, !d
}

func.func private @asif_m64_log_exact_1(%arg0: !d, %arg1: !d, %arg2: !d, %arg3: !d, %arg4: !d, %arg5: !w) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x8000000000000000> : !d
  %1 = stablehlo.and %arg0, %0 : !d
  %2 = stablehlo.xor %arg0, %1 : !d
  %3 = stablehlo.xor %arg1, %1 : !d
  %4:3 = func.call @asif_m64_to_fix(%2, %3) : (!d, !d) -> (!d, !d, !w)
  %5 = stablehlo.constant dense<0> : !d
  %6:2 = func.call @u128_sub(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %7 = func.call @asif_m64_nearest(%6#0, %6#1, %4#2) : (!d, !d, !w) -> !d
  %8:2 = func.call @u128_add(%4#0, %4#1, %5, %4#0) : (!d, !d, !d, !d) -> (!d, !d)
  %9 = func.call @asif_m64_nearest(%8#0, %8#1, %4#2) : (!d, !d, !w) -> !d
  %10 = stablehlo.compare EQ, %7, %9, UNSIGNED : (!d, !d) -> !b
  %11 = stablehlo.add %1, %7 : !d
  %12:2 = func.call @asif_m64_mid(%7) : (!d) -> (!d, !w)
  %13 = stablehlo.constant dense<63> : !d
  %14 = stablehlo.shift_right_logical %1, %13 : !d
  %15 = stablehlo.convert %14 : (!d) -> !w
  %16 = stablehlo.constant dense<0> : !w
  %17 = stablehlo.subtract %16, %12#1 : !w
  %18 = stablehlo.constant dense<5> : !d
  %19 = stablehlo.shift_left %arg2, %18 : !d
  %20 = stablehlo.convert %arg3 : (!d) -> !w
  %21 = stablehlo.constant dense<1074> : !w
  %22 = stablehlo.subtract %20, %21 : !w
  %23:2 = func.call @asif_m64_ln_side_1(%15, %12#0, %17, %arg4, %arg5, %19, %22) : (!w, !d, !w, !d, !w, !d, !w) -> (!b, !w)
  %24 = stablehlo.compare EQ, %23#1, %15, UNSIGNED : (!w, !w) -> !b
  %25 = stablehlo.constant dense<1> : !d
  %26 = stablehlo.add %7, %25 : !d
  %27 = stablehlo.select %24, %26, %7 : !b, !d
  %28 = stablehlo.add %1, %27 : !d
  %29 = stablehlo.constant dense<true> : !b
  %30 = stablehlo.constant dense<false> : !b
  %31 = stablehlo.select %23#0, %29, %30 : !b, !b
  %32 = stablehlo.select %10, %11, %28 : !b, !d
  %33 = stablehlo.select %10, %29, %31 : !b, !b
  return %33, %32 : !b, !d
}

func.func private @as_if_log_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %11 = stablehlo.and %9#0, %10 : !d
  %12 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %13 = func.call @soft_mul(%11, %12) : (!d, !d) -> !d
  %14 = stablehlo.constant dense<0x3b80000000000000> : !d
  %15 = func.call @soft_lt(%14, %13) : (!d, !d) -> !b
  %16 = stablehlo.select %15, %14, %13 : !b, !d
  %17 = func.call @soft_sub(%9#1, %16) : (!d, !d) -> !d
  %18 = func.call @soft_add(%9#0, %17) : (!d, !d) -> !d
  %19 = func.call @soft_add(%9#1, %16) : (!d, !d) -> !d
  %20 = func.call @soft_add(%9#0, %19) : (!d, !d) -> !d
  %21 = func.call @soft_eq(%18, %20) : (!d, !d) -> !b
  %22 = stablehlo.constant dense<0> : !w
  %23:2 = func.call @asif_m64_log_exact_1(%9#0, %9#1, %8#0, %8#1, %7, %22) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %24 = stablehlo.select %21, %18, %23#1 : !b, !d
  %25 = stablehlo.constant dense<true> : !b
  %26 = stablehlo.select %21, %25, %23#0 : !b, !b
  %27 = stablehlo.select %6, %7, %24 : !b, !d
  %28 = stablehlo.select %6, %25, %26 : !b, !b
  %29 = stablehlo.select %3, %4, %27 : !b, !d
  %30 = stablehlo.select %3, %25, %28 : !b, !b
  return %30, %29 : !b, !d
}

func.func private @as_if_log2_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %6 = stablehlo.constant dense<0x10000000000000> : !d
  %7 = stablehlo.compare EQ, %5#0, %6, UNSIGNED : (!d, !d) -> !b
  %8 = stablehlo.constant dense<1074> : !d
  %9 = stablehlo.subtract %5#1, %8 : !d
  %10 = func.call @soft_of_i64(%9) : (!d) -> !d
  %11:2 = func.call @asif_m64_ln(%5#0, %5#1) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3ff71547652b82fe> : !d
  %13:2 = func.call @asif_m64_two_prod(%11#0, %12) : (!d, !d) -> (!d, !d)
  %14 = stablehlo.constant dense<0x3c7777d0ffda0d24> : !d
  %15 = func.call @soft_fma(%11#1, %12, %13#1) : (!d, !d, !d) -> !d
  %16 = func.call @soft_fma(%11#0, %14, %15) : (!d, !d, !d) -> !d
  %17 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %18 = stablehlo.and %13#0, %17 : !d
  %19 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %20 = func.call @soft_mul(%18, %19) : (!d, !d) -> !d
  %21 = stablehlo.constant dense<0x3b90000000000000> : !d
  %22 = func.call @soft_lt(%21, %20) : (!d, !d) -> !b
  %23 = stablehlo.select %22, %21, %20 : !b, !d
  %24 = func.call @soft_sub(%16, %23) : (!d, !d) -> !d
  %25 = func.call @soft_add(%13#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_add(%16, %23) : (!d, !d) -> !d
  %27 = func.call @soft_add(%13#0, %26) : (!d, !d) -> !d
  %28 = func.call @soft_eq(%25, %27) : (!d, !d) -> !b
  %29 = stablehlo.constant dense<0x200000000000000> : !d
  %30 = stablehlo.constant dense<1> : !w
  %31:2 = func.call @asif_m64_log_exact_1(%13#0, %16, %5#0, %5#1, %29, %30) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %32 = stablehlo.select %28, %25, %31#1 : !b, !d
  %33 = stablehlo.constant dense<true> : !b
  %34 = stablehlo.select %28, %33, %31#0 : !b, !b
  %35 = stablehlo.select %7, %10, %32 : !b, !d
  %36 = stablehlo.select %7, %33, %34 : !b, !b
  %37 = stablehlo.select %3, %4, %35 : !b, !d
  %38 = stablehlo.select %3, %33, %36 : !b, !b
  return %38, %37 : !b, !d
}

func.func private @as_if_log10_cr_1(%arg0: !d) -> (!b, !d) {
  %0 = stablehlo.constant dense<0x7fefffffffffffff> : !d
  %1 = stablehlo.constant dense<1> : !d
  %2 = stablehlo.subtract %arg0, %1 : !d
  %3 = stablehlo.compare LE, %0, %2, UNSIGNED : (!d, !d) -> !b
  %4 = func.call @asif_m64_log_special(%arg0) : (!d) -> !d
  %5 = stablehlo.constant dense<0x3ff0000000000000> : !d
  %6 = stablehlo.compare EQ, %arg0, %5, UNSIGNED : (!d, !d) -> !b
  %7 = stablehlo.constant dense<0> : !d
  %8:2 = func.call @asif_m64_normalize(%arg0) : (!d) -> (!d, !d)
  %9:2 = func.call @asif_m64_ln(%8#0, %8#1) : (!d, !d) -> (!d, !d)
  %10 = stablehlo.constant dense<0x3fdbcb7b1526e50e> : !d
  %11:2 = func.call @asif_m64_two_prod(%9#0, %10) : (!d, !d) -> (!d, !d)
  %12 = stablehlo.constant dense<0x3c695355baaafad3> : !d
  %13 = func.call @soft_fma(%9#1, %10, %11#1) : (!d, !d, !d) -> !d
  %14 = func.call @soft_fma(%9#0, %12, %13) : (!d, !d, !d) -> !d
  %15 = stablehlo.constant dense<0x7fffffffffffffff> : !d
  %16 = stablehlo.and %11#0, %15 : !d
  %17 = stablehlo.constant dense<0x3bf0000000000000> : !d
  %18 = func.call @soft_mul(%16, %17) : (!d, !d) -> !d
  %19 = stablehlo.constant dense<0x3b80000000000000> : !d
  %20 = func.call @soft_lt(%19, %18) : (!d, !d) -> !b
  %21 = stablehlo.select %20, %19, %18 : !b, !d
  %22 = func.call @soft_sub(%14, %21) : (!d, !d) -> !d
  %23 = func.call @soft_add(%11#0, %22) : (!d, !d) -> !d
  %24 = func.call @soft_add(%14, %21) : (!d, !d) -> !d
  %25 = func.call @soft_add(%11#0, %24) : (!d, !d) -> !d
  %26 = func.call @soft_eq(%23, %25) : (!d, !d) -> !b
  %27 = stablehlo.constant dense<0x280000000000000> : !d
  %28 = stablehlo.constant dense<3> : !w
  %29:2 = func.call @asif_m64_log_exact_1(%11#0, %14, %8#0, %8#1, %27, %28) : (!d, !d, !d, !d, !d, !w) -> (!b, !d)
  %30 = stablehlo.select %26, %23, %29#1 : !b, !d
  %31 = stablehlo.constant dense<true> : !b
  %32 = stablehlo.select %26, %31, %29#0 : !b, !b
  %33 = stablehlo.select %6, %7, %30 : !b, !d
  %34 = stablehlo.select %6, %31, %32 : !b, !b
  %35 = stablehlo.select %3, %4, %33 : !b, !d
  %36 = stablehlo.select %3, %31, %34 : !b, !b
  return %36, %35 : !b, !d
}
