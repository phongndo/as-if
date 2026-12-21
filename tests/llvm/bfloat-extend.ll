; llc 23.1.5 -O2 -mcpu=znver5 -filetype=obj
; A defined BF16 0001 must widen to 00010000. On the 9950X the
; plain function does, the four variants with freeze return 00000000.
; Retyping the freeze or moving it past the extension was insufficient.
; See bfloat-pack.ll and bfloat-load.ll for related vector failures.
define void @bf_1_plain(ptr %out, ptr %in) {
  %src = load bfloat, ptr %in, align 2
  %s = fpext bfloat %src to float
  store float %s, ptr %out, align 4
  ret void
}

define void @bf_1_frozen(ptr %out, ptr %in) {
  %src = load bfloat, ptr %in, align 2
  %f = freeze bfloat %src
  %s = fpext bfloat %f to float
  store float %s, ptr %out, align 4
  ret void
}

define void @bf_1_int(ptr %out, ptr %in) {
  %src = load bfloat, ptr %in, align 2
  %i = bitcast bfloat %src to i16
  %n = freeze i16 %i
  %f = bitcast i16 %n to bfloat
  %s = fpext bfloat %f to float
  store float %s, ptr %out, align 4
  ret void
}

define void @bf_1_widen(ptr %out, ptr %in) {
  %src = load bfloat, ptr %in, align 2
  %w = fpext bfloat %src to float
  %s = freeze float %w
  store float %s, ptr %out, align 4
  ret void
}

define void @bf_1_pp(ptr %out, ptr %in) {
  %j = load i16, ptr %in, align 2
  %k = freeze i16 %j
  %f = bitcast i16 %k to bfloat
  %s = fpext bfloat %f to float
  store float %s, ptr %out, align 4
  ret void
}
