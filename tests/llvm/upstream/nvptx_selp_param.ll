; The choice between two parameters, for docs/upstream/llvm-nvptx-selp-param.md. This is what Clang
; makes of nvptx_selp_param.c, without the attributes.
target datalayout = "e-p6:32:32-i64:64-i128:128-i256:256-v16:16-v32:32-n16:32:64"
target triple = "nvptx64-nvidia-cuda"

define i64 @word(i64 %p, i64 %q, i32 %c) {
  %z = icmp eq i32 %c, 0
  %r = select i1 %z, i64 %q, i64 %p
  ret i64 %r
}
