; The first block returns. LLVM's verifier permits this second block,
; including a use before definition inside a cycle. A walk that counts
; the same division twice can attempt replaceAllUsesWith itself.
define float @dead(float %x) {
entry:
  ret float %x

dead:
  %q = fdiv float 4.0, %r
  %r = fdiv float 4.0, %q
  ret float %r
}
