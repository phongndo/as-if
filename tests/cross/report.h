/* Self-contained probes for native builds and freestanding RV64 and AArch64 Linux ELFs.
 * The emulated tests need no target libc or cross sysroot. */
#pragma once
#include <stddef.h>
#include <stdint.h>

#ifdef ASIF_FREESTANDING
static long sys(long nr, long fd, const char *p, long n) {
#ifdef __aarch64__
    register long x0 asm("x0") = fd;
    register long x1 asm("x1") = (long)p;
    register long x2 asm("x2") = n;
    register long x8 asm("x8") = nr;
    asm volatile("svc 0" : "+r"(x0) : "r"(x1), "r"(x2), "r"(x8) : "memory");
    return x0;
#else
    register long a0 asm("a0") = fd;
    register long a1 asm("a1") = (long)p;
    register long a2 asm("a2") = n;
    register long a7 asm("a7") = nr;
    asm volatile("ecall" : "+r"(a0) : "r"(a1), "r"(a2), "r"(a7) : "memory");
    return a0;
#endif
}
static int run(void);
__attribute__((noreturn)) void _start(void) {
    sys(93, run(), 0, 0);
    __builtin_unreachable();
}
static void emit(const char *p, int n) {
    while (n > 0) {
        long k = sys(64, 1, p, n);
        if (k <= 0) sys(93, 2, 0, 0);
        p += k;
        n -= (int)k;
    }
}
#else
#include <stdio.h>
#include <stdlib.h>
static int run(void);
int main(void) { return run(); }
static void emit(const char *p, int n) {
    if (fwrite(p, 1, n, stdout) != (size_t)n) exit(2);
}
#endif

static inline void word(uint32_t v, char last) {
    char buf[9];
    for (int i = 7; i >= 0; i--, v >>= 4) buf[i] = "0123456789abcdef"[v & 15];
    buf[8] = last;
    emit(buf, 9);
}
static inline float value(uint32_t u) {
    float x;
    __builtin_memcpy(&x, &u, 4);
    return x;
}
static inline uint32_t bits(float x) {
    uint32_t u;
    __builtin_memcpy(&u, &x, 4);
    return u;
}
