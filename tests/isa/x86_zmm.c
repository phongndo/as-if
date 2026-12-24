/* Runs single instructions on a CPU with AVX-512 and prints the state before and after, for the
 * forms that the tiles of q4_columns.h need and x86_isa.S does not have.
 *
 * A line on stdin is `code seed input`. `code` is one instruction in hex, which does not jump. The
 * seed gives the state by the function `word`, and `input` changes some of it: a list of `n=word`, or
 * `-`. The numbers are 0 to 15 for the general registers, 16 for the flags (bits CF ZF SF OF PF),
 * 17 + 8*z + q for quarter-line q of zmm z, and 273 + k for word k of the memory at DATA, of which the
 * first half can be written. The output is the line with ` sum result`: a checksum of the input
 * state, and a list of what has changed, `-` for nothing, or `fault`. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define CODE 0x10000000u
#define DATA 0x20000000u
#define PAGE 4096u
enum { FLAGS = 16, ZMM = 17, MEM = 273, WINDOW = 64, WORDS = MEM + WINDOW };

struct state {
    uint64_t gpr[16], flags, zmm[256];
};
struct state asif_in, asif_out;
uint64_t asif_host_rsp, asif_slot = CODE;

/* All registers from asif_in, the instruction at CODE, and all registers to asif_out. Between the
 * loads and the stores nothing but the instruction changes a flag. */
void asif_run(void);
void asif_back(void);
__asm__(".text\n"
        ".globl asif_run\n"
        "asif_run:\n"
        "  push %rbx\n  push %rbp\n  push %r12\n  push %r13\n  push %r14\n  push %r15\n"
        "  mov %rsp, asif_host_rsp(%rip)\n"
        "  lea asif_in(%rip), %rax\n"
        "  .irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
        "  vmovdqu64 136+64*\\i(%rax), %zmm\\i\n"
        "  .endr\n"
        "  push 128(%rax)\n  popf\n"
        "  mov 8(%rax), %rcx\n  mov 16(%rax), %rdx\n  mov 24(%rax), %rbx\n  mov 32(%rax), %rsp\n"
        "  mov 40(%rax), %rbp\n  mov 48(%rax), %rsi\n  mov 56(%rax), %rdi\n"
        "  .irp i,8,9,10,11,12,13,14,15\n"
        "  mov 8*\\i(%rax), %r\\i\n"
        "  .endr\n"
        "  mov (%rax), %rax\n"
        "  jmp *asif_slot(%rip)\n"
        ".globl asif_back\n"
        "asif_back:\n"
        "  mov %rax, asif_out(%rip)\n"
        "  lea asif_out(%rip), %rax\n"
        "  mov %rcx, 8(%rax)\n  mov %rdx, 16(%rax)\n  mov %rbx, 24(%rax)\n  mov %rsp, 32(%rax)\n"
        "  mov %rbp, 40(%rax)\n  mov %rsi, 48(%rax)\n  mov %rdi, 56(%rax)\n"
        "  .irp i,8,9,10,11,12,13,14,15\n"
        "  mov %r\\i, 8*\\i(%rax)\n"
        "  .endr\n"
        "  .irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
        "  vmovdqu64 %zmm\\i, 136+64*\\i(%rax)\n"
        "  .endr\n"
        "  mov asif_host_rsp(%rip), %rsp\n"
        "  pushf\n  pop 128(%rax)\n"
        "  vzeroupper\n"
        "  pop %r15\n  pop %r14\n  pop %r13\n  pop %r12\n  pop %rbp\n  pop %rbx\n"
        "  ret\n");

static uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

/* Half of the words are any bits. The others are small numbers, single bits, and words next to them,
 * in 64 bits or in both halves. */
static uint64_t word(uint64_t seed, uint64_t k) {
    uint64_t h = mix(seed + (k + 1) * UINT64_C(0x9e3779b97f4a7c15)), g = mix(h);
    uint64_t p = UINT64_C(1) << g % 64, q = UINT64_C(1) << g % 32 | UINT64_C(1) << (g >> 8) % 32 << 32;
    switch (h % 8) {
    case 0: return g >> 16 & 15;
    case 1: return p;
    case 2: return p - 1;
    case 3: return h & 8 ? q : ~q;
    default: return g;
    }
}

static const int flag_bit[5] = {0, 6, 7, 11, 2}; /* CF ZF SF OF PF */
static sigjmp_buf escape;

static void on_signal(int sig) { siglongjmp(escape, sig); }

static _Noreturn void die(const char *s) {
    fprintf(stderr, "x86_zmm: %s\n", s);
    exit(EXIT_FAILURE);
}

static void *map(uint32_t at, size_t size) {
    void *p = mmap((void *)(uintptr_t)at, size, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p != (void *)(uintptr_t)at) die("mmap");
    return p;
}

int main(void) {
    unsigned char *code = map(CODE, PAGE);
    uint64_t *data = map(DATA, 2 * PAGE);
    static unsigned char stack[1 << 16];
    stack_t alt = {.ss_sp = stack, .ss_size = sizeof stack};
    if (sigaltstack(&alt, NULL)) die("sigaltstack");
    struct sigaction sa = {.sa_handler = on_signal, .sa_flags = SA_ONSTACK};
    static const int signals[] = {SIGSEGV, SIGBUS, SIGILL, SIGTRAP, SIGFPE};
    for (size_t i = 0; i < sizeof signals / sizeof *signals; i++)
        if (sigaction(signals[i], &sa, NULL)) die("sigaction");

    static char line[1 << 14];
    static uint64_t in[WORDS], out[WORDS];
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\n")] = 0;
        char *p = line;
        unsigned char ins[16];
        unsigned n = 0, byte;
        while (n < 16 && *p != ' ' && sscanf(p, "%2x", &byte) == 1) ins[n++] = (unsigned char)byte, p += 2;
        uint64_t seed;
        int used;
        if (n == 0 || n > 15 || sscanf(p, " %" SCNx64 " %n", &seed, &used) != 1) die(line);
        p += used;
        for (int k = 0; k < WORDS; k++) in[k] = word(seed, (uint64_t)k);
        in[FLAGS] &= 31;
        while (*p && *p != '-') {
            uint64_t v;
            unsigned r;
            if (sscanf(p, "%u=%" SCNx64 "%n", &r, &v, &used) != 2 || r >= WORDS) die(line);
            in[r] = v;
            p += used;
            if (*p == ',') p++;
        }
        uint64_t sum = 0;
        for (int k = 0; k < WORDS; k++) sum = mix(sum ^ in[k]);

        memcpy(asif_in.gpr, in, sizeof asif_in.gpr);
        memcpy(asif_in.zmm, in + ZMM, sizeof asif_in.zmm);
        asif_in.flags = 0x202;
        for (int i = 0; i < 5; i++) asif_in.flags |= (in[FLAGS] >> i & 1) << flag_bit[i];
        if (mprotect(data, 2 * PAGE, PROT_READ | PROT_WRITE)) die("mprotect");
        memset(data, 0, 2 * PAGE);
        /* The window lies across the end of the page that can be written. */
        memcpy(data + PAGE / 8 - WINDOW / 2, in + MEM, 8 * WINDOW);
        if (mprotect((char *)data + PAGE, PAGE, PROT_READ)) die("mprotect");
        if (mprotect(code, PAGE, PROT_READ | PROT_WRITE)) die("mprotect");
        memset(code, 0xcc, PAGE);
        memcpy(code, ins, n);
        uint64_t back = (uint64_t)(uintptr_t)asif_back;
        memcpy(code + n, "\xff\x25\0\0\0\0", 6); /* jmp *0(%rip) */
        memcpy(code + n + 6, &back, 8);
        if (mprotect(code, PAGE, PROT_READ | PROT_EXEC)) die("mprotect");

        int sig = sigsetjmp(escape, 1);
        if (sig == 0) asif_run();
        printf("%s %" PRIx64 " ", line, sum);
        if (sig == SIGSEGV || sig == SIGBUS) {
            puts("fault");
            continue;
        }
        if (sig) die(line);
        memcpy(out, asif_out.gpr, sizeof asif_out.gpr);
        memcpy(out + ZMM, asif_out.zmm, sizeof asif_out.zmm);
        out[FLAGS] = 0;
        for (int i = 0; i < 5; i++) out[FLAGS] |= (asif_out.flags >> flag_bit[i] & 1) << i;
        memcpy(out + MEM, data + PAGE / 8 - WINDOW / 2, 8 * WINDOW);
        for (unsigned k = 0; k < 2 * PAGE / 8; k++)
            if ((k < PAGE / 8 - WINDOW / 2 || k >= PAGE / 8 + WINDOW / 2) && data[k]) die("memory");
        const char *sep = "";
        for (int k = 0; k < WORDS; k++)
            if (out[k] != in[k]) printf("%s%d=%" PRIx64, sep, k, out[k]), sep = ",";
        puts(*sep ? "" : "-");
    }
    return ferror(stdin) || fflush(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
