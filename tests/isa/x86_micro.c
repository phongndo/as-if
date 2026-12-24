/* Runs single x86-64 instructions on the CPU and prints the state before and after.
 *
 * A line on stdin is `code seed mxcsr input`. `code` is one instruction in hex. The seed gives all
 * registers, flags and 512 bytes of memory by the function `word`, and `input` changes some of them:
 * a list of `n=word` for a register and `@a=word` for 8 bytes at an address, or `-`. The numbers of
 * the registers are those of AsIf/X86/MicroRegs.lean. The output is the line with
 * ` sum rip mxcsr output`: a checksum of the input state, the address after the instruction or
 * `fault`, MXCSR, and everything that changed.
 *
 * A signal handler puts the state into the context that the kernel restores, and the instruction
 * runs alone: all other bytes of its page are `int3`, so the next address, wherever it is, traps
 * into the handler, which reads the whole state from the context. */
#define _GNU_SOURCE
#include <inttypes.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <ucontext.h>
#include <unistd.h>

#define CODE 0x10000000u
#define CODE_SIZE 0x200000u
#define SLOT (CODE + 0x100000u)
#define DATA 0x20000000u /* 4 KiB to read and write, then 4 KiB to read */
#define PAGE 4096u
#define WINDOW 64 /* words of memory that depend on the seed */

enum { REGS = 85, LANES = 16, FLAGS = 80 };

static uint64_t mix(uint64_t z) {
    z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
    return z ^ (z >> 31);
}

static const uint64_t doubles[16] = {
    0, 1, 0xfffffffffffff, 0x10000000000000, 0x3ff0000000000000, 0x3ff0000000000001,
    0x3fe0000000000000, 0x4008000000000000, 0x7fefffffffffffff, 0x7ff0000000000000,
    0x7ff8000000000005, 0x7ff0000000000007, 0x3ca0000000000000, 0x41dfffffffc00000,
    0x43e0000000000000, 0x3fefffffffffffff};
static const uint64_t floats[16] = {
    0, 1, 0x7fffff, 0x800000, 0x3f800000, 0x3f800001, 0x3f000000, 0x40400000,
    0x7f7fffff, 0x7f800000, 0x7fc00005, 0x7f800007, 0x33800000, 0x4effffff, 0x4f000000, 0x3f7fffff};

static uint64_t float_exp(uint64_t r) {
    return r % 16 < 8 ? 124 + r % 8 : 127 + (r >> 4) % 40;
}

static uint64_t base(uint64_t seed, uint64_t k) {
    uint64_t h = mix(seed + (k + 1) * UINT64_C(0x9e3779b97f4a7c15)), g = mix(h), r = h >> 3;
    uint64_t sign = g & UINT64_C(0x8000000000000000), man = g & UINT64_C(0xfffffffffffff);
    switch (h % 8) {
    case 0: return g;
    case 1: return sign | (1020 + r % 8) << 52 | man;
    case 2: return sign ^ doubles[r % 16];
    case 3:
        return (g & UINT64_C(0x807fffff807fffff)) | float_exp(r) << 23 | float_exp(r >> 12) << 55;
    case 4:
        return (g & UINT64_C(0x8000000080000000)) ^ floats[r % 16] ^ floats[(r >> 4) % 16] << 32;
    case 5: {
        uint64_t p = UINT64_C(1) << g % 64;
        switch (r % 4) {
        case 0: return g % 17 - 8;
        case 1: return p;
        case 2: return p - 1;
        default: return ~p;
        }
    }
    case 6:
        return sign | (993 + r % 61) << 52 | (g & UINT64_C(0xfffffe0000000)) | (h >> 9 & 1) << 28;
    default: return sign | (1023 + r % 70) << 52 | man;
    }
}

/* One word in eight is a copy of another one, give or take 1. */
static uint64_t word(uint64_t seed, uint64_t k) {
    uint64_t h = mix(seed + (k + 1) * UINT64_C(0x9e3779b97f4a7c15));
    return h >> 61 == 0 ? base(seed, (h >> 40) % 80) + (h >> 58) % 3 - 1 : base(seed, k);
}

struct state {
    uint64_t reg[REGS];
    uint64_t rip;
    uint32_t mxcsr;
    int fault;
};

static struct state in, out;
static uint64_t mem_in[PAGE / 4]; /* both pages */
static gregset_t host_regs;
static unsigned char host_fp[16384];
static size_t fp_size;
static volatile sig_atomic_t running;

/* The order of ModR/M. */
static const int gpr[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI, REG_RDI,
                            REG_R8,  REG_R9,  REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15};
static const int flag_bit[5] = {0, 6, 7, 11, 2}; /* CF ZF SF OF PF */

static _Noreturn void die(const char *s) {
    fprintf(stderr, "x86_micro: %s\n", s);
    exit(EXIT_FAILURE);
}

/* The XSAVE area in a signal frame has the standard format (SDM volume 1, section 13.4): MXCSR at
 * 24, xmm at 160, XSTATE_BV at 512, and the upper halves of ymm at 576. The kernel gives its size
 * in the software-reserved bytes from 464 on. */
static void on_signal(int sig, siginfo_t *info, void *context) {
    (void)info;
    ucontext_t *uc = context;
    unsigned char *fp = (unsigned char *)uc->uc_mcontext.fpregs;
    uint64_t *bv = (uint64_t *)(fp + 512);
    if (sig == SIGUSR1) {
        uint32_t magic;
        memcpy(&magic, fp + 464, 4);
        uint32_t size;
        memcpy(&size, fp + 480, 4);
        if (magic != 0x46505853u || size < 832 || size > sizeof host_fp) abort();
        fp_size = size;
        memcpy(host_regs, uc->uc_mcontext.gregs, sizeof host_regs);
        memcpy(host_fp, fp, fp_size);
        *bv |= 7;
        for (int i = 0; i < 16; i++) {
            uc->uc_mcontext.gregs[gpr[i]] = (greg_t)in.reg[i];
            memcpy(fp + 160 + 16 * i, &in.reg[LANES + 4 * i], 16);
            memcpy(fp + 576 + 16 * i, &in.reg[LANES + 4 * i + 2], 16);
        }
        memcpy(fp + 24, &in.mxcsr, 4);
        uint64_t fl = (uint64_t)uc->uc_mcontext.gregs[REG_EFL];
        for (int i = 0; i < 5; i++)
            fl = (fl & ~(UINT64_C(1) << flag_bit[i])) | in.reg[FLAGS + i] << flag_bit[i];
        uc->uc_mcontext.gregs[REG_EFL] = (greg_t)fl;
        uc->uc_mcontext.gregs[REG_RIP] = SLOT;
        running = 1;
        return;
    }
    if (!running) {
        signal(sig, SIG_DFL);
        return;
    }
    running = 0;
    uint64_t rip = (uint64_t)uc->uc_mcontext.gregs[REG_RIP];
    /* A page fault elsewhere comes from the next fetch, after a jump to a page without code. */
    int fetch = sig == SIGSEGV && rip != SLOT;
    out.fault = sig != SIGTRAP && !fetch;
    for (int i = 0; i < 16; i++) {
        out.reg[i] = (uint64_t)uc->uc_mcontext.gregs[gpr[i]];
        /* A clear bit in XSTATE_BV means that the component is zero. */
        memset(&out.reg[LANES + 4 * i], 0, 32);
        if (*bv & 2) memcpy(&out.reg[LANES + 4 * i], fp + 160 + 16 * i, 16);
        if (*bv & 4) memcpy(&out.reg[LANES + 4 * i + 2], fp + 576 + 16 * i, 16);
    }
    uint64_t fl = (uint64_t)uc->uc_mcontext.gregs[REG_EFL];
    for (int i = 0; i < 5; i++) out.reg[FLAGS + i] = fl >> flag_bit[i] & 1;
    memcpy(&out.mxcsr, fp + 24, 4);
    out.rip = fetch ? rip : rip - 1;
    memcpy(uc->uc_mcontext.gregs, host_regs, sizeof host_regs);
    memcpy(fp, host_fp, fp_size);
}

static void *map(uint32_t at, size_t size, int prot) {
    void *p = mmap((void *)(uintptr_t)at, size, prot,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0);
    if (p != (void *)(uintptr_t)at) die("mmap");
    return p;
}

int main(void) {
    unsigned char *code = map(CODE, CODE_SIZE, PROT_READ | PROT_WRITE);
    memset(code, 0xcc, CODE_SIZE);
    uint64_t *data = map(DATA, 2 * PAGE, PROT_READ | PROT_WRITE);
    static unsigned char stack[1 << 16];
    stack_t alt = {.ss_sp = stack, .ss_size = sizeof stack};
    if (sigaltstack(&alt, NULL)) die("sigaltstack");
    struct sigaction sa = {.sa_sigaction = on_signal, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigfillset(&sa.sa_mask);
    static const int signals[] = {SIGUSR1, SIGTRAP, SIGSEGV, SIGBUS, SIGFPE, SIGILL};
    for (size_t i = 0; i < sizeof signals / sizeof *signals; i++)
        if (sigaction(signals[i], &sa, NULL)) die("sigaction");

    static char line[1 << 16];
    while (fgets(line, sizeof line, stdin)) {
        size_t len = strcspn(line, "\n");
        line[len] = 0;
        if (len == 0 || line[0] == '#') {
            puts(line);
            continue;
        }
        char *p = line;
        unsigned char ins[16];
        unsigned n = 0, byte;
        while (n < 16 && sscanf(p, "%2x", &byte) == 1 && *p != ' ') ins[n++] = (unsigned char)byte, p += 2;
        uint64_t seed;
        int used;
        if (n == 0 || n > 15 || sscanf(p, " %" SCNx64 " %" SCNx32 " %n", &seed, &in.mxcsr, &used) != 2)
            die(line);
        p += used;
        if (in.mxcsr & 0xffff0000u) die("MXCSR");

        for (int k = 0; k < FLAGS; k++) in.reg[k] = word(seed, (uint64_t)k);
        for (int i = 0; i < 5; i++) in.reg[FLAGS + i] = word(seed, FLAGS) >> i & 1;
        memset(mem_in, 0, sizeof mem_in);
        for (int k = 0; k < WINDOW; k++) mem_in[k] = word(seed, 128 + (uint64_t)k);
        while (*p && *p != '-') {
            uint64_t v;
            unsigned r;
            if (*p == '@') {
                if (sscanf(p, "@%x=%" SCNx64 "%n", &r, &v, &used) != 2) die(line);
                if (r < DATA || r - DATA > 8 * WINDOW - 8) die("address");
                memcpy((unsigned char *)mem_in + (r - DATA), &v, 8);
            } else {
                if (sscanf(p, "%u=%" SCNx64 "%n", &r, &v, &used) != 2 || r >= REGS) die(line);
                in.reg[r] = v;
            }
            p += used;
            if (*p == ',') p++;
        }
        uint64_t sum = 0;
        for (int k = 0; k < REGS; k++) sum = mix(sum ^ in.reg[k]);
        for (int k = 0; k < WINDOW; k++) sum = mix(sum ^ mem_in[k]);

        if (mprotect((char *)data + PAGE, PAGE, PROT_READ | PROT_WRITE)) die("mprotect");
        memcpy(data, mem_in, 2 * PAGE);
        if (mprotect((char *)data + PAGE, PAGE, PROT_READ)) die("mprotect");
        /* The code is not writable while it runs, as `fetch` in the model requires. */
        if (mprotect(code, CODE_SIZE, PROT_READ | PROT_WRITE)) die("mprotect");
        memcpy(code + (SLOT - CODE), ins, n);
        if (mprotect(code, CODE_SIZE, PROT_READ | PROT_EXEC)) die("mprotect");
        if (syscall(SYS_tgkill, getpid(), gettid(), SIGUSR1)) die("tgkill");
        if (mprotect(code, CODE_SIZE, PROT_READ | PROT_WRITE)) die("mprotect");
        memset(code + (SLOT - CODE), 0xcc, n);

        printf("%s %" PRIx64 " ", line, sum);
        if (out.fault) {
            printf("fault %" PRIx32 " -\n", in.mxcsr);
            continue;
        }
        printf("%" PRIx64 " %" PRIx32 " ", out.rip, out.mxcsr);
        const char *sep = "";
        for (int k = 0; k < REGS; k++)
            if (out.reg[k] != in.reg[k]) printf("%s%d=%" PRIx64, sep, k, out.reg[k]), sep = ",";
        for (unsigned k = 0; k < 2 * PAGE / 8; k++)
            if (data[k] != mem_in[k])
                printf("%s@%x=%" PRIx64, sep, DATA + 8 * k, data[k]), sep = ",";
        puts(*sep ? "" : "-");
    }
    return ferror(stdin) || fflush(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
