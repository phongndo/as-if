/* Run single A64 instructions on Apple silicon and print the whole state that each one changes.
 *
 * The kernel loads all registers when a signal handler returns, and a trap after the instruction
 * gives them all back. So no register is lost to the harness: X0 to X30, SP, V0 to V31, NZCV and
 * FPCR are set and compared. Only X18 stays 0, because macOS clears it at every trap. An
 * instruction may fault, and a branch may go anywhere: the program counter of the next trap or
 * fault tells where.
 *
 * Input lines (tests/isa/arm_micro.py writes them):
 *   G v...  F v...                       tables of values for general registers and for V halves
 *   T off word seed fpcr nzcv [r=v]...   one test. Register r (0-30 X, 31 SP, 32-95 halves of V)
 *                                        gets v, and the others values from the tables or the seed
 * Output: the line, then
 *   > pc nzcv [r=v]... [m<j>=v]...       the registers and memory words that differ from the input
 *   > fault                              the instruction did not complete
 * All numbers are hexadecimal, but r and j are decimal. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/sysctl.h>
#include <sys/ucontext.h>
#include <unistd.h>
#include <libkern/OSCacheControl.h>

#define CODE 0x200000000000ull /* where the program is loaded, above the ranges that macOS keeps */
#define SPAN 0x10000000ull     /* no memory around it but its own */
#define SIZE 0x100000ull
#define PAGE 0x4000ull
#define DATA 0x210000000000ull /* the last WORDS words of this page are the test memory */
#define WORDS 64
/* The program is full of breakpoints. They count, so a load from the program shows its address. */
#define FILL(off) (0xd4200000u + (uint32_t)((off) / 4 % 4096 * 32))

typedef struct { uint64_t off, seed, fpcr; uint32_t word, nzcv, set, sets; } test;
typedef struct { uint64_t r[96], mem[WORDS], pc, fpcr; uint32_t nzcv; int sig; } state;
typedef struct { uint32_t r; uint64_t v; } pair;

static test *tests;
static pair *pairs;
static char **lines;
static size_t count, npairs;
static uint64_t table[2][256];
static uint64_t sizes[2];
static uint64_t *const data = (uint64_t *)(DATA + PAGE - 8 * WORDS);

static uint64_t mix(uint64_t seed, uint64_t i) {
    uint64_t z = seed + (i + 1) * 0x9e3779b97f4a7c15ull;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ z >> 27) * 0x94d049bb133111ebull;
    return z ^ z >> 31;
}

/* Three of four values are from a table. */
static uint64_t value(uint64_t seed, uint64_t i) {
    uint64_t r = mix(seed, i);
    int k = i >= 32;
    return r >> 62 ? table[k][r % sizes[k]] : mix(seed, i + 512);
}

static void input(const test *t, state *s) {
    for (int i = 0; i < 96; i++) s->r[i] = value(t->seed, i);
    for (int i = 0; i < WORDS; i++) s->mem[i] = value(t->seed, 128 + i);
    for (uint32_t i = 0; i < t->sets; i++) s->r[pairs[t->set + i].r] = pairs[t->set + i].v;
    s->r[18] = 0; /* macOS clears it at every trap. */
    s->pc = CODE + t->off;
    s->fpcr = t->fpcr;
    s->nzcv = t->nzcv;
}

static state before, after;
static size_t cur = (size_t)-1;
static struct __darwin_mcontext64 home;
static uint32_t *last;

static void place(const test *t) {
    uint32_t *p = (uint32_t *)(CODE + t->off);
    if (p == last && *p == t->word) return;
    if (mprotect((void *)CODE, SIZE, PROT_READ | PROT_WRITE)) abort();
    if (last) *last = FILL((uint64_t)last - CODE);
    *p = t->word;
    if (mprotect((void *)CODE, SIZE, PROT_READ | PROT_EXEC)) abort();
    sys_icache_invalidate(p, 4);
    if (last) sys_icache_invalidate(last, 4);
    last = p;
}

static void report(int sig) {
    printf("%s >", lines[cur]);
    if (sig == SIGILL) { printf(" illegal\n"); return; }
    if (sig != SIGTRAP && after.pc == before.pc) {
        /* A branch to itself traps nowhere, so this is a fault of the instruction. */
        printf(" fault\n");
        return;
    }
    if (after.fpcr != before.fpcr) printf(" fpcr=%llx", after.fpcr);
    printf(" %llx %x", after.pc - CODE, after.nzcv);
    for (int i = 0; i < 96; i++) if (after.r[i] != before.r[i]) printf(" %d=%llx", i, after.r[i]);
    for (int i = 0; i < WORDS; i++)
        if (after.mem[i] != before.mem[i]) printf(" m%d=%llx", i, after.mem[i]);
    putchar('\n');
}

static void handler(int sig, siginfo_t *info, void *context) {
    (void)info;
    struct __darwin_mcontext64 *c = ((ucontext_t *)context)->uc_mcontext;
    if (cur == (size_t)-1) home = *c;
    else {
        for (int i = 0; i < 29; i++) after.r[i] = c->__ss.__x[i];
        after.r[29] = c->__ss.__fp;
        after.r[30] = c->__ss.__lr;
        after.r[31] = c->__ss.__sp;
        memcpy(after.r + 32, c->__ns.__v, 512);
        memcpy(after.mem, data, sizeof after.mem);
        after.pc = c->__ss.__pc;
        after.nzcv = c->__ss.__cpsr >> 28;
        after.fpcr = c->__ns.__fpcr;
        report(sig);
    }
    if (++cur == count) {
        *c = home;
        c->__ss.__pc += 4;
        return;
    }
    if (cur % 4096 == 0) alarm(30); /* An instruction that never traps ends the program. */
    const test *t = &tests[cur];
    input(t, &before);
    place(t);
    for (int i = 0; i < 29; i++) c->__ss.__x[i] = before.r[i];
    c->__ss.__fp = before.r[29];
    c->__ss.__lr = before.r[30];
    c->__ss.__sp = before.r[31];
    memcpy(c->__ns.__v, before.r + 32, 512);
    memcpy(data, before.mem, sizeof before.mem);
    c->__ss.__pc = before.pc;
    c->__ss.__cpsr = (c->__ss.__cpsr & 0x0fffffffu) | before.nzcv << 28;
    c->__ns.__fpcr = (uint32_t)before.fpcr;
}

static void *reserve(uint64_t a, uint64_t n, int prot) {
    void *p = mmap((void *)a, n, prot, MAP_PRIVATE | MAP_ANON | MAP_FIXED, -1, 0);
    if (p != (void *)a) { perror("mmap"); exit(1); }
    return p;
}

int main(void) {
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    char cpu[128] = "?", os[64] = "?";
    size_t n = sizeof cpu;
    sysctlbyname("machdep.cpu.brand_string", cpu, &n, 0, 0);
    n = sizeof os;
    sysctlbyname("kern.osproductversion", os, &n, 0, 0);
    printf("# %s, macOS %s, FPCR on entry %llx\n", cpu, os, fpcr);

    char *line = 0;
    size_t room = 0, most = 0, pmost = 0;
    ssize_t len;
    while ((len = getline(&line, &room, stdin)) > 0) {
        if (line[len-1] == '\n') line[len-1] = 0;
        char *p = line + 1, *e;
        if (*line == 'G' || *line == 'F') {
            int k = *line == 'F';
            if (sizes[k]) { fprintf(stderr, "a second table %c\n", *line); return 2; }
            for (;;) {
                uint64_t v = strtoull(p, &e, 16);
                if (e == p) break;
                if (sizes[k] == 256) exit(2);
                table[k][sizes[k]++] = v;
                p = e;
            }
            puts(line);
        } else if (*line == 'T') {
            if (count == most) {
                most = 2 * most + 1024;
                tests = realloc(tests, most * sizeof *tests);
                lines = realloc(lines, most * sizeof *lines);
            }
            test *t = &tests[count];
            lines[count++] = strdup(line);
            t->off = strtoull(p, &p, 16);
            t->word = (uint32_t)strtoull(p, &p, 16);
            t->seed = strtoull(p, &p, 16);
            t->fpcr = strtoull(p, &p, 16);
            t->nzcv = (uint32_t)strtoull(p, &p, 16);
            t->set = (uint32_t)npairs;
            for (;;) {
                unsigned long r = strtoul(p, &e, 10);
                if (e == p) break;
                if (*e != '=' || r >= 96) { fprintf(stderr, "bad line %s\n", line); return 2; }
                if (npairs == pmost) {
                    pmost = 2 * pmost + 1024;
                    pairs = realloc(pairs, pmost * sizeof *pairs);
                }
                pairs[npairs++] = (pair){(uint32_t)r, strtoull(e + 1, &p, 16)};
            }
            t->sets = (uint32_t)npairs - t->set;
            if (t->off % 4 || t->off + 4 > SIZE || t->nzcv > 15) {
                fprintf(stderr, "bad line %s\n", line);
                return 2;
            }
        } else if (*line != '#') { fprintf(stderr, "bad line %s\n", line); return 2; }
    }
    if (!count || !sizes[0] || !sizes[1]) { fprintf(stderr, "no tests\n"); return 2; }

    reserve(CODE - SPAN, 3 * SPAN, PROT_NONE);
    uint32_t *code = reserve(CODE, SIZE, PROT_READ | PROT_WRITE);
    for (uint64_t i = 0; i < SIZE / 4; i++) code[i] = FILL(4 * i);
    if (mprotect(code, SIZE, PROT_READ | PROT_EXEC)) { perror("mprotect"); return 1; }
    sys_icache_invalidate(code, SIZE);
    reserve(DATA - PAGE, 3 * PAGE, PROT_NONE);
    reserve(DATA, PAGE, PROT_READ | PROT_WRITE);

    stack_t alt = {.ss_sp = malloc(1 << 20), .ss_size = 1 << 20};
    if (!alt.ss_sp || sigaltstack(&alt, 0)) { perror("sigaltstack"); return 1; }
    struct sigaction a = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigfillset(&a.sa_mask);
    int sigs[4] = {SIGTRAP, SIGSEGV, SIGBUS, SIGILL};
    for (int i = 0; i < 4; i++) if (sigaction(sigs[i], &a, 0)) { perror("sigaction"); return 1; }
    fflush(stdout);
    __asm__ volatile("brk #0" ::: "memory", "cc");
    if (cur != count) return 1;
    return fflush(stdout) || ferror(stdout) ? 1 : 0;
}
