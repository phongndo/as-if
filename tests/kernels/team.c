/* Run all workers together, including jobs with more workers than
 * tiles. Compare each result to the linked row and a separate oracle.
 * The callback checks the destination and operands on every retry. */
#define _GNU_SOURCE
#include "../../experiments/matrix/team.h"
#include "dot_reference.h"
#include "fixed_text.h"
#include "ggml_text.h"
#include "ggml-cpu.h"
#include <pthread.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

typedef ggml_bf16_t bf;
extern void ggml_vec_dot_bf16(int, float *, size_t, bf *, size_t, bf *, size_t, int);
_Static_assert(sizeof(bf) == 2 && sizeof(float) == 4, "word sizes");

enum { most = 17 };
static size_t page;
static pthread_barrier_t start, finish;
static int nth;
static struct problem {
    int m, n, k;
    bf *a, *b;
    float *out;
    enum implementation how;
} task;
static struct progress {
    struct portion range;
    int rows;
} done[most];
static _Thread_local int id;
static size_t products, words, jobs, empty, retries, partial, rejected;

static void row(int k, float *out, const void *a, const void *b) {
    const int m = task.m, n = task.n, r = n == 1 ? 8 : 4;
    const ptrdiff_t index = out-task.out;
    int i = index%m, j = index/m;
    if (k != task.k || index < 0 || j >= n || i < m*id/(r*nth)*r ||
        i >= m*(id+1)/(r*nth)*r || a != task.a+i*k || b != task.b+j*k ||
        task.how == ASSEMBLY) abort();
    ++done[id].rows;
    ggml_vec_dot_bf16(k, out, 0, (bf *)a, 0, (bf *)b, 0, 1);
}

static void sync_all(pthread_barrier_t *b) {
    int err = pthread_barrier_wait(b);
    if (err && err != PTHREAD_BARRIER_SERIAL_THREAD) abort();
}

static void *worker(void *data) {
    id = (int)(uintptr_t)data;
    for (;;) {
        sync_all(&start);
        const struct problem t = task;
        if (!t.m) break;
        done[id] = (struct progress){0};
        unsigned flags = 0x1f80 | ((id*19+5) & 0x3f);
        _mm_setcsr(flags);
        if ((id + t.n) % 3 == 1) sched_yield();
        if (!team_product(t.how, row, id, nth, t.m, t.n, t.k,
                          t.a, t.k, t.b, t.k, t.out, t.m, &done[id].range)) abort();
        unsigned mxcsr = _mm_getcsr();
        if ((mxcsr & 0xffc0) != 0x1f80 || (mxcsr & flags) != flags ||
            (t.how == ASSEMBLY && mxcsr != flags)) abort();
        sync_all(&finish);
    }
    return NULL;
}

static size_t pages(size_t n) {
    return (n+page-1)/page*page;
}

static void compare(const float *want, unsigned char *base, size_t bytes) {
    int m = task.m, n = task.n, count = m*n;
    float *out = task.out;
    memset(base, 0xa5, bytes);
    for (int i = 0; i < count*4; ++i)
        ((unsigned char *)out)[i] = ~((const unsigned char *)want)[i];
    sync_all(&start);
    sync_all(&finish);
    int previous = 0, redo = 0, busy = 0;
    for (int j = 0; j < nth; ++j) {
        struct portion z = done[j].range;
        const int unit = n == 1 ? 8 : 4;
        if (z.first != previous || z.end != m*(j+1)/(unit*nth)*unit) abort();
        previous = z.end;
        int nan = 0;
        for (int col = 0; col < n; ++col)
            for (int i = z.first; i < z.end; ++i) {
                uint32_t bits;
                memcpy(&bits, want+col*m+i, 4);
                nan |= (bits & 0x7fffffff) > 0x7f800000;
            }
        if (z.retries != (unsigned)(task.how == COMPILER && nan) ||
            done[j].rows != (z.retries || task.how == LINKED ? (z.end-z.first)*n : 0)) abort();
        redo += z.retries;
        busy += z.first != z.end;
    }
    if (previous != m) abort();
    if (memcmp(out, want, count*4)) {
        int i = 0;
        while (!memcmp(out+i, want+i, 4)) ++i;
        fprintf(stderr, "mode=%d nth=%d m=%d n=%d k=%d cell %d: %a expected %a\n",
                task.how, nth, m, n, task.k, i, out[i], want[i]);
        exit(1);
    }
    for (unsigned char *p = base; p < (unsigned char *)out; ++p) if (*p != 0xa5) abort();
    for (unsigned char *p = (unsigned char *)(out+count); p < base+bytes; ++p)
        if (*p != 0xa5) abort();
    ++products;
    words += count;
    jobs += nth;
    empty += nth-busy;
    retries += redo;
    partial += 0 < redo && redo < busy;
}

static void trial(int m, int n, int k, int layout, unsigned kind) {
    size_t inputs = pages((size_t)(m+n)*k*2+128), outputs = pages(m*n*4+8);
    size_t size = 2*inputs+outputs+4*page;
    unsigned char *mem = mmap(NULL, size, PROT_NONE, MAP_ANONYMOUS | MAP_PRIVATE, -1, 0);
    if (mem == MAP_FAILED) abort();
    unsigned char *x = mem+page, *y = x+inputs+page, *z = y+inputs+page;
    if (mprotect(x, inputs, PROT_READ | PROT_WRITE) ||
        mprotect(y, inputs, PROT_READ | PROT_WRITE) ||
        mprotect(z, outputs, PROT_READ | PROT_WRITE)) abort();
    bf *a = (bf *)x, *b = (bf *)y;
    float *out = (float *)z;
    if (layout == 1) {
        a = (bf *)(x+inputs)-m*k;
        b = (bf *)(y+inputs)-n*k;
        out = (float *)(z+outputs)-m*n;
    } else if (layout >= 2) {
        a = (bf *)(x+2);
        b = layout == 2 ? (bf *)(y+62) : a+(layout == 3 ? 0 : k-1);
        ++out;
    }
    for (int i = 0; i < m*k; ++i) a[i] = (bf){input(kind, i)};
    for (int j = 0; j < n*k; ++j) b[j] = (bf){input(kind, j+31)};
    if (kind == 6) {
        /* Only a single worker should recompute, even with two NaN
         * payloads in one dot. Neither input aliases in this case. */
        a[m/2*k] = (bf){0x7fc1};
        a[m/2*k+2] = (bf){0x7f82};
    }
    if (kind == 7) {
        for (int i = 0; i < m*k; ++i) a[i] = (bf){0x8080};
        for (int j = 0; j < n*k; ++j) b[j] = (bf){0x3f00};
    }
    if (mprotect(x, inputs, PROT_READ) || mprotect(y, inputs, PROT_READ)) abort();
    float *want = malloc(m*n*4);
    if (!want) abort();
    for (int j = 0; j < n; ++j) {
        for (int i = 0; i < m; ++i) {
            float *at = want+m*j+i;
            ggml_vec_dot_bf16(k, at, 0, a+i*k, 0, b+j*k, 0, 1);
            float v = reference((const unsigned char *)(a+i*k),
                                (const unsigned char *)(b+j*k), k);
            if (memcmp(at, &v, 4)) abort();
        }
    }
    for (int how = ASSEMBLY; how <= LINKED; ++how) {
        task = (struct problem){m, n, k, a, b, out, how};
        compare(want, z, outputs);
    }
    free(want);
    if (munmap(mem, size)) abort();
}

static void tests(int size) {
    nth = size;
    pthread_t threads[most];
    if (pthread_barrier_init(&start, NULL, nth+1) ||
        pthread_barrier_init(&finish, NULL, nth+1)) abort();
    for (int i = 0; i < nth; ++i)
        if (pthread_create(threads+i, NULL, worker, (void *)(uintptr_t)i)) abort();
    const int columns[] = {1,2,3,4,5,6,7,8,11,16,31,63,64,65,128};
    const int pitches[] = {64,576,1536};
    for (unsigned k = 0; k < 3; ++k) {
        for (unsigned j = 0; j < sizeof columns/sizeof *columns; ++j) {
            int n = columns[j], r = n == 1 ? 8 : 4;
            for (int h = 0; h < 5; ++h) {
                int tiles[] = {1, nth, nth+1, 2*nth+1, 4*nth+3};
                unsigned kind = (j+k+h+nth)%6;
                trial(r*tiles[h], n, pitches[k], h, kind);
            }
            trial(r*(nth+1), n, pitches[k], 1, 6);
            trial(r*nth, n, pitches[k], 0, 7);
        }
    }
    task.m = 0;
    sync_all(&start);
    for (int i = 0; i < nth; ++i) if (pthread_join(threads[i], NULL)) abort();
    if (pthread_barrier_destroy(&start) || pthread_barrier_destroy(&finish)) abort();
}

static void declines(void) {
    bf x[8*64] = {0};
    float out[16] = {0};
    struct portion done = {123, 234, 345};
    unsigned old = _mm_getcsr();
    const int64_t big = INT64_C(1)<<31;
#define REFUSE(...) do { \
    if (team_product(__VA_ARGS__) || done.first != 123 || done.end != 234 || done.retries != 345) \
        abort(); \
    ++rejected; \
} while (0)
    REFUSE((enum implementation)-1,row,0,1,8,2,64,x,64,x,64,out,8,&done);
    REFUSE(LINKED+1,row,0,1,8,2,64,x,64,x,64,out,8,&done);
    for (int h = ASSEMBLY; h <= LINKED; ++h) {
        if (h != ASSEMBLY) REFUSE(h,NULL,0,1,8,2,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,-1,1,8,2,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,1,1,8,2,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,0,0,8,2,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,0,-1,8,2,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,NULL,64,x,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,NULL,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,x,64,NULL,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,x,64,out,8,NULL);
        REFUSE(h,row,0,1,8,2,64,x,64,x,64,out,7,&done);
        REFUSE(h,row,0,1,8,2,64,x,63,x,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,x,65,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,out,64,x,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,out+15,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,(char *)x+1,64,x,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,(char *)x+1,64,out,8,&done);
        REFUSE(h,row,0,1,8,2,64,x,64,(void *)(UINTPTR_MAX-1),64,out,8,&done);
        REFUSE(h,row,0,1,big,2,64,x,64,x,64,out,big,&done);
        REFUSE(h,row,0,1,8,big,64,x,64,x,64,out,8,&done);
        REFUSE(h,row,0,1,big-8,big-1,64,x,64,x,64,out,big-8,&done);
        for (int i = -3; i <= 10; ++i) {
            if (i != 8) REFUSE(h,row,0,1,i,1,64,x,64,x,64,out,i,&done);
            if (i != 4 && i != 8) REFUSE(h,row,0,1,i,2,64,x,64,x,64,out,i,&done);
            if (i <= 0) REFUSE(h,row,0,1,8,i,64,x,64,x,64,out,8,&done);
        }
        for (int k = -1; k <= 1537; ++k)
            if (k != 64 && k != 576 && k != 1536)
                REFUSE(h,row,0,1,8,2,k,x,k,x,k,out,8,&done);
        for (int bit = 6; bit < 16; ++bit) {
            _mm_setcsr(old ^ (1u<<bit));
            REFUSE(h,row,0,1,8,2,64,x,64,x,64,out,8,&done);
            _mm_setcsr(old);
        }
    }
#undef REFUSE
    for (unsigned i = 0; i < sizeof out; ++i) if (((uint8_t *)out)[i]) abort();
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "--text"))
        return !strcmp(argv[2], "ggml_vec_dot_bf16") ? dump_ggml_dot() : dump_fixed_tile(argv[2]);
    if (argc != 1) return 2;
    page = sysconf(_SC_PAGESIZE);
    declines();
    for (int i = 1; i <= 8; ++i) tests(i);
    tests(11);
    tests(most);
    if (!partial || !retries || !empty || products != 9450) abort();
    printf("team: %zu products, %zu words, %zu jobs (%zu empty), %zu worker retries, "
           "%zu products with partial retry, %zu declines\n",
           products, words, jobs, empty, retries, partial, rejected);
}
