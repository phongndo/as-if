#ifndef AS_IF_POOL_H
#define AS_IF_POOL_H
#include "llama.h"

enum { max_team = 8 };

struct cpu_use { uint64_t run, wait; };
struct sample { struct cpu_use workers[max_team]; };

/* Pinned Linux team with CPUs main+1-n ... main. Worker zero runs on
 * main. Attach the same long-lived ggml pool to both context modes. */
int pool_open(int main, const char *size);
void pool_attach(struct llama_context *ctx);
void pool_close(void);
void pool_sample(struct sample *s);
/* Write TID, CPU, on-CPU nanoseconds, runnable wait for each worker. */
void pool_write(const struct sample *before, const struct sample *after);
void pool_warm(struct llama_context *ctx, struct llama_batch_ext *batch);

#endif
