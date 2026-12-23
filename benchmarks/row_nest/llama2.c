// Times forward() of an unchanged run.c of llama2.c, built with TESTING, which drops main.
#include <stdint.h>
#include <string.h>

#include "../clock.h"

// run.c has no header. Its Transformer starts with seven ints, and the sixth is vocab_size.
void build_transformer(void *model, char *path);
void free_transformer(void *model);
float *forward(void *model, int token, int pos);
int sample_argmax(float *logits, int n);

static _Alignas(64) int model[1024];
static int start, first;

// Loads the weights and fills the cache with `before` tokens, chosen greedily after the start
// token. Returns the number of words in the output.
int nest_open(char *path, int before, int count, int all) {
    build_transformer(model, path);
    start = 1, first = before;
    for (int i = 0; i < before; i++) start = sample_argmax(forward(model, start, i), model[5]);
    return count + (all ? count : 1) * model[5];
}

void nest_close(void) { free_transformer(model); }

// `count` more tokens, `reps` times. The output holds the tokens, and then the last logits or,
// if `all` is set, all logits.
uint64_t nest_run(void *out, int count, int all, uint64_t reps) {
    int words = model[5];
    uint64_t begin = ns();
    for (uint64_t r = 0; r < reps; r++) {
        int token = start;
        for (int i = 0; i < count; i++) {
            float *logits = forward(model, token, first + i);
            token = sample_argmax(logits, words);
            ((int *)out)[i] = token;
            if (all || i + 1 == count)
                memcpy((float *)out + count + (all ? (size_t)i * (size_t)words : 0), logits,
                       4 * (size_t)words);
        }
        __asm__ volatile("" : : "r"(out) : "memory");
    }
    return ns() - begin;
}
