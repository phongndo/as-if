/* Compare the uniform filter of an image with scalar C code: image_ndimage LIBRARY COUNT.
 *
 * _uniform_filter_groups runs on COUNT buffers with 0 to 50 lines of 1 to 24 numbers and filters of 1
 * to 20 numbers, which is a sample. The lines of a group of 16 are interleaved. The scalar code keeps
 * one sum for each line, as SciPy's loop for one line does. Every number of the output has to be equal
 * as a word, and a NaN only has to be a NaN. Everything else in the output buffer and both structs
 * have to stay as they are. */
#include <dlfcn.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { GROUP = 16, LINES = 50, LENGTH = 24, SIZE = 20, WORDS = LINES * (LENGTH + SIZE) };

typedef struct {
    double *buffer_data;
    ptrdiff_t buffer_lines, line_length, line_stride;
    ptrdiff_t size1, size2, array_lines, next_line;
} line_buffer;
typedef ptrdiff_t filter(line_buffer *, line_buffer *, ptrdiff_t, ptrdiff_t, ptrdiff_t);

static uint64_t state = 0x9e3779b97f4a7c15;
static uint64_t next(void) {
    state ^= state >> 12;
    state ^= state << 25;
    state ^= state >> 27;
    return state * 0x2545f4914f6cdd1d;
}

static double value(uint64_t u) {
    double x;
    memcpy(&x, &u, sizeof x);
    return x;
}

static int same(double x, double y) {
    return (x != x && y != y) || memcmp(&x, &y, sizeof x) == 0;
}

int main(int argc, char **argv) {
    void *library = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    if (!library) return fprintf(stderr, "image_ndimage LIBRARY COUNT\n"), 2;
    filter *run = (filter *)dlsym(library, "_uniform_filter_groups");
    if (!run) return fprintf(stderr, "a function is missing\n"), 2;
    uint64_t inputs = strtoull(argv[2], NULL, 10), wrong = 0, groups = 0, nan = 0;
    static double x[WORDS], y[WORDS], wanted[WORDS];
    for (uint64_t i = 0; i < inputs; i++) {
        ptrdiff_t lines = (ptrdiff_t)(next() % (LINES + 1)), length = 1 + (ptrdiff_t)(next() % LENGTH);
        ptrdiff_t size = 1 + (ptrdiff_t)(next() % SIZE), step = length + size - 1;
        /* Any words, or numbers from 2^-16 to 2^16. */
        for (int k = 0; k < WORDS; k++) {
            uint64_t u = next();
            x[k] = value(i % 8 == 0 ? u : (u & 0x800fffffffffffff) | (1007 + (u >> 52) % 32) << 52);
            y[k] = wanted[k] = 1e6 + k;
        }
        line_buffer in = {x, LINES, length, 1, size / 2, size - size / 2 - 1, 7, 9};
        line_buffer out = {y, LINES, length, 1, 0, 0, 5, 3};
        line_buffer in_before = in, out_before = out;
        for (ptrdiff_t line = 0; line < lines / GROUP * GROUP; line++) {
            const double *from = x + line / GROUP * GROUP * step + line % GROUP;
            double *to = wanted + line / GROUP * GROUP * length + line % GROUP, sum = 0;
            for (ptrdiff_t k = 0; k < size; k++) sum += from[k * GROUP];
            to[0] = sum / (double)size;
            for (ptrdiff_t k = 1; k < length; k++) {
                sum += from[(k + size - 1) * GROUP] - from[(k - 1) * GROUP];
                to[k * GROUP] = sum / (double)size;
            }
        }
        groups += (uint64_t)(lines / GROUP);
        int bad = run(&in, &out, lines, length, size) != lines / GROUP * GROUP;
        bad |= memcmp(&in, &in_before, sizeof in) || memcmp(&out, &out_before, sizeof out);
        for (int k = 0; k < WORDS; k++) {
            bad |= !same(y[k], wanted[k]);
            nan += wanted[k] != wanted[k];
        }
        wrong += bad != 0;
    }
    printf("_uniform_filter_groups: %" PRIu64 " calls, %" PRIu64 " groups, %" PRIu64 " NaN, %" PRIu64
           " differ\n", inputs, groups, nan, wrong);
    return wrong != 0;
}
