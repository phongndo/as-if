#include "scale_vectors.h"
#include <fenv.h>
#include <limits.h>

static int row(uint32_t w, int s) {
    uint32_t words[] = {w, (uint32_t)s, scaled_word(w, s)};
    return fwrite(words, sizeof(*words), 3, stdout) == 3;
}

int main(void) {
    if (fegetround() != FE_TONEAREST || scaled_word(1, 1) != 2 || scaled_word(5, -1) != 2)
        return 2;
    for (unsigned i = 0; i < vector_count; ++i) {
        uint32_t w = vector_word(i);
        int s = i % scale_shifts;
        if (!row(w, -s) || !row(w, s)) return 2;
        if (s == 0 && (!row(w, INT_MIN) || !row(w, INT_MAX))) return 2;
    }
    return fflush(stdout) != 0;
}
