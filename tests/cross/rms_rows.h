/* Single nonzero per row. See rms_rows.py for the independent oracle. */
#ifndef AS_IF_TEST_RMS_ROWS_H
#define AS_IF_TEST_RMS_ROWS_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { RMS_ROWS = 4096 };

static int rms_width(int argc, char **argv) {
    for (int i = 2; i < argc; ++i) {
        if (strcmp(argv[i], "--sparse") != 0) continue;
        if (i + 2 == argc) {
            const char *d = argv[i + 1];
            if (strcmp(d, "32") == 0) return 32;
            if (strcmp(d, "96") == 0) return 96;
            if (strcmp(d, "576") == 0) return 576;
        }
        fprintf(stderr, "expected --sparse {32,96,576}\n");
        exit(2);
    }
    return 0;
}

static void rms_inputs(float *x, float *w, int d) {
    memset(x, 0, (size_t)d * RMS_ROWS * sizeof(*x));
    for (int b = 0; b < RMS_ROWS; ++b) x[b * d] = (b + 1) / 128.0f;
    for (int j = 0; j < d; ++j) w[j] = 1.0f;
}
#endif
