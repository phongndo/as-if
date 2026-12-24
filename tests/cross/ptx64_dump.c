/* Write down the inputs of a test of tests/kernels/math64 for the device test of kernels/ptx.
 *
 * A test calls `asif_modes` for each input that it compares with MPFR, if ASIF_MODES is defined. Here
 * that call writes the words of the input to the file in ASIF_DUMP. So the inputs are those for which
 * the test found that the headers and MPFR agree. ptx64_lists.py defines ASIF_NAME and ASIF_ARGUMENTS. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

const char *asif_way = "";
volatile unsigned long long asif_progress;

static FILE *file;

void asif_modes(const char *name, const uint64_t *in) {
    if (strcmp(name, ASIF_NAME)) return;
    if (!file && !(file = fopen(getenv("ASIF_DUMP"), "wb"))) exit(3);
    if (fwrite(in, 8, ASIF_ARGUMENTS, file) != ASIF_ARGUMENTS) exit(3);
}
int asif_modes_report(void) { return !file || fclose(file); }
void asif_watch(void (*report)(void)) { (void)report; }
