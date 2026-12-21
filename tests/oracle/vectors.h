// Streaming consumer for 'oracle --vectors'. Require all functions, in
// manifest order, with a final record count. A caller supplies one backend.
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
};

enum { Count = sizeof(names) / sizeof(*names), Block = 16384 };
static uint32_t inputs[Block], expected[Block], outputs[Block];
typedef int (*evaluate)(unsigned id, unsigned n);

static int run_vectors(evaluate run) {
  char name[64];
  uint64_t seen = 0, wrong = 0, snan = 0, total;
  if (scanf("%63s", name) != 1)
    goto malformed;
  for (unsigned i = 0; i < Count; i++) {
    unsigned errors = 0;
    if (strcmp(name, names[i]))
      goto malformed;
    do {
      unsigned n = 0;
      do {
        if (scanf("%8" SCNx32 " %8" SCNx32 " %63s", &inputs[n], &expected[n],
                  name) != 3)
          goto malformed;
        n++;
      } while (n < Block && !strcmp(name, names[i]));
      // A complemented word cannot equal the expected result, even
      // under NaN-class comparison. Reject a backend that omits a write.
      for (unsigned j = 0; j < n; j++)
        outputs[j] = ~expected[j];
      if (run(i, n))
        return 2;
      seen += n;
      for (unsigned j = 0; j < n; j++) {
        uint32_t got = outputs[j];
        if (got == expected[j] && (got & 0x7fffffff) <= 0x7f800000)
          continue;
        if ((expected[j] & 0x7fffffff) > 0x7f800000 &&
            (got & 0x7fffffff) > 0x7f800000) {
          snan += !(got & 0x400000);
          continue;
        }
        if (errors++ < 64)
          printf("%s %08x got=%08x want=%08x\n", names[i], inputs[j], got,
                 expected[j]);
      }
    } while (!strcmp(name, names[i]));
    if (errors)
      printf("%s wrong=%u\n", names[i], errors);
    wrong += errors;
  }
  if (strcmp(name, "end") || scanf("%" SCNu64, &total) != 1 || total != seen ||
      scanf("%63s", name) != EOF || ferror(stdin))
    goto malformed;
  printf("checked=%" PRIu64 " wrong=%" PRIu64 " signaling_outputs=%" PRIu64 "\n",
         seen, wrong, snan);
  return wrong != 0;
malformed:
  fprintf(stderr, "missing, incomplete or misordered reference vectors\n");
  return 2;
}
