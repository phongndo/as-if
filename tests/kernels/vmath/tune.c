// Move table entries by small random steps until no listed word is wrong.
// usage: tune FUNCTION PAIRS TRIES TABLE...
// Prints the final 64-bit words of the tables, one per line. The random numbers
// are fixed, so a run repeats exactly. Exit status 1: words are still wrong.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define const // the tables must be writable here
#include "kernels.h"
#undef const

static struct {
  const char *name;
  void *data;
  unsigned words, split;
} tables[] = {
// A split table keeps low and high halves in separate rows of eight.
#ifdef __AVX512F__
    {"tanh_scale", vm16_tanh_scale, 8, 0},
    {"tanh_poly", vm16_tanh_poly, sizeof vm16_tanh_poly / 8, 0},
    {"softplus_poly", vm16_softplus_poly, sizeof vm16_softplus_poly / 8, 0},
#else
    {"tanh_scale", vm8_tanh_scale, 8, 1},
    {"tanh_poly", vm8_tanh_poly, sizeof vm8_tanh_poly / 8, 0},
    {"softplus_poly", vm8_softplus_poly, sizeof vm8_softplus_poly / 8, 0},
#endif
};
enum { Tables = sizeof tables / sizeof *tables };

static uint64_t get(unsigned t, unsigned i) {
  uint64_t v;
  if (tables[t].split) {
    uint32_t *p = tables[t].data;
    return (uint64_t)p[i + 8] << 32 | p[i];
  }
  memcpy(&v, (char *)tables[t].data + 8 * i, 8);
  return v;
}

static void set(unsigned t, unsigned i, uint64_t v) {
  if (tables[t].split) {
    uint32_t *p = tables[t].data;
    p[i] = (uint32_t)v;
    p[i + 8] = (uint32_t)(v >> 32);
  } else
    memcpy((char *)tables[t].data + 8 * i, &v, 8);
}

static uint64_t state = 0x9e3779b97f4a7c16;
static uint64_t draw(void) {
  state ^= state << 13;
  state ^= state >> 7;
  state ^= state << 17;
  return state >> 11;
}

static void (*run)(float *, float *); // no const here either
static float *x, *y;
static uint32_t *want;
static size_t n;

static size_t count(void) {
  size_t wrong = 0;
  for (size_t i = 0; i < n; i += Lanes)
    run(x + i, y + i);
  for (size_t i = 0; i < n; i++) {
    uint32_t got;
    memcpy(&got, y + i, 4);
    wrong += got != want[i];
  }
  return wrong;
}

int main(int argc, char **argv) {
  unsigned pick[Tables], picked = 0;
  uint32_t pair[2];
  if (argc < 5)
    return 2;
  run = !strcmp(argv[1], "tanhf")       ? tanhf_run
        : !strcmp(argv[1], "softplusf") ? softplusf_run
                                        : NULL;
  for (int a = 4; a < argc; a++)
    for (unsigned t = 0; t < Tables; t++)
      if (!strcmp(tables[t].name, argv[a]) && picked < Tables)
        pick[picked++] = t;
  FILE *f = fopen(argv[2], "rb");
  if (!run || !f || picked != (unsigned)argc - 4 || fseek(f, 0, SEEK_END))
    return 2;
  size_t room = (size_t)ftell(f) / 8 + Lanes;
  rewind(f);
  x = malloc(4 * room), y = malloc(4 * room), want = malloc(4 * room);
  if (!x || !y || !want)
    return 2;
  while (fread(pair, 4, 2, f) == 2) {
    memcpy(&x[n], &pair[0], 4);
    want[n++] = pair[1];
  }
  for (; n % Lanes; n++)
    x[n] = x[0], want[n] = want[0];

  size_t wrong = count();
  long tries = 0, limit = atol(argv[3]);
  fprintf(stderr, "%s %s: %zu of %zu words wrong", argv[1], ISA, wrong, n);
  for (; wrong && tries < limit; tries++) {
    unsigned steps = 1 + draw() % 3, t[3], i[3];
    uint64_t old[3];
    for (unsigned s = 0; s < steps; s++) {
      t[s] = pick[draw() % picked];
      i[s] = (unsigned)(draw() % tables[t[s]].words);
      old[s] = get(t[s], i[s]);
      int64_t step = ((int64_t)(draw() % 7) - 3) * (1ll << (draw() % 14));
      set(t[s], i[s], old[s] + (uint64_t)step);
    }
    size_t now = count();
    if (now <= wrong)
      wrong = now;
    else
      for (unsigned s = steps; s--;)
        set(t[s], i[s], old[s]);
  }
  fprintf(stderr, ", %zu after %ld tries\n", wrong, tries);
  for (unsigned k = 0; k < picked; k++)
    for (unsigned i = 0; i < tables[pick[k]].words; i++)
      printf("%016llx\n", (unsigned long long)get(pick[k], i));
  return wrong != 0;
}
