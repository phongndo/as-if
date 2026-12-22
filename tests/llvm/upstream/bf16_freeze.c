// Run the functions of bf16_freeze.ll on all 65,536 bfloat words. Defined bits
// must survive a freeze, so every count of changed results should be zero.
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

void copy(const uint16_t *, uint16_t *), copy_plain(const uint16_t *, uint16_t *);
bool cmp(const uint16_t *), cmp_plain(const uint16_t *);
uint16_t bits(const uint16_t *), bits_plain(const uint16_t *);

enum { Subnormal, Signaling, Other, Kinds };
static int kind(uint16_t w) {
  uint16_t a = w & 0x7fff;
  return a && a < 0x80 ? Subnormal : a > 0x7f80 && a < 0x7fc0 ? Signaling : Other;
}

static uint16_t copied(void (*f)(const uint16_t *, uint16_t *), uint16_t w) {
  uint16_t r = ~w;
  f(&w, &r);
  return r;
}

int main(void) {
  static const char *const names[] = {"copy",       "cmp",       "bits",
                                      "copy_plain", "cmp_plain", "bits_plain"};
  int changed[6][Kinds] = {0};
  for (uint32_t i = 0; i < 1 << 16; i++) {
    uint16_t w = (uint16_t)i;
    bool positive = w && w <= 0x7f80;
    changed[0][kind(w)] += copied(copy, w) != w;
    changed[1][kind(w)] += cmp(&w) != positive;
    changed[2][kind(w)] += bits(&w) != w;
    changed[3][kind(w)] += copied(copy_plain, w) != w;
    changed[4][kind(w)] += cmp_plain(&w) != positive;
    changed[5][kind(w)] += bits_plain(&w) != w;
  }
  for (int f = 0; f < 6; f++)
    printf("%s subnormal=%d signaling=%d other=%d\n", names[f], changed[f][Subnormal],
           changed[f][Signaling], changed[f][Other]);
}
