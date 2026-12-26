// Compare the oracle object, a C build with diagnostics, and the x86 image
// word for word. The image checker supplies section and symbol offsets.
#define _GNU_SOURCE
#include "../sweep_threads.h"
#include <dlfcn.h>
#include <fenv.h>
#include <inttypes.h>
#include <link.h>
#include <string.h>
#include <xmmintrin.h>

typedef float Unary(float);
typedef void Pair(float, float *, float *);
extern Unary *const checked[];
extern void checked_pair(float, float *, float *);
extern float candidate(unsigned, float);

enum {
#define FUNCTION(name) ID_##name,
#include "functions.inc"
#undef FUNCTION
  Combined,
  Groups = 64,
  Slots = 65536,
  Threads = 256
};

static const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
    "sincosf"};

static int fixed[Combined + 1];
static Unary *image[Combined];
static Pair *image_pair;
static unsigned id, jobs, width;
static struct {
  uint64_t sum[2];
  unsigned quiet[2], seen;
} slots[Slots];

enum Fault {
  Clean,
  Offset,
  Text,
  Data,
  Drop,
  Repeat,
  Argument,
  Result,
  Payload,
  First,
  Second,
  Shared,
  Signal,
  Alias,
  Bounds
};
static enum Fault fault;

static _Noreturn void fail(const char *reason) {
  fprintf(stderr, "%s\n", reason);
  exit(1);
}

static void compare_section(FILE *file, uintptr_t base, enum Fault which) {
  unsigned start, length;
  if (scanf("%u %u", &start, &length) != 2 || !length ||
      fseek(file, start, SEEK_SET))
    fail("section description");
  unsigned char *bytes = malloc(length);
  if (!bytes || fread(bytes, 1, length, file) != length)
    fail("section read");
  if (fault == which)
    bytes[length / 2] ^= 1;
  if (memcmp(bytes, (void *)(base + start), length))
    fail(which == Text ? "mapped text differs" : "mapped constants differ");
  free(bytes);
}

static void load(const char *path) {
  void *library = dlopen(path, RTLD_NOW | RTLD_LOCAL);
  struct link_map *map;
  if (!library || dlinfo(library, RTLD_DI_LINKMAP, &map))
    fail("open image");
  FILE *file = fopen(path, "rb");
  if (!file)
    fail("read image");
  compare_section(file, map->l_addr, Text);
  compare_section(file, map->l_addr, Data);
  fclose(file);
  for (unsigned i = 0; i <= Combined; ++i) {
    unsigned offset;
    char name[64];
    snprintf(name, sizeof name, "as_if_%s_cr", names[i]);
    void *symbol = dlsym(library, name);
    if (!symbol || scanf("%u %d", &offset, &fixed[i]) != 2)
      fail("missing function");
    if (fault == Offset && i == Combined)
      ++offset;
    if ((uintptr_t)symbol != map->l_addr + offset)
      fail("wrong entry address");
    if (i == Combined)
      image_pair = (Pair *)symbol;
    else
      image[i] = (Unary *)symbol;
  }
  char c;
  if (scanf(" %c", &c) != EOF)
    fail("trailing image description");
}

static uint32_t word(float f) {
  uint32_t w;
  memcpy(&w, &f, 4);
  return w;
}

static float value(uint32_t w) {
  float f;
  memcpy(&f, &w, 4);
  return f;
}

static int environment(void) {
  return fegetround() == FE_TONEAREST && (_mm_getcsr() & 0xffc0) == 0x1f80;
}

// Supply the expected behavior on input NaNs independently of any reply.
// A signaling result is a failure even if all three copies return it.
static void compare(unsigned slot, unsigned side, uint32_t input, uint32_t ref,
                    uint32_t sanitized, uint32_t linked) {
  if (ref != sanitized || ref != linked) {
    fprintf(stderr, "%s %08x output=%u oracle=%08x checked=%08x image=%08x\n",
            names[id], input, side, ref, sanitized, linked);
    exit(1);
  }
  unsigned mag = ref & 0x7fffffffu;
  if (mag > 0x7f800000 && mag < 0x7fc00000)
    fail("signaling result");
  if ((input & 0x7fffffffu) > 0x7f800000 &&
      ref != (fixed[id] ? 0x7fc00000u : input | 0x400000u))
    fail("wrong NaN word");
  slots[slot].sum[side] += ref;
  slots[slot].quiet[side] += mag >= 0x7fc00000;
}

// Use distinct destinations surrounded by witnesses, and then exactly
// coincident destinations. In the latter case the cosine must be last.
static void outputs(Pair *run, float x, uint32_t *s, uint32_t *c,
                    uint32_t cos) {
  float buf[5] = {1.25f, value(0x7f800001), -3.5f, value(0xff800001), 5.25f};
  run(x, &buf[1], &buf[3]);
  if (run == image_pair) {
    if (fault == Bounds)
      buf[2] = 0;
    if (fault == First)
      buf[1] = value(0x7f800001);
    if (fault == Second)
      buf[3] = value(0xff800001);
  }
  *s = word(buf[1]);
  *c = word(buf[3]);
  if (buf[0] != 1.25f || buf[2] != -3.5f || buf[4] != 5.25f)
    fail("disjoint store crossed boundary");
  buf[1] = value(0x7f800001);
  buf[3] = value(0xff800001);
  run(x, &buf[2], &buf[2]);
  if (fault == Alias && run == image_pair)
    buf[2] = value(*s);
  if (word(buf[2]) != cos || word(buf[1]) != 0x7f800001 ||
      word(buf[3]) != 0xff800001 || buf[0] != 1.25f || buf[4] != 5.25f)
    fail("coincident destinations");
}

static void *work(void *argument) {
  if (!environment())
    fail("initial FP environment");
  for (unsigned slot = *(unsigned *)argument; slot < Slots; slot += jobs) {
    // Each slot visits all low words in reverse cyclic order. In the
    // short run we visit just the first one. This includes ±0,
    // both infinities, signaling and quiet NaNs, and the shift witness.
    unsigned rotation = slot & 15;
    for (unsigned i = 0; i < width; i++) {
      uint32_t input = slot << 16 | ((rotation - i) & 65535);
      if (fault == Drop && !input)
        continue;
      if (fault == Repeat && input == 0x10001)
        input = 0;
      float x = value(input);
      if (fault == Argument && input == 0x80000000)
        x = 0; // exp2f(+0) and exp2f(-0) are the same word.
      if (id == Combined) {
        uint32_t s = word(candidate(ID_sinf, x)),
                 c = word(candidate(ID_cosf, x));
        uint32_t a, b, u, v;
        outputs(checked_pair, x, &a, &b, c);
        outputs(image_pair, x, &u, &v, c);
        compare(slot, 0, input, s, a, u);
        compare(slot, 1, input, c, b, v);
      } else {
        uint32_t ref = word(candidate(id, x)), test = word(checked[id](x));
        uint32_t actual = word(image[id](x));
        if (fault == Result && !input)
          test ^= 1;
        if (input == 0x7fc00000) {
          if (fault == Payload)
            actual ^= 1;
          if (fault == Shared)
            actual = test = ref = ref ^ 1;
          if (fault == Signal)
            actual = test = ref = 0x7f800001u;
        }
        compare(slot, 0, input, ref, test, actual);
      }
      if (word(x) != input)
        fail("wrong floating-point argument");
      if (input / Slots != slot ||
          ((rotation - input) & 65535) != slots[slot].seen)
        fail("wrong comparison position");
      slots[slot].seen++;
    }
  }
  if (!environment())
    fail("final FP environment");
  return NULL;
}

static void sweep(void) {
  SweepThread workers[Threads];
  unsigned number[Threads];
  memset(slots, 0, sizeof slots);
  for (unsigned i = 0; i < jobs; ++i) {
    number[i] = i;
    sweep_start(&workers[i], work, &number[i]);
  }
  for (unsigned i = 0; i < jobs; ++i)
    sweep_join(&workers[i]);

  for (unsigned i = 0; i < Slots; ++i)
    if (slots[i].seen != width)
      fail("incomplete comparisons");

  // The old build comparisons used 64 ranges per function. Retain their
  // boundaries so the offline reader can check every raw sum separately.
  for (unsigned side = 0; side <= (id == Combined); ++side) {
    uint64_t quiet = 0;
    printf("%s %u", names[id], side);
    for (unsigned g = 0; g < Groups; ++g) {
      uint64_t sum = 0;
      for (unsigned i = g * (Slots / Groups); i < (g + 1) * (Slots / Groups);
           ++i) {
        sum += slots[i].sum[side];
        quiet += slots[i].quiet[side];
      }
      printf(" %016" PRIx64, sum);
    }
    printf(" inputs=%" PRIu64 " quiet=%" PRIu64 "\n", (uint64_t)Slots * width,
           quiet);
    fflush(stdout);
  }
}

int main(int argc, char **argv) {
  const char *const modes[] = {"sample",  "offset", "text",     "data",
                               "drop",    "repeat", "argument", "result",
                               "payload", "first",  "second",   "shared",
                               "signal",  "alias",  "bounds"};
  if (argc != 4)
    return 2;
  char *end;
  unsigned long n = strtoul(argv[2], &end, 10);
  if (*end || !n || n > Threads)
    return 2;
  jobs = (unsigned)n;
  width = !strcmp(argv[3], "full") ? Slots : 1;
  if (width == 1) {
    for (fault = Clean; fault <= Bounds; ++fault)
      if (!strcmp(modes[fault], argv[3]))
        break;
    if (fault > Bounds || (fault != Clean && jobs != 1))
      return 2;
  }
  load(argv[1]);
  if (fault != Clean) {
    id = fault == First || fault == Second || fault == Alias || fault == Bounds
             ? Combined
             : ID_exp2f;
    sweep();
    fail("undetected change");
  }
  for (id = 0; id <= Combined; ++id)
    sweep();
  printf("completed %u entries, %u workers, %u words per slot\n", Combined + 1,
         jobs, width);
  return 0;
}
