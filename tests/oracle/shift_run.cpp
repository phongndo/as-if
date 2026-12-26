// Record each distinct set of executed and inadmissible left shifts.
// Transpose small blocks to retain which verdicts one input can test
// simultaneously. Comparing words and observing shifts are separate tasks.
#include "../sweep_threads.h"
#include "shift_probe.h"
#include <array>
#include <cfenv>
#include <cinttypes>
#include <cstring>
#include <iterator>
#include <map>
#include <vector>
#include <xmmintrin.h>

namespace {
constexpr unsigned Groups = 256, Chunk = 256;
constexpr uint32_t Sign = 0x80000000;
const char *const names[] = {
#define FUNCTION(name) #name,
#include "functions.inc"
#undef FUNCTION
    "sincosf"};
static_assert(Entries == 101 && std::size(names) == Entries);
static_assert(sizeof(Shifts) == 3 * sizeof(uint64_t) * Blocks);

[[noreturn]] void fail(const char *why) {
  fprintf(stderr, "%s\n", why);
  exit(1);
}

uint32_t word(float x) {
  uint32_t u;
  memcpy(&u, &x, sizeof u);
  return u;
}

void environment() {
  if (fegetround() != FE_TONEAREST || (_mm_getcsr() & 0xffc0) != 0x1f80)
    fail("wrong floating point mode");
}

void show(const Shifts &r) {
  for (const uint64_t *mask : {r.seen, r.negative, r.overflow}) {
    putchar(' ');
    for (unsigned k = Blocks; k; --k)
      printf("%016" PRIx64, mask[k - 1]);
  }
}

bool failed(const Shifts &r) {
  uint64_t any = 0;
  for (unsigned i = 0; i < Blocks; ++i)
    any |= r.negative[i] | r.overflow[i];
  return any;
}

enum Mode {
  Full,
  Sample,
  Drop,
  Repeat,
  Argument,
  Result,
  Second,
  Missing,
  Spurious
};
Mode mode;
unsigned jobs;

struct Counts {
  uint32_t count = 0, first = 0;
  uint64_t sum = 0;
  void add(uint32_t x) {
    sum += x;
    if (!count++)
      first = x;
  }

  void report(const char *kind) const {
    printf("%s %u %08x %016" PRIx64, kind, count, first, sum);
  }
};

struct Row {
  Shifts trace;
  Counts seen;
};

// The row IDs are local to one entry in one group. Zero denotes any
// passing row. Keep the input-wise combinations of failed rows as well.
using Joint = std::array<uint8_t, Entries>;

struct Entry {
  uint32_t steps = 0, quiet[2] = {};
  uint64_t sum[2] = {};
  unsigned recent = 0;
  std::vector<Row> rows;

  void check(unsigned id, uint32_t x, uint32_t out[2], const Shifts *&trace) {
    float arg;
    memcpy(&arg, &x, sizeof x);
    if (mode == Argument && id == Shift_exp2f && x == Sign)
      arg = 0;
    uint32_t first =
        word(candidate(id == Shift_pair ? unsigned(Shift_sinf) : id, arg));
    unsigned sides = id == Shift_pair ? 2 : 1;
    uint32_t expected[] = {first,
                           sides == 2 ? word(candidate(Shift_cosf, arg)) : 0};
    out[0] = 0x7f800001;
    out[1] = 0xff800001;
    trace = observe(id, arg, out);
    if (word(arg) != x)
      fail("different call argument");
    if (mode == Result && id == Shift_exp2f && x == 0)
      out[0] ^= 1;
    if (mode == Second && id == Shift_pair && x == 0)
      out[1] ^= 1;
    for (unsigned k = 0; k < sides; ++k) {
      uint32_t a = out[k] & ~Sign;
      if (out[k] != expected[k] || (a > 0x7f800000 && a < 0x7fc00000)) {
        fprintf(stderr, "%s %08x side=%u original=%08x observed=%08x\n",
                names[id], x, k, expected[k], out[k]);
        exit(1);
      }
      quiet[k] += a >= 0x7fc00000;
      sum[k] += out[k];
    }
  }

  void call(unsigned id, unsigned group, uint32_t x, Joint &joint) {
    uint32_t out[2];
    const Shifts *r;
    check(id, x, out, r);
    // An independent cursor per entry catches skipped or repeated words.
    uint32_t offset = mode == Full ? steps : (steps << 16) + steps % 16;
    if (x != (group << 24) + offset)
      fail("incorrect input position");
    ++steps;
    Shifts damaged;
    if (mode == Missing && id == Shift_cbrtf && x == 0x3f000000) {
      damaged = {};
      r = &damaged;
    }
    if (rows.empty() || memcmp(&rows[recent].trace, r, sizeof(*r))) {
      unsigned pos = 0;
      while (pos < rows.size() && memcmp(&rows[pos].trace, r, sizeof(*r)))
        ++pos;
      if (pos == UINT8_MAX)
        fail("too many distinct traces");
      if (pos == rows.size())
        rows.push_back({*r, {}});
      recent = pos;
    }
    rows[recent].seen.add(x);
    if (failed(*r) || (mode == Spurious && id == Shift_exp2f && !x))
      joint[id] = recent + 1;
  }
};

struct Group {
  std::array<Entry, Entries> entries;
  std::map<Joint, Counts> buckets;

  void run(unsigned g) {
    Joint keys[Chunk];
    const unsigned width = mode == Full ? (1 << 24) : Chunk;
    auto last = buckets.end();
    for (unsigned start = 0; start < width; start += Chunk) {
      memset(keys, 0, sizeof keys);
      uint32_t inputs[Chunk];
      for (unsigned i = 0; i < Chunk; ++i) {
        unsigned offset = mode == Full ? start + i : (i << 16) | (i & 15);
        inputs[i] = (g << 24) | offset;
      }
      for (unsigned id = 0; id < Entries; ++id) {
        for (unsigned i = 0; i < Chunk; ++i) {
          if (mode == Drop && !g && !id && i + 1 == Chunk)
            continue;
          uint32_t x = mode == Repeat && !g && !id && i == 1 ? 0 : inputs[i];
          entries[id].call(id, g, x, keys[i]);
        }
      }
      for (unsigned i = 0; i < Chunk; ++i) {
        if (last == buckets.end() || keys[i] != last->first)
          last = buckets.try_emplace(keys[i]).first;
        last->second.add(inputs[i]);
      }
    }
    for (auto &entry : entries)
      if (entry.steps != width)
        fail("incomplete comparison");
  }

  void report(unsigned g) const {
    printf("group %u\n", g);
    for (unsigned id = 0; id < Entries; ++id) {
      const auto &e = entries[id];
      printf("entry %s %u", names[id], e.steps);
      for (unsigned side = 0; side <= (id == Shift_pair); ++side)
        printf(" %016" PRIx64 " %u", e.sum[side], e.quiet[side]);
      printf("\n");
      for (auto &r : e.rows) {
        r.seen.report("trace");
        show(r.trace);
        printf("\n");
      }
    }
    for (auto &[key, n] : buckets) {
      n.report("joint");
      for (unsigned i = 0; i < Entries; ++i)
        if (key[i])
          printf(" %u.%u", i, unsigned(key[i]));
      printf("\n");
    }
    printf("end %u\n", g);
  }
};

struct Assignment {
  Group *groups;
  unsigned first;
};

void *worker(void *arg) {
  environment();
  auto &work = *static_cast<const Assignment *>(arg);
  for (unsigned g = work.first; g < Groups; g += jobs)
    work.groups[g].run(g);
  environment();
  return nullptr;
}

void sweep() {
  // exit() on a failed comparison runs static destructors even if other
  // threads are still modifying their rows. Keep the storage local and
  // destroy it only after joining every worker on the successful path.
  std::vector<Group> groups(Groups);
  SweepThread threads[Groups];
  Assignment work[Groups];
  for (unsigned i = 0; i < jobs; ++i) {
    work[i] = {groups.data(), i};
    sweep_start(&threads[i], worker, &work[i]);
  }
  for (unsigned i = 0; i < jobs; ++i)
    sweep_join(&threads[i]);
  for (unsigned g = 0; g < Groups; ++g)
    groups[g].report(g);
}

void witnesses() {
  environment();
  unsigned id;
  uint32_t input;
  while (scanf("%u %" SCNx32, &id, &input) == 2) {
    if (id >= Entries)
      fail("wrong entry");
    Entry e;
    uint32_t out[2];
    const Shifts *r;
    e.check(id, input, out, r);
    printf("%u %08x", id, input);
    show(*r);
    printf("\n");
  }
  if (!feof(stdin))
    fail("invalid witness");
  environment();
}

// Compare the actual probes at every site with wider multiplication.
// In particular, (512 << 23) would lose all high bits in a 32-bit result.
void controls() {
  unsigned tried = 0;
  for (unsigned i = 0; i < SITES; ++i) {
    for (unsigned w : {32u, 64u}) {
      uint64_t sign = UINT64_C(1) << (w - 1), max = sign + (sign - 1);
      for (unsigned n = 0; n < w; ++n) {
        uint64_t limit = (sign - 1) >> n;
        uint64_t inputs[] = {0, 1, 512, limit, limit + 1, sign - 1, sign, max};
        for (uint64_t x : inputs) {
          Shifts expected{};
          const uint64_t bit = UINT64_C(1) << (i % 64);
          __uint128_t exact = __uint128_t(x) * (UINT64_C(1) << n);
          expected.seen[i / 64] = bit;
          if (x >= sign)
            expected.negative[i / 64] = bit;
          else if (exact >= sign)
            expected.overflow[i / 64] = bit;
          uint64_t out;
          const Shifts *r = single(i, w, x, n, &out);
          if (out != (uint64_t(exact) & max) ||
              memcmp(r, &expected, sizeof expected))
            fail("wide multiplication and shift disagree");
          tried++;
        }
      }
    }
  }
  printf("shift controls %u\n", tried);
}
} // namespace

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  char *end;
  unsigned long n = strtoul(argv[1], &end, 10);
  if (*end || !n || n > Groups)
    return 2;
  jobs = n;
  if (!strcmp(argv[2], "controls")) {
    controls();
    return 0;
  }
  if (!strcmp(argv[2], "count32") || !strcmp(argv[2], "count64")) {
    unsigned width = argv[2][5] == '3' ? 32 : 64;
    uint64_t out;
    single(0, width, 0, width, &out);
    return 2;
  }
  if (!strcmp(argv[2], "witness")) {
    witnesses();
    return 0;
  }
  const char *const modes[] = {"full",   "sample",   "drop",
                               "repeat", "argument", "result",
                               "second", "missing",  "spurious"};
  unsigned k = 0;
  while (k < std::size(modes) && strcmp(argv[2], modes[k]))
    ++k;
  if (k == std::size(modes))
    return 2;
  mode = Mode(k);
  sweep();
  printf("complete %s %u %u %u\n", argv[2], Groups, Entries, SITES);
  return ferror(stdout) ? 1 : 0;
}
