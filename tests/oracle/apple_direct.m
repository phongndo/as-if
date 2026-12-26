// Direct comparison of Metal and every NEON lane against a single
// evaluation of candidate.c on the same host. See apple_direct.py.
#include "../../kernels/aarch64/math_core_neon.h"
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <fenv.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

#if !defined(__APPLE__) || !defined(__aarch64__) || defined(__FAST_MATH__)
#error "requires Apple silicon and strict floating point"
#endif
_Static_assert(FLT_MANT_DIG == 24 && FLT_RADIX == 2 && sizeof(float) == 4 &&
                   FLT_EVAL_METHOD == 0 && FLT_MAX_EXP == 128 &&
                   __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__,
               "requires little-endian binary32");

static const struct {
  const char *name;
  float32x4_t (*run)(float32x4_t);
} functions[] = {
#define FUNCTION(name) {#name, as_if_##name##_neon},
#include "functions.inc"
#undef FUNCTION
};
float candidate(unsigned index, float x);

enum {
  Count = sizeof functions / sizeof *functions,
  Tile = 1 << 12,
  Block = 1 << 24,
  Blocks = 256,
  Metal = 4,
  Channels = 5
};
_Static_assert((uint64_t)Block *Blocks == (UINT64_C(1) << 32), "full domain");

enum Fault {
  Clean,
  NegativeZero,
  Hole,
  Scalar,
  CommonSignal,
  Payload,
  Omit,
  Repeat,
  WrongInput,
  Lane0,
  Lane1,
  Lane2,
  Lane3,
  Tag,
  NoSign,
  NoLow,
  WrongFunction,
  LogClean,
  LogShared,
  LogCPU,
  LogDevice
};
static const char *const controls[] = {
    "clean",     "zero",           "hole",      "scalar",     "signal",
    "payload",   "omit",           "repeat",    "input",      "lane0",
    "lane1",     "lane2",          "lane3",     "tag",        "no-sign",
    "no-low",    "wrong-function", "log-clean", "log-shared", "log-cpu",
    "log-device"};

typedef struct {
  uint32_t compared, wrong, payload;
} Check;

typedef struct {
  uint32_t scalar, misplaced, uncovered, quiet;
  uint32_t inputNaNs, canonical, reconstructed, different;
  uint32_t logWords, wrongCPU, wrongDevice;
  uint64_t sum;
  Check check[Channels];
} Report;

static void require(int ok, const char *message) {
  if (!ok) {
    fprintf(stderr, "apple-direct: %s\n", message);
    exit(2);
  }
}

static void environment(void) {
  uint64_t v;
  __asm__ volatile("mrs %0, fpcr" : "=r"(v));
  require(fegetround() == FE_TONEAREST && !(v & 0x01c09f03u),
          "requires nearest-even, gradual underflow and masked traps");
}

// An involution. Keep consecutive groups of four together, and let each
// tile include both signs and widely separated exponents.
static uint32_t word(uint32_t slot) { return slot ^ ((slot & 0xff0u) << 20); }

// Same scalar summary as neon_sweep.c. It never decides a device comparison.
static uint64_t mix(uint64_t z) {
  z = (z ^ z >> 30) * UINT64_C(0xbf58476d1ce4e5b9);
  z = (z ^ z >> 27) * UINT64_C(0x94d049bb133111eb);
  return z ^ z >> 31;
}

static void compare(Check *c, uint32_t got, uint32_t want, uint32_t x,
                    unsigned channel, uint8_t *seen, int trace) {
  c->compared++;
  *seen |= 1u << channel;
  uint32_t a = got & 0x7fffffff, b = want & 0x7fffffff;
  if (a >= 0x7fc00000 && b >= 0x7fc00000) {
    c->payload += got != want;
  } else if (got != want || a > 0x7f800000 || b > 0x7f800000) {
    if (!c->wrong && trace)
      fprintf(stderr, "channel=%u x=%08x got=%08x want=%08x\n", channel, x, got,
              want);
    c->wrong++;
  }
}

// For any fixed lane, the four passes take the four different residues
// modulo four. Within a residue, XOR permutes the group indices. Thus
// every word occupies each lane once, in four different neighborhoods.
static unsigned offset(unsigned group, unsigned pass, unsigned lane) {
  static const unsigned stride[] = {0, 4, 16, 1024};
  return (group ^ (lane * stride[pass])) + ((lane + pass) & 3);
}

// The message can be formed without knowing which function will run.
// The decoder sees only this message, the function and the device result.
static uint32_t message(uint32_t x) {
  if ((x & 0x7fffffffu) <= 0x7f800000u)
    return 0;
  return (x & 0x003fffffu) | ((x >> 9) & 0x00400000u);
}

static int preserves(const char *name) {
  static const char *const fixed[] = {
      "erfinvf", "normcdfinvf", "rcbrtf", "erfcinvf", "tgammaf",
      "lgammaf", "j0f",         "j1f",    "y0f",      "y1f"};
  for (unsigned i = 0; i < sizeof fixed / sizeof *fixed; i++)
    if (!strcmp(name, fixed[i]))
      return 0;
  return 1;
}

static uint32_t decode(int keep, uint32_t tag, uint32_t result) {
  if (!keep)
    return result;
  return result | (tag & 0x003fffffu) | ((tag & 0x00400000u) << 9);
}

static Report evaluate(unsigned f, uint32_t base, const uint32_t *in,
                       const uint32_t *device, enum Fault fault) {
  environment();
  Report r = {0};
  uint32_t reference[Tile];
  uint8_t seen[Tile] = {0};
  int keep = preserves(functions[f].name);
  int checkLog = !strcmp(functions[f].name, "logf");
  for (unsigned i = 0; i < Tile; i++) {
    uint32_t x = in[i];
    r.misplaced += word(x) != base + i;
    float argument, value;
    memcpy(&argument, &x, 4);
    value = candidate(f, argument);
    uint32_t w;
    memcpy(&w, &value, 4);
    if (!i && fault == Scalar)
      w ^= 1;
    if (!i && fault == CommonSignal)
      w = 0x7f800001u;
    if (!i && fault == Payload)
      w = 0x7fc00123u;
    if (fault == LogShared && i == 16)
      w = 0xffc00000u;
    if (fault == LogCPU && i == 1)
      w ^= 1u;
    reference[i] = w;
    r.scalar++;
    int quiet = (w & 0x7fffffffu) >= 0x7fc00000u;
    r.quiet += quiet;
    r.sum += mix((uint64_t)x << 32 | (quiet ? 0x7fc00000u : w));
    if (fault != Omit || i + 1 != Tile)
      compare(&r.check[Metal], device[i], w, x, Metal, &seen[i],
              fault == Clean);
    if ((x & 0x7fffffffu) > 0x7f800000u) {
      r.inputNaNs++;
      r.canonical += device[i] == 0x7fc00000u;
    }
    // A separate raw prediction for every NaN and every negative
    // nonzero input, including -infinity. Neither the message nor
    // the answer from the other processor is the expected value.
    if (checkLog && x > 0x7f800000u && x != 0x80000000u) {
      uint32_t cpu =
          ((x & 0x7fffffffu) > 0x7f800000u) ? (x | 0x00400000u) : 0x7fc00000u;
      r.logWords++;
      r.wrongCPU += w != cpu;
      r.wrongDevice += device[i] != 0x7fc00000u;
    }
    uint32_t tag = message(x);
    if (fault == NoSign && !i)
      tag &= 0x003fffffu;
    if (fault == NoLow && i == 1)
      tag &= ~1u;
    int use = keep || (fault == WrongFunction && i == 1);
    uint32_t restored = decode(use, tag, device[i]);
    r.reconstructed++;
    if (restored != w) {
      if (!r.different && fault == Clean)
        fprintf(stderr, "%s x=%08x tag=%06x gpu=%08x restored=%08x want=%08x\n",
                functions[f].name, x, tag, device[i], restored, w);
      r.different++;
    }
  }
  for (unsigned pass = 0; pass < 4; pass++) {
    for (unsigned group = 0; group < Tile; group += 4) {
      uint32_t v[4], y[4], pos[4];
      for (unsigned lane = 0; lane < 4; lane++) {
        unsigned i = offset(group, pass, lane);
        if (fault == Repeat && !group && !pass && !lane)
          i = 4;
        pos[lane] = i;
        v[lane] = in[i];
      }
      float32x4_t result =
          functions[f].run(vreinterpretq_f32_u32(vld1q_u32(v)));
      vst1q_u32(y, vreinterpretq_u32_f32(result));
      for (unsigned lane = 0; lane < 4; lane++) {
        unsigned i = pos[lane];
        if (!i && fault == Lane0 + lane)
          y[lane] ^= 1;
        if (!i && fault == CommonSignal)
          y[lane] = 0x7f800001u;
        if (!i && fault == Payload)
          y[lane] = 0xffc00456u;
        if (fault == LogShared && i == 16)
          y[lane] = 0xffc00000u;
        compare(&r.check[lane], y[lane], reference[i], v[lane], lane, &seen[i],
                fault == Clean);
      }
    }
  }
  for (unsigned i = 0; i < Tile; i++)
    r.uncovered += seen[i] != (1u << Channels) - 1;
  environment();
  return r;
}

static id<MTLCommandQueue> queue;
static id<MTLComputePipelineState> pipeState;
static id<MTLBuffer> input, result, unused;

static void setup(void) {
  id<MTLDevice> gpu = MTLCreateSystemDefaultDevice();
  NSError *error = nil;
  NSString *src = [NSString
      stringWithContentsOfFile:@"kernels/metal/asif_math_core_cr.metal"
                      encoding:NSUTF8StringEncoding
                         error:&error];
  require(gpu && src, "missing device or shader");
  MTLCompileOptions *opts = [MTLCompileOptions new];
  opts.mathMode = MTLMathModeSafe;
  opts.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
  id<MTLLibrary> lib = [gpu newLibraryWithSource:src options:opts error:&error];
  id<MTLFunction> fn = [lib newFunctionWithName:@"k_math_core_eval"];
  if (fn)
    pipeState = [gpu newComputePipelineStateWithFunction:fn error:&error];
  if (!pipeState)
    NSLog(@"pipeline error: %@", error);
  queue = [gpu newCommandQueue];
  size_t bytes = Block * sizeof(uint32_t);
  input = [gpu newBufferWithLength:bytes options:MTLResourceStorageModeShared];
  result = [gpu newBufferWithLength:bytes options:MTLResourceStorageModeShared];
  unused = [gpu newBufferWithLength:bytes
                            options:MTLResourceStorageModePrivate];
  require(pipeState && queue && input && result && unused, "Metal setup");
  printf("device %s\n", gpu.name.UTF8String);
}

static void launch(uint32_t f, uint32_t n) {
  id<MTLCommandBuffer> cmd = [queue commandBuffer];
  id<MTLComputeCommandEncoder> enc = [cmd computeCommandEncoder];
  require(cmd && enc, "command encoder");
  [enc setComputePipelineState:pipeState];
  [enc setBuffer:input offset:0 atIndex:0];
  [enc setBuffer:result offset:0 atIndex:1];
  [enc setBuffer:unused offset:0 atIndex:2];
  [enc setBytes:&f length:sizeof f atIndex:3];
  [enc setBytes:&n length:sizeof n atIndex:4];
  [enc dispatchThreads:MTLSizeMake(n, 1, 1)
      threadsPerThreadgroup:MTLSizeMake(pipeState.threadExecutionWidth, 1, 1)];
  [enc endEncoding];
  [cmd commit];
  [cmd waitUntilCompleted];
  if (cmd.status != MTLCommandBufferStatusCompleted)
    NSLog(@"Metal error at %s: %@", functions[f].name, cmd.error);
  require(cmd.status == MTLCommandBufferStatusCompleted, "command failed");
}

static int block(unsigned f, uint32_t base, unsigned n, enum Fault fault) {
  static Report tiles[Block / Tile];
  uint32_t *x = input.contents, *y = result.contents;
  dispatch_queue_t pool = dispatch_get_global_queue(QOS_CLASS_UTILITY, 0);
  memset(tiles, 0, sizeof tiles);
  dispatch_apply(n / Tile, pool, ^(size_t t) {
    for (unsigned i = t * Tile; i < (t + 1) * Tile; i++) {
      x[i] = word(base + i);
      y[i] = 0x7f800001u; // Missing writes must fail, even on NaN inputs.
    }
  });
  if (fault == WrongInput)
    x[0] = x[1];
  launch(f, n);
  if (fault == NegativeZero)
    y[0] ^= 0x80000000u;
  if (fault == Hole || fault == CommonSignal)
    y[0] = 0x7f800001u;
  if (fault == Payload)
    y[0] = 0xffc00456u;
  // Change every compared path at the same negative finite input.
  // Even reconstruction still succeeds. Only the raw prediction fails.
  if (fault == LogShared || fault == LogDevice)
    y[16] = 0xffc00000u;
  dispatch_apply(n / Tile, pool, ^(size_t t) {
    unsigned b = t * Tile;
    tiles[t] = evaluate(f, base + b, x + b, y + b, fault);
  });

  Report r = {0};
  for (unsigned i = 0; i < n / Tile; i++) {
    Report *t = &tiles[i];
    r.scalar += t->scalar;
    r.misplaced += t->misplaced;
    r.uncovered += t->uncovered;
    r.quiet += t->quiet;
    r.inputNaNs += t->inputNaNs;
    r.canonical += t->canonical;
    r.reconstructed += t->reconstructed;
    r.different += t->different;
    r.logWords += t->logWords;
    r.wrongCPU += t->wrongCPU;
    r.wrongDevice += t->wrongDevice;
    r.sum += t->sum;
    for (unsigned j = 0; j < Channels; j++) {
      r.check[j].compared += t->check[j].compared;
      r.check[j].wrong += t->check[j].wrong;
      r.check[j].payload += t->check[j].payload;
    }
  }
  printf("%s %s %08x %u %u %u %u %016" PRIx64, controls[fault],
         functions[f].name, base, r.scalar, r.misplaced, r.uncovered, r.quiet,
         r.sum);
  int failed = r.scalar != n || r.misplaced || r.uncovered;
  for (unsigned j = 0; j < Channels; j++) {
    Check c = r.check[j];
    printf(" %u/%u/%u", c.compared, c.wrong, c.payload);
    failed |= c.compared != n || c.wrong || c.payload > r.quiet;
  }
  printf(" %u/%u %u/%u", r.inputNaNs, r.canonical, r.reconstructed,
         r.different);
  failed |= r.inputNaNs != r.canonical || r.reconstructed != n || r.different;
  if (!strcmp(functions[f].name, "logf")) {
    printf(" %u/%u/%u", r.logWords, r.wrongCPU, r.wrongDevice);
    failed |= r.logWords != r.quiet || r.wrongCPU || r.wrongDevice;
  }
  require(printf("\n") > 0 && !fflush(stdout), "output");
  return failed;
}

int main(int argc, char **argv) {
  @autoreleasepool {
    setup();
    int failed = 0;
    if (argc == 2 && !strcmp(argv[1], "--controls")) {
      require(!strcmp(functions[2].name, "sinf"), "control requires sinf");
      for (unsigned i = 0; i < Tag; i++)
        failed |= block(2, 0, Tile, (enum Fault)i);
      require(!strcmp(functions[0].name, "exp2f") &&
                  !strcmp(functions[42].name, "erfinvf"),
              "NaN controls");
      for (unsigned i = Tag; i <= WrongFunction; i++)
        failed |= block(i == WrongFunction ? 42 : 0, 0xffc00000u, Tile,
                        (enum Fault)i);
      require(!strcmp(functions[10].name, "logf") &&
                  word(0xffc00010u) == 0xfec00010u,
              "log controls");
      for (unsigned i = LogClean; i <= LogDevice; i++)
        failed |= block(10, 0xffc00000u, Tile, (enum Fault)i);
    } else if (argc == 1) {
      for (unsigned f = 0; f < Count; f++)
        for (unsigned i = 0; i < Blocks; i++)
          @autoreleasepool {
            if (block(f, i * Block, Block, Clean))
              return 1;
          }
    } else
      return 2;
    return failed;
  }
}
