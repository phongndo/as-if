// One producer, two possible operations, one operation per 32-word packet.
// Both drivers compile this host code. No packet metadata goes to the GPU.
#ifndef ASIF_NAN_PACKET_H
#define ASIF_NAN_PACKET_H

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
  Lanes = 32,
  BatchPackets = 8192,
  PacketWords = (BatchPackets + 1) * Lanes,
  LowTags = 1 << 15,
  LowAlphabet = 1 + Lanes * LowTags,
  AllTags = 1 << 23,
  // The distinguished label contains Silent tags plus the ordinary symbol.
  Private = (1 + Lanes * AllTags + 255 * Lanes) / (1 + 255 * Lanes),
  Silent = AllTags - 255 * Private,
  SignalPackets = Lanes * (LowTags - 2),
  FiberPackets = LowAlphabet + SignalPackets,
  TrialPackets = FiberPackets + AllTags
};

static void packet_check(int ok, const char *reason) {
  if (!ok) {
    fprintf(stderr, "packet: %s\n", reason);
    exit(1);
  }
}

typedef struct {
  uint8_t low[Lanes], label[Lanes];
  uint32_t position;
  uint16_t bank;
} Messages;

// Return 0 outside the promised domain. Save two alternative encodings.
// Each decoder receives just its own public bytes and private symbol.
static int packet_encode(const uint32_t *x, Messages *s) {
  s->position = 0;
  s->bank = 0;
  for (unsigned i = 0; i < Lanes; ++i) {
    s->low[i] = (uint8_t)x[i];
    s->label[i] = 0;
    if ((x[i] & 0x7fffffffu) <= 0x7f800000u)
      continue;
    if (s->position)
      return 0;
    uint32_t tag = ((x[i] >> 31) << 22) | (x[i] & 0x003fffffu);
    s->position = 1 + i * LowTags + (tag >> 8);
    if (tag < Silent) {
      s->bank = (uint16_t)(1 + i * Silent + tag);
    } else {
      s->label[i] = (uint8_t)(1 + (tag - Silent) / Private);
      s->bank = (uint16_t)((tag - Silent) % Private);
    }
  }
  return 1;
}

typedef struct {
  unsigned lane;
  uint32_t tag;
} ExceptionTag;

static int packet_low(const uint8_t *labels, uint32_t symbol, ExceptionTag *t) {
  if (symbol >= LowAlphabet)
    return 0;
  t->lane = Lanes;
  t->tag = 0;
  if (symbol) {
    t->lane = (symbol - 1) >> 15;
    t->tag = (((symbol - 1) & 32767) << 8) | labels[t->lane];
  }
  return 1;
}

static int packet_free(const uint8_t *labels, uint16_t symbol,
                       ExceptionTag *t) {
  if (symbol >= Private)
    return 0;
  t->lane = Lanes;
  t->tag = 0;
  for (unsigned i = 0; i < Lanes; ++i) {
    if (!labels[i])
      continue;
    if (t->lane != Lanes)
      return 0;
    t->lane = i;
    t->tag = Silent + (labels[i] - 1) * Private + symbol;
  }
  if (t->lane == Lanes && symbol) {
    if (symbol > Lanes * Silent)
      return 0;
    t->lane = (symbol - 1) / Silent;
    t->tag = (symbol - 1) % Silent;
  }
  return 1;
}

typedef enum { AppleLog, CudaSine } Probe;

static uint32_t packet_restore(Probe probe, uint32_t result, unsigned i,
                               ExceptionTag t) {
  if (t.lane != i)
    return probe == CudaSine && result == 0x7fffffffu ? 0xffc00000u : result;
  return 0x7fc00000u | ((t.tag >> 22) << 31) | (t.tag & 0x003fffffu);
}

// Start with the complete witness class behind 32 zero low bytes.
// Include the signaling form of each NaN where it exists. Then vary
// the public bytes over all quiet tags. Place the full first nonzero
// nonlinear bucket at one fixed position to attain that bound too.
static uint32_t packet_case(unsigned ordinal, unsigned *lane) {
  if (!ordinal) {
    *lane = Lanes;
    return 0;
  }
  if (ordinal < LowAlphabet) {
    unsigned d = (ordinal - 1) % LowTags;
    *lane = (ordinal - 1) / LowTags;
    return 0x7fc00000u + (d / 16384u) * 0x80000000u + (d % 16384u) * 256u;
  }
  if (ordinal < FiberPackets) {
    unsigned d = ordinal - LowAlphabet;
    *lane = d % Lanes;
    unsigned nonzero = d / Lanes;
    return 0x7f800000u + (nonzero / 16383u) * 0x80000000u +
           (1 + nonzero % 16383u) * 256u;
  }
  unsigned tag = ordinal - FiberPackets;
  *lane = (tag >= Silent && tag < Silent + Private) ? 0 : tag % Lanes;
  return 0x7fc00000u + (tag / 4194304u) * 0x80000000u + tag % 4194304u;
}

static void packet_controls(void) {
  uint32_t xs[Lanes] = {0x7f800000u, 0x80000000u};
  Messages m;
  ExceptionTag t;
  packet_check(packet_encode(xs, &m) && !m.bank && !m.position,
               "ordinary encodings");
  packet_check(!packet_low(m.low, LowAlphabet, &t), "unused low code");
  packet_check(!packet_free(m.label, Private, &t), "unused private code");
  packet_check(!packet_free(m.label, 1 + Lanes * Silent, &t),
               "unused ordinary code");
  m.label[0] = 1;
  m.label[Lanes - 1] = 255;
  packet_check(!packet_free(m.label, 0, &t), "two forced positions");
  xs[0] = 0x7f800001u;
  xs[Lanes - 1] = 0xffc00000u;
  packet_check(!packet_encode(xs, &m), "second NaN");
  for (unsigned i = 0; i < Lanes; ++i)
    xs[i] = 0xff800000u;
  xs[Lanes - 1] = 0xffffffffu;
  packet_check(packet_encode(xs, &m) && m.position == LowAlphabet - 1 &&
                   m.label[Lanes - 1] == 255 && m.bank == Private - 1,
               "last symbols");
  packet_check(packet_free(m.label, m.bank, &t) && t.lane == Lanes - 1 &&
                   t.tag == AllTags - 1,
               "last tag");
  packet_check(packet_low(m.low, m.position, &t) && t.lane == Lanes - 1 &&
                   t.tag == AllTags - 1,
               "last low tag");
}

typedef void (*PacketLaunch)(const uint32_t *, uint32_t *, unsigned);
typedef uint32_t (*PacketCPU)(unsigned, uint32_t);

// Only a few megabytes of host state are live. This experiment measures
// information and exact outputs, without a timing or footprint claim.
static void packet_run(Probe probe, PacketLaunch launch, PacketCPU cpu) {
  static uint32_t in[PacketWords], out[PacketWords];
  static Messages saved[BatchPackets];
  static uint8_t seen[LowAlphabet], banked[Private];
  packet_controls();
  unsigned positive = 0, negative = 0, truncated = 0, lanes = 0;
  unsigned codewords = 0, freewords = 0, guards = 0;
  unsigned function = probe == CudaSine ? 2 : 10;
  uint32_t marker = probe == CudaSine ? 0x7fffffffu : 0x7fc00000u;
  uint32_t ordinary = probe == CudaSine ? 0xffc00000u : 0x7fc00000u;
  memset(seen, 0, sizeof seen);
  memset(banked, 0, sizeof banked);
  for (unsigned base = 0; base < TrialPackets;) {
    unsigned n = TrialPackets - base;
    if (n > BatchPackets)
      n = BatchPackets;
    for (unsigned j = 0; j < n; j++) {
      unsigned at;
      uint32_t word = packet_case(base + j, &at);
      uint32_t *x = in + j * Lanes;
      for (unsigned i = 0; i < Lanes; ++i)
        x[i] = i == at ? word : 0xff800000u;
      packet_check(packet_encode(x, &saved[j]), "unexpected second NaN");
    }
    // Every answer on the lower-bound class is the same marker.
    // Append distinct finite probes so a constant or stale reply for a
    // whole launch cannot pass. Do not count these as packet trials.
    unsigned first = n * Lanes;
    for (unsigned i = 0; i < Lanes; ++i)
      in[first + i] = 0x3f000000u + 64 * (guards + i);
    memset(out, 0xff, (first + Lanes) * sizeof *out);
    launch(in, out, first + Lanes);
    for (unsigned i = 0; i < Lanes; ++i) {
      uint32_t x = 0x3f000000u + 64 * guards++;
      uint32_t ref = cpu(function, x);
      packet_check(in[first + i] == x && out[first + i] == ref && ref != marker,
                   "finite guard");
    }
    for (unsigned j = 0; j < n; ++j) {
      unsigned row = base + j, at;
      uint32_t word = packet_case(row, &at);
      const Messages *s = &saved[j];
      ExceptionTag low, freeTag, shortTag;
      packet_check(packet_low(s->low, s->position, &low), "low-byte code");
      packet_check(packet_low(s->low, s->position & 0xfffffu, &shortTag),
                   "20-bit code");
      packet_check(packet_free(s->label, s->bank, &freeTag), "nonlinear code");
      packet_check(low.lane == at && freeTag.lane == at &&
                       low.tag == freeTag.tag,
                   "different recovered positions or tags");
      if (row < LowAlphabet) {
        packet_check(!seen[s->position], "reused low code");
        seen[s->position] = 1;
        ++codewords;
      } else if (row >= FiberPackets + Silent &&
                 row < FiberPackets + Silent + Private) {
        packet_check(!banked[s->bank] && s->label[0] == 1,
                     "first nonlinear bucket");
        banked[s->bank] = 1;
        ++freewords;
      }
      for (unsigned i = 0; i < Lanes; ++i) {
        unsigned k = j * Lanes + i;
        uint32_t x = i == at ? word : 0xff800000u;
        if (row < FiberPackets)
          packet_check(!s->low[i], "unexpected low byte");
        packet_check(in[k] == x, "changed input");
        uint32_t ref = cpu(function, x);
        packet_check(ref == (i == at ? x | 0x00400000u : ordinary),
                     "host prediction");
        packet_check(out[k] == marker, "device prediction");
        packet_check(packet_restore(probe, out[k], i, low) == ref,
                     "low recovery");
        packet_check(packet_restore(probe, out[k], i, freeTag) == ref,
                     "nonlinear recovery");
        if (row < FiberPackets) {
          ExceptionTag absent = {Lanes, 0};
          uint32_t cleared = packet_restore(probe, out[k], i, absent);
          positive += low.tag == 0 && cleared != ref;
          negative += low.tag == 0x400000u && cleared != ref;
          truncated += packet_restore(probe, out[k], i, shortTag) != ref;
        }
        ++lanes;
      }
    }
    base += n;
  }
  packet_check(guards ==
                   ((TrialPackets + BatchPackets - 1) / BatchPackets) * Lanes,
               "guard coverage");
  packet_check(lanes == TrialPackets * Lanes && codewords == LowAlphabet &&
                   freewords == Private,
               "incomplete packets");
  packet_check(positive == (probe == CudaSine ? Lanes : 0) &&
                   negative == (probe == AppleLog ? Lanes : 0) &&
                   truncated == 2,
               "unexpected cheaper-code errors");
  printf(
      "packets %s rows=%u lanes=%u guards=%u low=%u free=%u drop-positive=%u "
      "drop-negative=%u truncate=%u\n",
      probe == CudaSine ? "cuda-sine" : "metal-log", (unsigned)TrialPackets,
      lanes, guards, codewords, freewords, positive, negative, truncated);
}

#endif
