// Canonical units for the widened-norm experiment. The smaller spacing
// is 2^(-p) in the binade [1,2). See docs/norm-cells.md.
#pragma once
#include <bit>
#include <cstdint>

struct Row {
  uint32_t d, n; // The distinguished leg is n * 2^-d, with n odd.
  uint32_t k, x; // Midpoint and the other leg, in the same units.
};
static_assert(sizeof(Row) == 16 && std::endian::native == std::endian::little);
