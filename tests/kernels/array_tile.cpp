// Compare array_tile.hpp with DuckDB's scalar kernels. Built by array_tile.py.
// usage: test TRIALS [any-nan]. Without the second argument the bits of a NaN count too.
#include "array_tile.hpp"

#include <cinttypes>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace duckdb;

static uint64_t state;
static uint64_t Draw() {
	state ^= state << 13;
	state ^= state >> 7;
	state ^= state << 17;
	return state * 0x2545F4914F6CDD1DULL;
}
static double Unit() {
	return std::ldexp(double(Draw() >> 11), -53);
}

template <class TYPE>
struct Word;
template <>
struct Word<float> {
	typedef uint32_t U;
	static constexpr int EXPONENT = 23, BIAS = 127;
};
template <>
struct Word<double> {
	typedef uint64_t U;
	static constexpr int EXPONENT = 52, BIAS = 1023;
};

// 0: values as in embeddings, 1: any finite magnitude, 2: small integers with many ties and zeros,
// 3: kind 1 with infinities, both zeros and NaNs of either sign with payloads, 4: subnormal products
template <class TYPE>
static TYPE Value(const int kind) {
	typedef Word<TYPE> W;
	typedef typename W::U U;
	if (kind == 0) {
		return TYPE(Unit() + Unit() + Unit() - 1.5);
	}
	if (kind == 2) {
		return TYPE(int(Draw() % 9) - 4);
	}
	U bits = U(Draw() >> (64 - 8 * sizeof(U)));
	const U fraction = (U(1) << W::EXPONENT) - 1, top = U(2 * W::BIAS + 1);
	if (kind == 4) {
		const U exponent = U(W::BIAS / 2 + int(Draw() % 24) - 12);
		bits = (bits & ~(top << W::EXPONENT)) | exponent << W::EXPONENT;
	} else if (kind == 3 && Draw() % 40 == 0) {
		const U sign = U(Draw() & 1) << (8 * sizeof(U) - 1);
		const U choices[] = {0, top << W::EXPONENT, top << W::EXPONENT | (U(1) << (W::EXPONENT - 1)) | (bits & 255)};
		bits = sign | choices[Draw() % 3];
	} else if ((bits >> W::EXPONENT & top) == top) {
		bits &= fraction;
	}
	TYPE value;
	memcpy(&value, &bits, sizeof(value));
	return value;
}

static uint64_t rows_seen, tiled, wrong, nans, other_nans;
static bool any_nan;

template <class OP, class TYPE>
static void Case(const int kind, const idx_t rows, const idx_t size, const int fixed) {
	std::vector<TYPE> x(rows * size), y(rows * size), want(2 * rows, TYPE(7)), found(2 * rows, TYPE(7));
	for (auto &v : x) {
		v = Value<TYPE>(kind);
	}
	for (auto &v : y) {
		v = Value<TYPE>(kind);
	}
	std::vector<const TYPE *> lhs(rows), rhs(rows);
	std::vector<sel_t> targets(rows);
	for (idx_t r = 0, to = 0; r < rows; r++) {
		// Rows in any order, results with gaps, as after a filter or with nulls
		lhs[r] = &x[fixed == 1 ? 0 : (Draw() % 8 ? r : Draw() % rows) * size];
		rhs[r] = &y[fixed == 2 ? 0 : (Draw() % 8 ? r : Draw() % rows) * size];
		to += to - r < rows && Draw() % 4 == 0;
		targets[r] = sel_t(to++);
	}
	for (idx_t r = 0; r < rows; r++) {
		want[targets[r]] = OP::Operation(lhs[r], rhs[r], size);
	}
	ArrayTileFold<OP>(lhs.data(), rhs.data(), fixed == 1, fixed == 2, rows, size, found.data(), targets.data());
	tiled += rows / array_tile::Block<TYPE>::ROWS * array_tile::Block<TYPE>::ROWS;
	for (idx_t r = 0; r < 2 * rows; r++) {
		nans += want[r] != want[r];
		if (memcmp(&want[r], &found[r], sizeof(TYPE)) == 0) {
			continue;
		}
		if (any_nan && want[r] != want[r] && found[r] != found[r]) {
			other_nans++;
		} else if (!wrong++) {
			printf("first difference: %zu-byte type, kind %d, %" PRIu64 " rows of %" PRIu64 ", fixed %d: %a is not %a\n",
			       sizeof(TYPE), kind, uint64_t(rows), uint64_t(size), fixed, double(found[r]), double(want[r]));
		}
	}
	rows_seen += rows;
}

template <class TYPE>
static void Trial() {
	const int kind = int(Draw() % 5), fixed = int(Draw() % 3);
	const idx_t rows = 1 + Draw() % 70, size = 1 + (Draw() % 8 ? Draw() % 80 : Draw() % 800);
	switch (Draw() % 5) {
	case 0:
		return Case<InnerProductOp, TYPE>(kind, rows, size, fixed);
	case 1:
		return Case<NegativeInnerProductOp, TYPE>(kind, rows, size, fixed);
	case 2:
		return Case<DistanceOp, TYPE>(kind, rows, size, fixed);
	case 3:
		return Case<CosineSimilarityOp, TYPE>(kind, rows, size, fixed);
	default:
		return Case<CosineDistanceOp, TYPE>(kind, rows, size, fixed);
	}
}

int main(int argc, char **argv) {
	const long trials = argc > 1 ? atol(argv[1]) : 100000;
	any_nan = argc > 2;
	state = 1;
	for (long i = 0; i < trials; i++) {
		Trial<float>();
		Trial<double>();
	}
	printf("%" PRIu64 " rows, %" PRIu64 " side by side, %" PRIu64 " NaN, %" PRIu64 " of them other NaNs, %" PRIu64
	       " wrong\n",
	       rows_seen, tiled, nans, other_nans, wrong);
	return wrong != 0;
}
