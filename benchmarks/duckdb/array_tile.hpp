#pragma once
#include "core_functions/array_kernels.hpp"

#include <cstring>
#include <type_traits>

// The kernels in array_kernels.hpp add the terms of one row in index order, so each addition waits
// for the previous one. Here every lane of a vector holds the running sum of its own row. A square
// block of elements is transposed, and its columns are added in index order. Each row still gets the
// additions of the scalar loop in the same order, so each result has the same bits.
#if defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 12)
#define DUCKDB_ARRAY_TILE

namespace duckdb {
namespace array_tile {

#ifdef __AVX__
static constexpr idx_t VECTOR_BYTES = 32;
#else
static constexpr idx_t VECTOR_BYTES = 16;
#endif

template <class TYPE>
struct Lanes {
	static constexpr idx_t COUNT = VECTOR_BYTES / sizeof(TYPE);
	typedef TYPE V __attribute__((vector_size(VECTOR_BYTES)));

	static V Load(const TYPE *from) {
		V to;
		memcpy(&to, from, sizeof(V));
		return to;
	}
	static V Fill(const TYPE x) {
		return V {} + x;
	}
};

template <class V>
static void Transpose(V (&v)[2]) {
	const V a = v[0], b = v[1];
	v[0] = __builtin_shufflevector(a, b, 0, 2);
	v[1] = __builtin_shufflevector(a, b, 1, 3);
}

#ifdef __AVX__
// Four rows of DOUBLE, or eight of FLOAT as two halves of four
static void Transpose(Lanes<double>::V (&v)[4]) {
	const auto a = __builtin_shufflevector(v[0], v[1], 0, 4, 2, 6);
	const auto b = __builtin_shufflevector(v[0], v[1], 1, 5, 3, 7);
	const auto c = __builtin_shufflevector(v[2], v[3], 0, 4, 2, 6);
	const auto d = __builtin_shufflevector(v[2], v[3], 1, 5, 3, 7);
	v[0] = __builtin_shufflevector(a, c, 0, 1, 4, 5);
	v[1] = __builtin_shufflevector(b, d, 0, 1, 4, 5);
	v[2] = __builtin_shufflevector(a, c, 2, 3, 6, 7);
	v[3] = __builtin_shufflevector(b, d, 2, 3, 6, 7);
}
static void Transpose(Lanes<float>::V (&v)[8]) {
	for (idx_t h = 0; h < 8; h += 4) {
		const auto a = __builtin_shufflevector(v[h], v[h + 1], 0, 8, 1, 9, 4, 12, 5, 13);
		const auto b = __builtin_shufflevector(v[h], v[h + 1], 2, 10, 3, 11, 6, 14, 7, 15);
		const auto c = __builtin_shufflevector(v[h + 2], v[h + 3], 0, 8, 1, 9, 4, 12, 5, 13);
		const auto d = __builtin_shufflevector(v[h + 2], v[h + 3], 2, 10, 3, 11, 6, 14, 7, 15);
		v[h] = __builtin_shufflevector(a, c, 0, 1, 8, 9, 4, 5, 12, 13);
		v[h + 1] = __builtin_shufflevector(a, c, 2, 3, 10, 11, 6, 7, 14, 15);
		v[h + 2] = __builtin_shufflevector(b, d, 0, 1, 8, 9, 4, 5, 12, 13);
		v[h + 3] = __builtin_shufflevector(b, d, 2, 3, 10, 11, 6, 7, 14, 15);
	}
	for (idx_t k = 0; k < 4; k++) {
		const auto a = v[k], b = v[k + 4];
		v[k] = __builtin_shufflevector(a, b, 0, 1, 2, 3, 8, 9, 10, 11);
		v[k + 4] = __builtin_shufflevector(a, b, 4, 5, 6, 7, 12, 13, 14, 15);
	}
}
#else
static void Transpose(Lanes<float>::V (&v)[4]) {
	const auto a = __builtin_shufflevector(v[0], v[1], 0, 4, 1, 5);
	const auto b = __builtin_shufflevector(v[0], v[1], 2, 6, 3, 7);
	const auto c = __builtin_shufflevector(v[2], v[3], 0, 4, 1, 5);
	const auto d = __builtin_shufflevector(v[2], v[3], 2, 6, 3, 7);
	v[0] = __builtin_shufflevector(a, c, 0, 1, 4, 5);
	v[1] = __builtin_shufflevector(a, c, 2, 3, 6, 7);
	v[2] = __builtin_shufflevector(b, d, 0, 1, 4, 5);
	v[3] = __builtin_shufflevector(b, d, 2, 3, 6, 7);
}
#endif

// The statements of the scalar loops, so that a compiler fuses the same products. FIXED means that
// y is the same row for every x. Its norm is then summed once.
struct Product {
	static constexpr idx_t SUMS = 1;
	template <class V>
	static void Step(V *sums, const V &x, const V &y) {
		sums[0] += x * y;
	}
};
struct SquaredDifference {
	static constexpr idx_t SUMS = 1;
	template <class V>
	static void Step(V *sums, const V &x, const V &y) {
		const V diff = x - y;
		sums[0] += diff * diff;
	}
};
template <bool FIXED>
struct Cosine {
	static constexpr idx_t SUMS = FIXED ? 2 : 3;
	template <class V>
	static void Step(V *sums, const V &x, const V &y) {
		sums[0] += x * y;
		sums[1] += x * x;
		if (!FIXED) {
			sums[2] += y * y;
		}
	}
};

template <class OP, bool FIXED>
struct Terms;
template <bool FIXED>
struct Terms<InnerProductOp, FIXED> : Product {
	template <class TYPE>
	static TYPE Finish(const TYPE product, const TYPE, const TYPE) {
		return product;
	}
};
template <bool FIXED>
struct Terms<NegativeInnerProductOp, FIXED> : Product {
	template <class TYPE>
	static TYPE Finish(const TYPE product, const TYPE, const TYPE) {
		return -product;
	}
};
template <bool FIXED>
struct Terms<DistanceOp, FIXED> : SquaredDifference {
	template <class TYPE>
	static TYPE Finish(const TYPE squares, const TYPE, const TYPE) {
		return std::sqrt(squares);
	}
};
template <bool FIXED>
struct Terms<CosineSimilarityOp, FIXED> : Cosine<FIXED> {
	template <class TYPE>
	static TYPE Finish(const TYPE product, const TYPE norm_x, const TYPE norm_y) {
		auto similarity = product / std::sqrt(norm_x * norm_y);
		return std::max(static_cast<TYPE>(-1.0), std::min(similarity, static_cast<TYPE>(1.0)));
	}
};
template <bool FIXED>
struct Terms<CosineDistanceOp, FIXED> : Cosine<FIXED> {
	template <class TYPE>
	static TYPE Finish(const TYPE product, const TYPE norm_x, const TYPE norm_y) {
		return static_cast<TYPE>(1.0) - Terms<CosineSimilarityOp, FIXED>::Finish(product, norm_x, norm_y);
	}
};

// Two squares per step keep two additions in flight.
template <class TYPE>
struct Block {
	static constexpr idx_t LANES = Lanes<TYPE>::COUNT;
	static constexpr idx_t SQUARES = 2;
	static constexpr idx_t ROWS = LANES * SQUARES;
};

// sums[k][r] becomes sum k of x[r] and y[r], or of x[r] and y[0] if FIXED. Every row starts a new
// stream for the hardware prefetcher, so the block fetches the rows `ahead` places further on.
template <class TERMS, bool FIXED, class TYPE>
static void Fold(const TYPE *const *x, const TYPE *const *y, const idx_t size, const idx_t ahead,
                 TYPE (*sums)[Block<TYPE>::ROWS]) {
	typedef Lanes<TYPE> L;
	typedef typename L::V V;
	constexpr idx_t LANES = Block<TYPE>::LANES;
	V total[Block<TYPE>::SQUARES][TERMS::SUMS];
	memset(total, 0, sizeof(total));

	idx_t i = 0;
	for (; i + LANES <= size; i += LANES) {
		if (ahead && i % (64 / sizeof(TYPE)) == 0) {
			for (idx_t r = 0; r < Block<TYPE>::ROWS; r++) {
				__builtin_prefetch(x[r + ahead] + i);
				if (!FIXED) {
					__builtin_prefetch(y[r + ahead] + i);
				}
			}
		}
		for (idx_t square = 0; square < Block<TYPE>::SQUARES; square++) {
			V xs[LANES], ys[LANES], sum[TERMS::SUMS];
			memcpy(sum, total[square], sizeof(sum));
			for (idx_t r = 0; r < LANES; r++) {
				xs[r] = L::Load(x[square * LANES + r] + i);
			}
			Transpose(xs);
			if (FIXED) {
				for (idx_t c = 0; c < LANES; c++) {
					ys[c] = L::Fill(y[0][i + c]);
				}
			} else {
				for (idx_t r = 0; r < LANES; r++) {
					ys[r] = L::Load(y[square * LANES + r] + i);
				}
				Transpose(ys);
			}
			for (idx_t c = 0; c < LANES; c++) {
				TERMS::Step(sum, xs[c], ys[c]);
			}
			memcpy(total[square], sum, sizeof(sum));
		}
	}
	for (; i < size; i++) {
		for (idx_t square = 0; square < Block<TYPE>::SQUARES; square++) {
			TYPE xs[LANES], ys[LANES];
			for (idx_t r = 0; r < LANES; r++) {
				xs[r] = x[square * LANES + r][i];
				ys[r] = y[FIXED ? 0 : square * LANES + r][i];
			}
			TERMS::Step(total[square], L::Load(xs), L::Load(ys));
		}
	}
	for (idx_t square = 0; square < Block<TYPE>::SQUARES; square++) {
		for (idx_t k = 0; k < TERMS::SUMS; k++) {
			memcpy(sums[k] + square * LANES, &total[square][k], sizeof(V));
		}
	}
}

template <class OP, bool FIXED, class TYPE>
static idx_t Blocks(const TYPE *const *x, const TYPE *const *y, const idx_t rows, const idx_t size, TYPE *result,
                    const sel_t *targets) {
	typedef Terms<OP, FIXED> TERMS;
	constexpr idx_t ROWS = Block<TYPE>::ROWS;
	TYPE sums[3][ROWS];
	if (rows < ROWS) {
		return 0;
	}
	const TYPE norm = FIXED && TERMS::SUMS == 2 ? InnerProductOp::Operation(y[0], y[0], size) : 0;
	idx_t row = 0;
	for (; row + ROWS <= rows; row += ROWS) {
		Fold<TERMS, FIXED>(x + row, y + row, size, row + 2 * ROWS <= rows ? ROWS : 0, sums);
		for (idx_t r = 0; r < ROWS; r++) {
			result[targets[row + r]] = TERMS::Finish(sums[0][r], TERMS::SUMS > 1 ? sums[1][r] : 0,
			                                         TERMS::SUMS > 2 ? sums[2][r] : norm);
		}
	}
	return row;
}

} // namespace array_tile

// Shorter rows do not repay the transpose. Two columns need twice as many of them.
static inline bool ArrayTileUse(const idx_t size, const bool one_side_fixed) {
	return size >= (one_side_fixed ? 16 : 32);
}

// result[targets[r]] = OP::Operation(lhs[r], rhs[r], size) for all rows. A side is fixed if all its
// rows are the same.
template <class OP, class TYPE>
static void ArrayTileFold(const TYPE *const *lhs, const TYPE *const *rhs, const bool lhs_fixed, const bool rhs_fixed,
                          const idx_t rows, const idx_t size, TYPE *result, const sel_t *targets) {
	// Every operation is symmetric.
	const auto tiled = rhs_fixed   ? array_tile::Blocks<OP, true>(lhs, rhs, rows, size, result, targets)
	                   : lhs_fixed ? array_tile::Blocks<OP, true>(rhs, lhs, rows, size, result, targets)
	                               : array_tile::Blocks<OP, false>(lhs, rhs, rows, size, result, targets);
	for (idx_t row = 0; row < rows; row++) {
		auto &value = result[targets[row]];
		// If two NaNs are added, the order of the operands selects the sign. Repeat such rows.
		if (row >= tiled || value != value) {
			value = OP::Operation(lhs[row], rhs[row], size);
		}
	}
}

} // namespace duckdb
#endif
