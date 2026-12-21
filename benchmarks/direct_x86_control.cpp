// Standalone integer check for the long streaming workload.
#include "../tests/colab/root_oracle.h"
#include <cstddef>
#include <cstring>

extern "C" size_t checked(const float *in, const float *out, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        unsigned x, y;
        std::memcpy(&x, in + i, 4);
        std::memcpy(&y, out + i, 4);
        if (x < root_oracle::unit || x >= root_oracle::inf || !root_oracle::valid(x, y))
            return i;
    }
    return n;
}
