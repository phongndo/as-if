// Raw scan tests with read-only inputs and a checked output suffix.
// Every buffer either begins or ends at a guard page.
#include "scan.h"
#include "order.h"
#include <immintrin.h>
#include <algorithm>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

namespace {
using namespace asif_nms;

template<typename T>
class Guarded {
    size_t page, bytes;
    unsigned char *map;
public:
    T *data;
    Guarded(size_t count, bool end) {
        page = sysconf(_SC_PAGESIZE);
        bytes = ((count*sizeof(T) + page-1) / page) * page;
        map = static_cast<unsigned char *>(mmap(
            nullptr, bytes+2*page, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
        if (map == MAP_FAILED) std::abort();
        protect(PROT_READ | PROT_WRITE);
        data = reinterpret_cast<T *>(map + page + (end ? bytes-count*sizeof(T) : 0));
    }
    Guarded(const Guarded &) = delete;
    ~Guarded() { if (munmap(map, bytes+2*page)) std::abort(); }
    void protect(int mode) { if (mprotect(map+page, bytes, mode)) std::abort(); }
    void reset() { std::memset(map+page, 0xa5, bytes); }
    void check(size_t used) {
        auto b = reinterpret_cast<unsigned char *>(data);
        for (auto p = map+page; p < b; ++p) if (*p != 0xa5) std::abort();
        for (auto p = b+used*sizeof(T); p < map+page+bytes; ++p) if (*p != 0xa5) std::abort();
    }
};

uint64_t state = 0x2e5c7a10cb492b4f;
uint32_t draw() {
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return static_cast<uint32_t>(state);
}

float f(uint32_t u) { return std::bit_cast<float>(u); }
float area(const float *b) { return (b[2]-b[0]) * (b[3]-b[1]); }

std::vector<int64_t> reference(const float *boxes, const int64_t *order, int n, double t) {
    std::vector<int64_t> kept;
    std::vector<uint8_t> dead(n);
    for (int i = 0; i < n; ++i) {
        if (dead[order[i]]) continue;
        kept.push_back(order[i]);
        auto a = boxes + 4*order[i];
        for (int j = i+1; j < n; ++j) {
            if (dead[order[j]]) continue;
            auto b = boxes + 4*order[j];
            float w = std::max(0.f, std::min(a[2], b[2]) - std::max(a[0], b[0]));
            float h = std::max(0.f, std::min(a[3], b[3]) - std::max(a[1], b[1]));
            float iou = (w*h) / (area(a) + area(b) - (w*h));
            if (iou > t) dead[order[j]] = 1;
        }
    }
    return kept;
}

uint64_t counts[6], checked;

void order_test(int n, bool end) {
    Guarded<float> scores(n, end);
    auto *p = scores.data;
    for (int i = 0; i < n; ++i) {
        if (identity[i] != i) std::abort();
        p[i] = i%2 ? -0.f : 0.f;
    }
    scores.protect(PROT_READ);
    if (!descending(p, n)) std::abort();
    scores.protect(PROT_READ | PROT_WRITE);
    for (int i = 0; i < n; ++i) p[i] = n-i;
    if (!descending(p, n)) std::abort();
    for (int i = 0; i < n; ++i) {
        float saved = p[i];
        p[i] = f(0x7f800001);
        if (descending(p, n) != (n == 1)) {
            std::fprintf(stderr, "NaN order mismatch n=%d i=%d end=%d\n", n, i, end);
            std::exit(1);
        }
        p[i] = f(0xff800000);
        if (descending(p, n) != (i == n-1)) std::abort();
        p[i] = saved;
    }
}

void test(int n, bool end, unsigned pattern, double threshold) {
    Guarded<float> boxes(4*n, end);
    Guarded<int64_t> ids(n, end), output(n, end);
    for (int j = 0; j < n; ++j) {
        auto b = boxes.data + 4*j;
        float x = int(draw() % 32) - 16, y = int(draw() % 32) - 16;
        b[0] = x; b[1] = y; b[2] = x + 8; b[3] = y + 8;
        switch (pattern) {
            case 0: b[0] = 3*j; b[2] = b[0]+1; break;  // disjoint
            case 1: b[0] = b[1] = 0; b[2] = b[3] = 1; break;
            case 2: b[0] = j; b[1] = 0; b[2] = j+3; b[3] = 1; break;
            case 3: break;
            case 4: b[2] = x-3; b[3] = y-3; break;  // two negative differences
            case 5: b[0] = b[1] = 0; b[2] = f((j&1) ? 0x7f7fffff : 0x7f000001);
                    b[3] = 1; break;
            case 6: b[0] = b[1] = 0; b[2] = f(draw() % 128); b[3] = 1; break;
            case 7: b[draw()%4] = f(draw() | 0x7f800000); break;
            case 8: for (int k = 0; k < 4; ++k) b[k] = f(draw()); break;
            case 9: b[0] = (j%2 ? -0.f : 0.f); b[1] = 0;
                    b[2] = (j%2 ? -0.f : 0.f); b[3] = 1; break;
            default: std::abort();
        }
        ids.data[j] = j;
        std::swap(ids.data[j], ids.data[draw() % (j+1)]);
    }
    boxes.protect(PROT_READ);
    ids.protect(PROT_READ);
    auto want = reference(boxes.data, ids.data, n, threshold);
    for (Policy policy : {Policy::original, Policy::floor, Policy::twice, Policy::fused}) {
        Choice c = choose(policy, threshold);
        bool use = c.rule != Rule::fallback;
        if (needs_area(c.rule))
            for (int j = 0; j < n; ++j) use &= iou_safe(c.plan, area(boxes.data+4*j));
        for (Schedule s : {Schedule::forward, Schedule::reverse}) {
            output.reset();
            auto len = scan(s, c, boxes.data, ids.data, n, output.data);
            if (len != (use ? static_cast<int64_t>(want.size()) : -1) ||
                (use && !std::equal(want.begin(), want.end(), output.data)) ||
                (_mm_getcsr() & 0xffc0) != 0x1f80) {
                std::fprintf(stderr, "NMS %d %d n=%d pattern=%u end=%d t=%a length=%ld want=%zu\n",
                             int(s), int(c.rule), n, pattern, end, threshold, len, want.size());
                std::exit(1);
            }
            output.check(use ? want.size() : 0);
            ++counts[use ? int(c.rule) : 0];
            if (use) checked += want.size();
        }
    }
}

}  // namespace

int main() {
    if ((_mm_getcsr() & 0xffc0) != 0x1f80) return 2;
    auto c = choose(Policy::fused, 0.5);
    for (auto n : {INT64_C(-1), INT64_C(0), INT64_C(2147483648)})
        if (scan(Schedule::forward, c, nullptr, nullptr, n, nullptr) != -1) return 1;
    if (scan(Schedule::scalar, c, nullptr, nullptr, 1, nullptr) != -1) return 1;
    for (bool end : {false, true}) {
        for (int n = 1; n <= 257; ++n) order_test(n, end);
        for (int n : {511,512,513,1023,1024}) order_test(n, end);
    }
    const double thresholds[] = {0.5, 0.7, 0.3, 0.0, -0.5, 1.0, 0x1p-102, 0x1p24,
                                 0x1.000001fffffffp-1, __builtin_nan(""), __builtin_inf()};
    for (int n = 1; n <= 257; ++n) {
        for (int end = 0; end < 2; ++end)
            for (unsigned p = 0; p < 10; ++p) {
                test(n, end, p, (n+p)%2 ? 0.5 : 0.7);
                test(n, end, p, thresholds[(n+5*p+end) % std::size(thresholds)]);
            }
    }
    for (int n : {511,512,513,999,1000,1001,4097}) {
        for (unsigned p : {0,1,3}) test(n, true, p, 0.7);
    }
    for (auto count : counts) if (!count) return 1;
    std::printf("nms: guard scans, %lu indices, fallback/promote/floor/twice/half/residual"
                " %lu/%lu/%lu/%lu/%lu/%lu\n", checked, counts[0], counts[1], counts[2],
                counts[3], counts[4], counts[5]);
}
