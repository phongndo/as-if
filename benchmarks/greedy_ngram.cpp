/* Link the pinned ngram-simple proposal routine unchanged. Its only
 * logging site is debug-level; do not start a log worker for it. */
#include "ngram-map.h"
#include "log.h"
#include <cstdlib>

int common_log_get_verbosity_thold() { return -1; }
common_log *common_log_main() { std::abort(); }
void common_log_add(common_log *, ggml_log_level, const char *, ...) { std::abort(); }

extern "C" int simple_draft(int32_t *h, int length, int limit, uint16_t n, uint16_t m) {
    const llama_tokens history(h, h + length - 1);
    auto draft = common_ngram_simple_draft({n, m}, history, h[length-1]);
    int count = std::min<int>(limit, draft.size());
    std::copy_n(draft.begin(), count, h + length);
    return count;
}
