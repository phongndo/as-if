/* One function `NAME_words` for each of the 38 functions, from an input to the word of its result,
 * and `NAME_input`, the pseudorandom input of a number. CALL says which function to call. */
#include "ptx64_inputs.h"

#define ENTRY(name, inputs, result, canonical)                                              \
    static inline asif_input name##_input(uint64_t i) { return inputs(i); }                 \
    static inline uint64_t name##_words(asif_input a) { return canonical(result); }
#define UNARY64(name) \
    ENTRY(name, asif_unary64, asif_word(CALL(name)(asif_real(a.x))), asif_canonical64)
#define BINARY64(name)                                                                      \
    ENTRY(name, asif_binary64, asif_word(CALL(name)(asif_real(a.x), asif_real(a.y))),       \
          asif_canonical64)
#define TERNARY64(name)                                                                     \
    ENTRY(name, asif_ternary64,                                                             \
          asif_word(CALL(name)(asif_real(a.x), asif_real(a.y), asif_real(a.z))), asif_canonical64)
#define BINARY32(name)                                                                      \
    ENTRY(name, asif_binary32, asif_word32(CALL(name)(asif_real32(a.x), asif_real32(a.y))), \
          asif_canonical32)
#define TERNARY32(name)                                                                     \
    ENTRY(name, asif_ternary32,                                                             \
          asif_word32(CALL(name)(asif_real32(a.x), asif_real32(a.y), asif_real32(a.z))),    \
          asif_canonical32)
#include "ptx64_functions.inc"
#undef UNARY64
#undef BINARY64
#undef TERNARY64
#undef BINARY32
#undef TERNARY32
#undef ENTRY
