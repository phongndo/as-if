#ifndef AS_IF_FILTERS_H
#define AS_IF_FILTERS_H

#include <stddef.h>
#include <stdint.h>

typedef void filter32(const float *, const float *, uint8_t *, size_t);
typedef void filter64(const double *, const double *, uint8_t *, size_t);

#define ROOT_DECL(w, name) extern filter##w stock_root##w##_##name, opt_root##w##_##name
#define ROOT_DECLS(w)                                                          \
    ROOT_DECL(w, lt); ROOT_DECL(w, gt); ROOT_DECL(w, le); ROOT_DECL(w, ge);    \
    ROOT_DECL(w, ult); ROOT_DECL(w, ugt); ROOT_DECL(w, ule); ROOT_DECL(w, uge);\
    ROOT_DECL(w, clt); ROOT_DECL(w, cgt);                                      \
    ROOT_DECL(w, rowlt); ROOT_DECL(w, rowgt);                                  \
    extern filter##w rd_root##w##_lt, rd_root##w##_gt;                         \
    extern filter##w hoist_root##w##_rowlt, hoist_root##w##_rowgt

ROOT_DECLS(32);
ROOT_DECLS(64);

#endif
