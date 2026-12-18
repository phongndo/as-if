#ifndef AS_IF_GGML_TEXT_H
#define AS_IF_GGML_TEXT_H

#include "live.h"
#include <dlfcn.h>
#include <link.h>
#include <string.h>

/* glibc on x86-64. Look past the experiment's optional interposer.
 * Require an exact dynamic function symbol and its own declared size. */
static inline int dump_ggml_dot(void) {
    const char *name = "ggml_vec_dot_bf16";
    const void *p = dlsym(RTLD_NEXT, name);
    Dl_info info;
    void *symbol;
    if (!p || !dladdr1(p, &info, &symbol, RTLD_DL_SYMENT) || !symbol ||
        info.dli_saddr != p || !info.dli_sname || strcmp(info.dli_sname, name)) return 2;
    const Elf64_Sym *sym = symbol;
    if (ELF64_ST_TYPE(sym->st_info) != STT_FUNC || sym->st_size != 613) return 2;
    return dump_live_text((uintptr_t)p, (uintptr_t)p + sym->st_size);
}

#endif
