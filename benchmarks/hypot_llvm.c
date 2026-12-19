/* Plain portable C loops compiled identically as stock vs through `as-if-hypot`
 * (zero manual SIMD intrinsics; strict -fno-fast-math -ffp-contract=off -fno-math-errno). */
#include <math.h>
#include <stddef.h>
#include <stdint.h>

extern float hypot3f(float, float, float) __attribute__((const));
extern double hypot3(double, double, double) __attribute__((const));

#ifdef ASIF_VARIANT
#define SYM(name) opt_##name
#else
#define SYM(name) stock_##name
#endif

void SYM(llvm_hypotf_lt_1)(const float *restrict x, const float *restrict y,
                           uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) < 1.0f);
}

void SYM(llvm_hypotf_lt_runtime)(const float *restrict x, const float *restrict y,
                                 uint8_t *restrict out, size_t n, float r) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypotf(x[i], y[i]) < r);
}

void SYM(llvm_hypot_lt_1)(const double *restrict x, const double *restrict y,
                          uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot(x[i], y[i]) < 1.0);
}

void SYM(llvm_hypotf3_lt_1)(const float *restrict x, const float *restrict y,
                            const float *restrict z, uint8_t *restrict out, size_t n) {
    for (size_t i = 0; i < n; i++)
        out[i] = (uint8_t)(hypot3f(x[i], y[i], z[i]) < 1.0f);
}

/* End-to-end 2D spatial radius-query neighbor graph construction (CSR output).
 * Stock and LLVM-pass variants share 100% IDENTICAL source code; only the
 * compiler pass `-passes=function(as-if-hypot)` differs! */
size_t SYM(spatial_2d_f32)(
    const float *restrict x, const float *restrict y, size_t n,
    float min_x, float min_y, int gx_cnt, int gy_cnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    float *restrict sx, float *restrict sy, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const float r = 0.05f;
    const float inv_r = 20.0f;
    const size_t ncells = (size_t)gx_cnt * (size_t)gy_cnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int32_t dst = cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sidx[dst] = (int32_t)i;
    }
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        float px = x[i], py = y[i];
        int cx = (int)((px - min_x) * inv_r);
        int cy = (int)((py - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gy_cnt) ? cy + 1 : gy_cnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gx_cnt) ? cx + 1 : gx_cnt - 1;
        for (int ny = y0; ny <= y1; ny++) {
            int32_t start = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x0];
            int32_t end = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x1 + 1];
            for (int32_t q = start; q < end; q++) {
                float dx = sx[q] - px;
                float dy = sy[q] - py;
                if (hypotf(dx, dy) < r) {
                    if (edges < max_edges) neighbors[edges] = sidx[q];
                    edges++;
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

size_t SYM(spatial_2d_f64)(
    const double *restrict x, const double *restrict y, size_t n,
    double min_x, double min_y, int gx_cnt, int gy_cnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    double *restrict sx, double *restrict sy, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const double r = 0.05;
    const double inv_r = 20.0;
    const size_t ncells = (size_t)gx_cnt * (size_t)gy_cnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)((x[i] - min_x) * inv_r);
        int cy = (int)((y[i] - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int32_t dst = cell_cnt[(size_t)cy * (size_t)gx_cnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sidx[dst] = (int32_t)i;
    }
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        double px = x[i], py = y[i];
        int cx = (int)((px - min_x) * inv_r);
        int cy = (int)((py - min_y) * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gx_cnt) cx = gx_cnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gy_cnt) cy = gy_cnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gy_cnt) ? cy + 1 : gy_cnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gx_cnt) ? cx + 1 : gx_cnt - 1;
        for (int ny = y0; ny <= y1; ny++) {
            int32_t start = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x0];
            int32_t end = cell_head[(size_t)ny * (size_t)gx_cnt + (size_t)x1 + 1];
            for (int32_t q = start; q < end; q++) {
                double dx = sx[q] - px;
                double dy = sy[q] - py;
                if (hypot(dx, dy) < r) {
                    if (edges < max_edges) neighbors[edges] = sidx[q];
                    edges++;
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

/* End-to-end 3D spatial radius-query / MD neighbor-list construction (CSR output).
 * Grid: 8x8x8 = 512 cells over [0, 1]^3, r = 0.125 (1/8). */
size_t SYM(spatial_3d_f32)(
    const float *restrict x, const float *restrict y, const float *restrict z, size_t n,
    int gcnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    float *restrict sx, float *restrict sy, float *restrict sz, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const float r = 0.125f;
    const float inv_r = 8.0f;
    const size_t ncells = (size_t)gcnt * (size_t)gcnt * (size_t)gcnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int32_t dst = cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sz[dst] = z[i];
        sidx[dst] = (int32_t)i;
    }
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        float px = x[i], py = y[i], pz = z[i];
        int cx = (int)(px * inv_r);
        int cy = (int)(py * inv_r);
        int cz = (int)(pz * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int z0 = (cz > 0) ? cz - 1 : 0;
        int z1 = (cz + 1 < gcnt) ? cz + 1 : gcnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gcnt) ? cy + 1 : gcnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gcnt) ? cx + 1 : gcnt - 1;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                size_t row = ((size_t)nz * (size_t)gcnt + (size_t)ny) * (size_t)gcnt;
                int32_t start = cell_head[row + (size_t)x0];
                int32_t end = cell_head[row + (size_t)x1 + 1];
                for (int32_t q = start; q < end; q++) {
                    float dx = sx[q] - px;
                    float dy = sy[q] - py;
                    float dz = sz[q] - pz;
                    if (hypot3f(dx, dy, dz) < r) {
                        if (edges < max_edges) neighbors[edges] = sidx[q];
                        edges++;
                    }
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}

size_t SYM(spatial_3d_f64)(
    const double *restrict x, const double *restrict y, const double *restrict z, size_t n,
    int gcnt,
    int32_t *restrict cell_head, int32_t *restrict cell_cnt,
    double *restrict sx, double *restrict sy, double *restrict sz, int32_t *restrict sidx,
    int32_t *restrict offsets, int32_t *restrict neighbors, size_t max_edges) {
    const double r = 0.125;
    const double inv_r = 8.0;
    const size_t ncells = (size_t)gcnt * (size_t)gcnt * (size_t)gcnt;
    for (size_t c = 0; c < ncells; c++) cell_cnt[c] = 0;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
    }
    int32_t acc = 0;
    for (size_t c = 0; c < ncells; c++) {
        cell_head[c] = acc;
        acc += cell_cnt[c];
        cell_cnt[c] = cell_head[c];
    }
    cell_head[ncells] = acc;
    for (size_t i = 0; i < n; i++) {
        int cx = (int)(x[i] * inv_r);
        int cy = (int)(y[i] * inv_r);
        int cz = (int)(z[i] * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int32_t dst = cell_cnt[((size_t)cz * (size_t)gcnt + (size_t)cy) * (size_t)gcnt + (size_t)cx]++;
        sx[dst] = x[i];
        sy[dst] = y[i];
        sz[dst] = z[i];
        sidx[dst] = (int32_t)i;
    }
    size_t edges = 0;
    for (size_t i = 0; i < n; i++) {
        offsets[i] = (int32_t)edges;
        double px = x[i], py = y[i], pz = z[i];
        int cx = (int)(px * inv_r);
        int cy = (int)(py * inv_r);
        int cz = (int)(pz * inv_r);
        if (cx < 0) cx = 0; else if (cx >= gcnt) cx = gcnt - 1;
        if (cy < 0) cy = 0; else if (cy >= gcnt) cy = gcnt - 1;
        if (cz < 0) cz = 0; else if (cz >= gcnt) cz = gcnt - 1;
        int z0 = (cz > 0) ? cz - 1 : 0;
        int z1 = (cz + 1 < gcnt) ? cz + 1 : gcnt - 1;
        int y0 = (cy > 0) ? cy - 1 : 0;
        int y1 = (cy + 1 < gcnt) ? cy + 1 : gcnt - 1;
        int x0 = (cx > 0) ? cx - 1 : 0;
        int x1 = (cx + 1 < gcnt) ? cx + 1 : gcnt - 1;
        for (int nz = z0; nz <= z1; nz++) {
            for (int ny = y0; ny <= y1; ny++) {
                size_t row = ((size_t)nz * (size_t)gcnt + (size_t)ny) * (size_t)gcnt;
                int32_t start = cell_head[row + (size_t)x0];
                int32_t end = cell_head[row + (size_t)x1 + 1];
                for (int32_t q = start; q < end; q++) {
                    double dx = sx[q] - px;
                    double dy = sy[q] - py;
                    double dz = sz[q] - pz;
                    if (hypot3(dx, dy, dz) < r) {
                        if (edges < max_edges) neighbors[edges] = sidx[q];
                        edges++;
                    }
                }
            }
        }
    }
    offsets[n] = (int32_t)edges;
    return edges;
}
