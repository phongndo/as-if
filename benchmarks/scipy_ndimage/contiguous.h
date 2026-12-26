#include <float.h>
#include <math.h>

/*
 * For a C-contiguous array view the axes as [outer, length, inner].
 * Splitting the line number at inner recovers the two coordinates
 * outside the filter axis. next_line counts complete lines, leaving
 * array_data at the base. Visit only elements in the two allocations.
 */
static inline void
_uniform_move(float *restrict image, double *restrict block, int store)
{
    if (store) {
        /* A rolling sum of finite pixels can exceed FLT_MAX * size.
         * Use the nearest-even overflow midpoint explicitly rather than
         * narrowing an out-of-range finite double in C. */
        const double value = *block;
        if (value > FLT_MAX) {
            *image = value >= 0x1.ffffffp+127 ? INFINITY : FLT_MAX;
        }
        else if (value < -FLT_MAX) {
            *image = value <= -0x1.ffffffp+127 ? -INFINITY : -FLT_MAX;
        }
        else {
            *image = (float)value;
        }
    }
    else {
        *block = *image;
    }
}

static inline void
_uniform_copy(NI_LineBuffer *buffer, npy_intp lines, int store)
{
    const npy_intp length = buffer->line_length;
    const npy_intp inner = buffer->line_stride / (npy_intp)sizeof(float);
    float *restrict image = (float *)buffer->array_data;
    npy_intp row = 0;

    while (row < lines) {
        const int lanes = lines - row >= NI_LINE_GROUP ? NI_LINE_GROUP : 1;
        const npy_intp first = buffer->next_line + row;
        double *restrict data = NI_GET_LINE(*buffer, row) + lanes * buffer->size1;

        if (first % inner <= inner - lanes) {
            /* These lines are adjacent at each position. */
            const npy_intp base = first / inner * length * inner + first % inner;
            for (npy_intp i = 0; i < length; ++i) {
                for (int k = 0; k < lanes; ++k) {
                    _uniform_move(image + (base + i * inner + k),
                                  data + (i * lanes + k), store);
                }
            }
        }
        else {
            /* A group crosses a slice boundary. Tile the transpose. */
            float *line[NI_LINE_GROUP];
            for (int k = 0; k < NI_LINE_GROUP; ++k) {
                npy_intp j = first + k;
                line[k] = image + (j / inner * length * inner + j % inner);
            }
            for (npy_intp lo = 0; lo < length; lo += NI_LINE_GROUP) {
                npy_intp hi = Py_MIN(length, lo + NI_LINE_GROUP);
                for (int k = 0; k < NI_LINE_GROUP; ++k) {
                    for (npy_intp i = lo; i < hi; ++i) {
                        _uniform_move(line[k] + i * inner,
                                      data + (i * NI_LINE_GROUP + k), store);
                    }
                }
            }
        }

        /* Reflect the two edges once. Both widths are below length. */
        if (!store) {
            for (npy_intp i = 0; i < buffer->size1; ++i) {
                for (int k = 0; k < lanes; ++k) {
                    data[-(i+1) * lanes + k] = data[i * lanes + k];
                }
            }
            for (npy_intp i = 0; i < buffer->size2; ++i) {
                for (int k = 0; k < lanes; ++k) {
                    data[(length+i) * lanes + k] = data[(length-i-1) * lanes + k];
                }
            }
        }
        row += lanes;
    }
    buffer->next_line += lines;
}

static npy_intp
_uniform_count(const NI_LineBuffer *buffer)
{
    return Py_MIN(buffer->buffer_lines, buffer->array_lines - buffer->next_line);
}

int NI_ArrayToLineGroups(NI_LineBuffer *buffer, npy_intp *lines, int *more)
{
    *lines = _uniform_count(buffer);
    _uniform_copy(buffer, *lines, 0);
    *more = buffer->next_line < buffer->array_lines;
    return 1;
}

int NI_LineGroupsToArray(NI_LineBuffer *buffer)
{
    _uniform_copy(buffer, _uniform_count(buffer), 1);
    return 1;
}
