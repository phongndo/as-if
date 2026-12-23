# nancorr and nancorr_spearman of pandas/_libs/algos.pyx, for many pairs of columns
# side by side. graft.py puts them into pandas' own file. Every pair of columns
# receives the operations of the loop over one pair, in the same order of rows, so
# every word of the result is the same. See docs/pandas-corr.md.
#
# Derived from pandas 3.1.2, BSD 3-Clause. See notices/pandas.txt.

cdef enum:
    CORR_ROWS = 32              # rows per block
    CORR_PANEL = 32             # most pairs side by side in corr_masked
    CORR_LANES = 8              # fewest pairs side by side in corr_masked
    CORR_GROUP = 4              # fewest columns that miss the same rows and make a group in nancorr
    SPEARMAN_GROUP = 2          # same, in nancorr_spearman, where a pair on its own costs more
    CORR_FEW = 8                # columns below which nancorr looks at pairs, unless all miss the same rows
    CORR_SAMPLE = 1024          # rows that corr_alike looks at first
    CORR_SMALL = 2048           # rows times pairs below which one pair at a time is as fast; at least 1
    CORR_SMALL_MASKED = 16384   # same, if values are missing


cdef float64_t corr_result(float64_t covxy, float64_t ssqdmx, float64_t ssqdmy,
                           int64_t nobs, int64_t minpv, bint cov) noexcept nogil:
    cdef float64_t divisor, val
    if nobs < minpv:
        return NaN
    divisor = (nobs - 1.0) if cov else sqrt(ssqdmx * ssqdmy)

    # clip `covxy / divisor` to ensure coeff is within bounds
    if divisor != 0:
        val = covxy / divisor
        if not cov:
            if val > 1.0:
                val = 1.0
            elif val < -1.0:
                val = -1.0
        return val
    return NaN


cdef float64_t corr_pair(const float64_t[:, :] mat, const uint8_t[:, :] mask,
                         Py_ssize_t xi, Py_ssize_t yi, int64_t minpv, bint cov) noexcept nogil:
    # Welford's method for the variance-calculation
    # https://en.wikipedia.org/wiki/Algorithms_for_calculating_variance
    cdef:
        Py_ssize_t i
        int64_t nobs = 0
        float64_t vx, vy, dx, dy, meanx = 0, meany = 0, ssqdmx = 0, ssqdmy = 0, covxy = 0
    for i in range(mat.shape[0]):
        if mask[i, xi] and mask[i, yi]:
            vx = mat[i, xi]
            vy = mat[i, yi]
            nobs += 1
            dx = vx - meanx
            dy = vy - meany
            meanx += 1. / nobs * dx
            meany += 1. / nobs * dy
            ssqdmx += (vx - meanx) * dx
            ssqdmy += (vy - meany) * dy
            covxy += (vx - meanx) * dy
    return corr_result(covxy, ssqdmx, ssqdmy, nobs, minpv, cov)


cdef void corr_columns(const float64_t* v, float64_t rec, float64_t* mean, float64_t* ssq,
                       float64_t* d, float64_t* e, Py_ssize_t K) noexcept nogil:
    # One row of corr_pair's means and sums of squares, for K columns
    cdef:
        Py_ssize_t k
        float64_t dx, new
    for k in range(K):
        dx = v[k] - mean[k]
        new = mean[k] + rec * dx
        mean[k] = new
        d[k] = dx
        e[k] = v[k] - new
        ssq[k] = ssq[k] + (v[k] - new) * dx


cdef void corr_cross(float64_t* c, const float64_t* m, const float64_t* w, Py_ssize_t step,
                     Py_ssize_t rows, Py_ssize_t n) noexcept nogil:
    # c[y] += w[r] * m[r, y] for r in order; four rows per pass
    cdef:
        Py_ssize_t r = 0, y
        const float64_t* m0
        const float64_t* m1
        const float64_t* m2
        const float64_t* m3
        float64_t w0, w1, w2, w3
    while r + 4 <= rows:
        m0 = m + r * step
        m1 = m0 + step
        m2 = m1 + step
        m3 = m2 + step
        w0 = w[r * step]
        w1 = w[(r + 1) * step]
        w2 = w[(r + 2) * step]
        w3 = w[(r + 3) * step]
        for y in range(n):
            c[y] = c[y] + w0 * m0[y] + w1 * m1[y] + w2 * m2[y] + w3 * m3[y]
        r += 4
    while r < rows:
        m0 = m + r * step
        w0 = w[r * step]
        for y in range(n):
            c[y] = c[y] + w0 * m0[y]
        r += 1


cdef void corr_shared(const float64_t[:, :] mat, const uint8_t[:, :] mask, const intp_t* a, Py_ssize_t na,
                      const intp_t* b, Py_ssize_t nb, float64_t* work,
                      float64_t[:, ::1] result, int64_t minpv, bint cov) noexcept nogil:
    # All pairs of a column in a with a column in b, or all pairs within a if nb == 0.
    # The columns of a miss the same rows, and so do those of b. Both lists are sorted.
    # So all pairs use the same rows, and each column has one mean and one sum of squares.
    # work has room for K * (K + 3 * CORR_ROWS + 2) numbers.
    cdef:
        Py_ssize_t K = na + nb, first = na if nb else 0, m = nb if nb else na, i = 0, n, k, p, low
        const intp_t* other = b if nb else a
        int64_t nobs = 0
        float64_t* mean = work
        float64_t* ssq = work + K
        float64_t* v = work + 2 * K
        float64_t* d = v + CORR_ROWS * K
        float64_t* e = d + CORR_ROWS * K
        float64_t* c = e + CORR_ROWS * K
    for k in range(2 * K):
        work[k] = 0
    for k in range(na * m):
        c[k] = 0
    while i < mat.shape[0]:
        n = 0
        while n < CORR_ROWS and i < mat.shape[0]:
            if mask[i, a[0]] and mask[i, other[0]]:
                for k in range(na):
                    v[n * K + k] = mat[i, a[k]]
                for k in range(nb):
                    v[n * K + na + k] = mat[i, b[k]]
                nobs += 1
                corr_columns(v + n * K, 1. / nobs, mean, ssq, d + n * K, e + n * K, K)
                n += 1
            i += 1
        low = 0
        for p in range(na):
            # covxy += (vx - meanx) * dy, where x is the later column of the pair
            while low < m and other[low] < a[p] + (nb == 0):
                low += 1
            corr_cross(c + p * m, d + first, e + p, K, n, low)
            if nb and low < nb:
                corr_cross(c + p * m + low, e + first + low, d + p, K, n, nb - low)
    for p in range(na):
        for k in range(m if nb else p + 1):
            result[a[p], other[k]] = result[other[k], a[p]] = corr_result(
                c[p * m + k], ssq[p], ssq[first + k], nobs, minpv, cov)


cdef void corr_lanes(const float64_t* x, const int64_t* xone, const float64_t* vy, const float64_t* ok,
                     const int64_t* one, Py_ssize_t step, const float64_t* rec, Py_ssize_t rows, Py_ssize_t n,
                     float64_t* state, int64_t* count) noexcept nogil:
    # Rows of the pairs of column x with up to CORR_PANEL columns y. ok and one are 1 or 0, vy is 0 where they are.
    # In a row with ok == 0 a lane adds zeros, which changes nothing as long as its state is finite.
    cdef:
        float64_t[CORR_PANEL] meanx, meany, ssqdmx, ssqdmy, covxy
        int64_t[CORR_PANEL] nobs
        Py_ssize_t i, y
        int64_t k
        float64_t vx, dx, dy, newx, newy
    for y in range(n):
        meanx[y] = state[y]
        meany[y] = state[CORR_PANEL + y]
        ssqdmx[y] = state[2 * CORR_PANEL + y]
        ssqdmy[y] = state[3 * CORR_PANEL + y]
        covxy[y] = state[4 * CORR_PANEL + y]
        nobs[y] = count[y]
    for i in range(rows):
        if xone[i * step]:
            vx = x[i * step]
            for y in range(n):
                k = nobs[y] + one[y]
                dx = (vx - meanx[y]) * ok[y]
                dy = (vy[y] - meany[y]) * ok[y]
                newx = meanx[y] + rec[k] * dx
                newy = meany[y] + rec[k] * dy
                nobs[y] = k
                meanx[y] = newx
                meany[y] = newy
                ssqdmx[y] = ssqdmx[y] + (vx - newx) * dx
                ssqdmy[y] = ssqdmy[y] + (vy[y] - newy) * dy
                covxy[y] = covxy[y] + (vx - newx) * dy
        vy += step
        ok += step
        one += step
    for y in range(n):
        state[y] = meanx[y]
        state[CORR_PANEL + y] = meany[y]
        state[2 * CORR_PANEL + y] = ssqdmx[y]
        state[3 * CORR_PANEL + y] = ssqdmy[y]
        state[4 * CORR_PANEL + y] = covxy[y]
        count[y] = nobs[y]


cdef corr_masked(const float64_t[:, :] mat, const uint8_t[:, :] mask, const intp_t[::1] cols,
                 float64_t[:, ::1] result, int64_t minpv, bint cov):
    # All pairs within cols, each over the rows where both columns are valid.
    cdef:
        Py_ssize_t N = mat.shape[0], K = cols.shape[0], panels = (K + CORR_PANEL - 1) // CORR_PANEL
        Py_ssize_t i, r, k, n, t, x, p, y, x0, x1, lanes
        float64_t[:, ::1] v = np.empty((CORR_ROWS, K)), ok = np.empty((CORR_ROWS, K))
        int64_t[:, ::1] one = np.empty((CORR_ROWS, K), dtype=np.int64)
        float64_t[:, :, :, ::1] state = np.empty((CORR_PANEL, panels, 5, CORR_PANEL))
        int64_t[:, :, ::1] count = np.empty((CORR_PANEL, panels, CORR_PANEL), dtype=np.int64)
        float64_t[::1] rec = np.empty(N + 1)
        float64_t* s
        float64_t total
    with nogil:
        rec[0] = 0
        for i in range(N):
            rec[i + 1] = 1. / (i + 1)
        for t in range(panels):                         # columns x of panel t with all y <= x
            x0 = t * CORR_PANEL
            x1 = min(x0 + CORR_PANEL, K)
            state[:, :t + 1] = 0
            count[:, :t + 1] = 0
            i = 0 if x1 >= CORR_LANES else N
            while i < N:
                n = min(CORR_ROWS, N - i)
                for r in range(n):
                    for k in range(x1):
                        one[r, k] = mask[i + r, cols[k]]
                        ok[r, k] = one[r, k]
                        v[r, k] = mat[i + r, cols[k]] if one[r, k] else 0
                for x in range(x0, x1):
                    for p in range(t + 1):
                        lanes = min(CORR_PANEL, x + 1 - p * CORR_PANEL)
                        if lanes >= CORR_LANES:
                            corr_lanes(&v[0, x], &one[0, x], &v[0, p * CORR_PANEL], &ok[0, p * CORR_PANEL],
                                       &one[0, p * CORR_PANEL], K, &rec[0], n, lanes,
                                       &state[x - x0, p, 0, 0], &count[x - x0, p, 0])
                i += n
            for x in range(x0, x1):
                for y in range(x + 1):
                    p = y // CORR_PANEL
                    k = y % CORR_PANEL
                    s = &state[x - x0, p, 0, k]
                    # 0 if and only if all five are finite
                    total = s[0] * 0 + s[CORR_PANEL] * 0 + s[2 * CORR_PANEL] * 0 + s[3 * CORR_PANEL] * 0 + s[4 * CORR_PANEL] * 0
                    if x + 1 - p * CORR_PANEL >= CORR_LANES and total == 0:
                        total = corr_result(s[4 * CORR_PANEL], s[2 * CORR_PANEL], s[3 * CORR_PANEL],
                                            count[x - x0, p, k], minpv, cov)
                    else:
                        total = corr_pair(mat, mask, cols[x], cols[y], minpv, cov)
                    result[cols[x], cols[y]] = result[cols[y], cols[x]] = total


cdef corr_groups(valid, bint alike, bint small, Py_ssize_t least):
    # Columns that miss the same rows form a group. Returns the columns, group after group,
    # and the first position of each group and of the rest. Groups and rest are sorted.
    cdef Py_ssize_t K = valid.shape[1], x
    if alike:
        return np.arange(K), np.array([0, K])
    if small:
        return np.arange(K), np.array([0])
    found = {}
    for x, key in enumerate(np.packbits(valid, axis=0).T):
        found.setdefault(key.tobytes(), []).append(x)
    groups = [cols for cols in found.values() if len(cols) >= least]
    rest = sorted(x for cols in found.values() if len(cols) < least for x in cols)
    return (np.array([x for cols in groups for x in cols] + rest, dtype=np.intp),
            np.cumsum([0] + [len(cols) for cols in groups]))


cdef bint corr_alike(const uint8_t[:, :] mask) noexcept nogil:
    # Whether all columns miss the same rows. A sample of the rows finds most differences at once.
    cdef Py_ssize_t N = mask.shape[0], K = mask.shape[1], step = max(N // CORR_SAMPLE, 1), i, x
    while True:
        i = 0
        while i < N:
            for x in range(1, K):
                if mask[i, x] != mask[i, 0]:
                    return False
            i += step
        if step == 1:
            return True
        step = 1


cdef corr_many(const float64_t[:, :] mat, const uint8_t[:, :] mask, bint alike,
               float64_t[:, ::1] result, int64_t minpv, bint cov):
    # nancorr for many pairs side by side; alike: all columns miss the same rows
    cdef:
        Py_ssize_t K = mat.shape[1], xi, yi, groups
        const intp_t[::1] cols, start
        float64_t[::1] work
    cols, start = corr_groups(np.asarray(mask), alike, False, CORR_GROUP)
    groups = start.shape[0] - 1
    work = np.empty(K * (K + 3 * CORR_ROWS + 2))
    with nogil:
        for xi in range(groups):
            corr_shared(mat, mask, &cols[start[xi]], start[xi + 1] - start[xi], NULL, 0, &work[0], result, minpv, cov)
            for yi in range(xi):
                corr_shared(mat, mask, &cols[start[xi]], start[xi + 1] - start[xi],
                            &cols[start[yi]], start[yi + 1] - start[yi], &work[0], result, minpv, cov)
            for yi in range(start[groups], K):
                corr_shared(mat, mask, &cols[start[xi]], start[xi + 1] - start[xi], &cols[yi], 1, &work[0], result, minpv, cov)
    if start[groups] < K:
        corr_masked(mat, mask, cols[start[groups]:], result, minpv, cov)


def nancorr(const float64_t[:, :] mat, bint cov=False, minp=None):
    cdef:
        Py_ssize_t i, xi, yi, N, K
        int64_t minpv
        float64_t[:, ::1] result
        const uint8_t[:, :] mask
        int64_t nobs = 0
        float64_t vx, vy, dx, dy, meanx, meany, divisor, ssqdmx, ssqdmy, covxy, val
        bint no_nans

    N, K = (<object>mat).shape
    if minp is None:
        minpv = 1
    else:
        minpv = <int64_t>minp

    result = np.empty((K, K), dtype=np.float64)
    mask = np.isfinite(mat).view(np.uint8)
    no_nans = np.asarray(mask).all()

    if N * K * (K + 1) // 2 >= (CORR_SMALL if no_nans else CORR_SMALL_MASKED):
        if no_nans or K >= CORR_FEW or corr_alike(mask):
            corr_many(mat, mask, no_nans or K < CORR_FEW, result, minpv, cov)
            return result.base

    with nogil:
        for xi in range(K):
            for yi in range(xi + 1):
                # Welford's method for the variance-calculation
                # https://en.wikipedia.org/wiki/Algorithms_for_calculating_variance
                nobs = ssqdmx = ssqdmy = covxy = meanx = meany = 0

                if no_nans:
                    nobs = N
                    for i in range(N):
                        vx = mat[i, xi]
                        vy = mat[i, yi]
                        dx = vx - meanx
                        dy = vy - meany
                        meanx += 1. / (i + 1) * dx
                        meany += 1. / (i + 1) * dy
                        ssqdmx += (vx - meanx) * dx
                        ssqdmy += (vy - meany) * dy
                        covxy += (vx - meanx) * dy
                else:
                    for i in range(N):
                        if mask[i, xi] and mask[i, yi]:
                            vx = mat[i, xi]
                            vy = mat[i, yi]
                            nobs += 1
                            dx = vx - meanx
                            dy = vy - meany
                            meanx += 1. / nobs * dx
                            meany += 1. / nobs * dy
                            ssqdmx += (vx - meanx) * dx
                            ssqdmy += (vy - meany) * dy
                            covxy += (vx - meanx) * dy

                if nobs < minpv:
                    result[xi, yi] = result[yi, xi] = NaN
                else:
                    divisor = (nobs - 1.0) if cov else sqrt(ssqdmx * ssqdmy)

                    # clip `covxy / divisor` to ensure coeff is within bounds
                    if divisor != 0:
                        val = covxy / divisor
                        if not cov:
                            if val > 1.0:
                                val = 1.0
                            elif val < -1.0:
                                val = -1.0
                        result[xi, yi] = result[yi, xi] = val
                    else:
                        result[xi, yi] = result[yi, xi] = NaN

    return result.base


# ---------------------------------------------------------------------------
# Spearman

cdef Py_ssize_t spearman_rank(const float64_t[:, :] mat, const uint8_t* mask, Py_ssize_t x, intp_t* order,
                              float64_t* rank, uint8_t* tie, bint* has_ties) noexcept nogil:
    # Average ranks of the values in column x that are not NaN; order sorts the column, with NaN last.
    # On return, order has the finite values only, and tie[k] tells whether value k equals value k - 1.
    # Returns their number.
    cdef:
        Py_ssize_t N = mat.shape[0], i = 0, j, k, n = 0
        float64_t val, mean
    has_ties[0] = False
    while i < N:
        val = mat[order[i], x]
        j = i + 1
        if val == val:
            while j < N and mat[order[j], x] == val:
                j += 1
            mean = <float64_t>(i + 1 + j) * 0.5
        else:
            mean = 0
        for k in range(i, j):
            rank[order[k]] = mean
            if mask[order[k]]:
                tie[n] = k > i
                order[n] = order[k]
                n += 1
        has_ties[0] |= j > i + 1
        i = j
    return n


cdef void spearman_rerank(const intp_t* order, Py_ssize_t n, const uint8_t* tie, bint has_ties,
                          const uint8_t* other, float64_t* rank) noexcept nogil:
    # Average ranks of a column among the rows that are valid in another column too.
    # The order of these rows is the one that they have in the whole column.
    # Rows that are not valid in the other column get a finite value that nobody uses.
    cdef:
        Py_ssize_t k = 0, j
        int64_t m = 0, before
        float64_t mean
    if not has_ties:
        for k in range(n):
            rank[order[k]] = <float64_t>(m + 1)
            m += other[order[k]]
        return
    while k < n:
        before = m
        j = k
        m += other[order[j]]
        j += 1
        while j < n and tie[j]:
            m += other[order[j]]
            j += 1
        # the mean of before + 1, ..., m is exact
        mean = <float64_t>(before + 1 + m) * 0.5
        while k < j:
            rank[order[k]] = mean
            k += 1


cdef float64_t spearman_result(float64_t sumx, float64_t sumxx, float64_t sumyy,
                               int64_t nobs, int64_t minp) noexcept nogil:
    cdef float64_t divisor = sqrt(sumxx * sumyy)
    return sumx / divisor if nobs >= minp and divisor != 0 else NaN


cdef float64_t spearman_pair(const float64_t* rx, const float64_t* ry, const uint8_t* mx, const uint8_t* my,
                             Py_ssize_t N, int64_t nobs, int64_t minp) noexcept nogil:
    cdef:
        Py_ssize_t i
        float64_t vx, vy, ok, sumx = 0, sumxx = 0, sumyy = 0, mean = (nobs + 1) / 2.
    for i in range(N):
        # a row that is not valid in both columns adds zeros
        ok = <float64_t>(mx[i] & my[i])
        vx = (rx[i] - mean) * ok
        vy = (ry[i] - mean) * ok
        sumx += vx * vy
        sumxx += vx * vx
        sumyy += vy * vy
    return spearman_result(sumx, sumxx, sumyy, nobs, minp)


cdef void spearman_shared(const float64_t* ranks, const uint8_t* mx, const uint8_t* my, Py_ssize_t N,
                          const intp_t* a, Py_ssize_t na, const intp_t* b, Py_ssize_t nb, float64_t* work,
                          float64_t[:, ::1] result, int64_t minp) noexcept nogil:
    # All pairs of a column in a with a column in b, or all pairs within a if nb == 0, over the rows in mx and my.
    # ranks has one column for each of a, then for each of b.
    cdef:
        Py_ssize_t K = na + nb, first = na if nb else 0, m = nb if nb else na, i = 0, n, k, p
        const intp_t* other = b if nb else a
        int64_t nobs = 0
        float64_t* ssq = work
        float64_t* v = work + K
        float64_t* c = v + CORR_ROWS * K
        float64_t* row
        float64_t mean
    for i in range(N):
        nobs += mx[i] & my[i]
    mean = (nobs + 1) / 2.
    for k in range(K):
        ssq[k] = 0
    for k in range(na * m):
        c[k] = 0
    i = 0
    while i < N:
        n = 0
        while n < CORR_ROWS and i < N:
            if mx[i] and my[i]:
                row = v + n * K
                for k in range(K):
                    row[k] = ranks[k * N + i] - mean
                for k in range(K):
                    ssq[k] = ssq[k] + row[k] * row[k]
                n += 1
            i += 1
        for p in range(na):
            corr_cross(c + p * m, v + first, v + p, K, n, m if nb else p + 1)
    for p in range(na):
        for k in range(m if nb else p + 1):
            result[a[p], other[k]] = result[other[k], a[p]] = spearman_result(
                c[p * m + k], ssq[p], ssq[first + k], nobs, minp)


def nancorr_spearman(const float64_t[:, :] mat, Py_ssize_t minp=1):
    cdef:
        Py_ssize_t N, K, x, y, i, u, w, s, groups
        int64_t nobs
        bint finite, same
        float64_t[:, ::1] result
        float64_t[::1, :] ranked, scratch
        intp_t[::1, :] order
        uint8_t[::1, :] tie
        const uint8_t[::1, :] mask
        const intp_t[::1] cols, start
        intp_t[::1] n
        bint[::1] has_ties
        float64_t[::1] work
        const intp_t* a
        const intp_t* b
        Py_ssize_t na, nb

    N, K = (<object>mat).shape
    # Handle the edge case where we know all results will be nan
    if N < minp:
        return np.full((K, K), np.nan, dtype=np.float64)
    result = np.empty((K, K), dtype=np.float64)
    if N == 0 or K == 0:
        result[:] = NaN
        return result.base
    valid = np.isfinite(mat)
    finite = valid.all()
    mask = np.asfortranarray(valid).view(np.uint8)
    # One sort per column. The ranks do not depend on the order of equal values.
    order = np.argsort(np.asfortranarray(mat), axis=0).copy(order="F")
    ranked = np.empty((N, K), dtype=np.float64, order="F")
    tie = np.empty((N, K), dtype=np.uint8, order="F")
    n = np.empty(K, dtype=np.intp)
    has_ties = np.empty(K, dtype=np.intc)
    cols, start = corr_groups(valid, finite, N * K * (K + 1) // 2 < CORR_SMALL_MASKED, SPEARMAN_GROUP)
    groups = start.shape[0] - 1
    scratch = np.zeros((N, max(K, 2)), order="F")
    work = np.empty(K * (K + CORR_ROWS + 1))
    with nogil:
        for x in range(K):
            n[x] = spearman_rank(mat, &mask[0, x], x, &order[0, x], &ranked[0, x], &tie[0, x], &has_ties[x])
        for u in range(groups):
            a = &cols[start[u]]
            na = start[u + 1] - start[u]
            # Columns that miss the same rows keep their ranks
            for x in range(na):
                scratch[:, x] = ranked[:, a[x]]
            spearman_shared(&scratch[0, 0], &mask[0, a[0]], &mask[0, a[0]], N, a, na, NULL, 0, &work[0], result, minp)
            # The other pairs rank the rows that both columns have
            for s in range(u + K - start[groups]):
                if s < u:
                    b = &cols[start[s]]
                    nb = start[s + 1] - start[s]
                else:
                    b = &cols[start[groups] + s - u]
                    nb = 1
                for w in range(na):
                    x = a[w]
                    spearman_rerank(&order[0, x], n[x], &tie[0, x], has_ties[x], &mask[0, b[0]], &scratch[0, w])
                for w in range(nb):
                    x = b[w]
                    spearman_rerank(&order[0, x], n[x], &tie[0, x], has_ties[x], &mask[0, a[0]], &scratch[0, na + w])
                spearman_shared(&scratch[0, 0], &mask[0, a[0]], &mask[0, b[0]], N, a, na, b, nb, &work[0], result, minp)
        for u in range(start[groups], K):
            x = cols[u]
            for w in range(start[groups], u + 1):
                y = cols[w]
                nobs = 0
                same = True
                for i in range(N):
                    nobs += mask[i, x] & mask[i, y]
                    same &= mask[i, x] == mask[i, y]
                if same:
                    result[x, y] = result[y, x] = spearman_pair(
                        &ranked[0, x], &ranked[0, y], &mask[0, x], &mask[0, y], N, nobs, minp)
                elif nobs < minp:
                    result[x, y] = result[y, x] = NaN
                else:
                    spearman_rerank(&order[0, x], n[x], &tie[0, x], has_ties[x], &mask[0, y], &scratch[0, 0])
                    spearman_rerank(&order[0, y], n[y], &tie[0, y], has_ties[y], &mask[0, x], &scratch[0, 1])
                    result[x, y] = result[y, x] = spearman_pair(
                        &scratch[0, 0], &scratch[0, 1], &mask[0, x], &mask[0, y], N, nobs, minp)
    return result.base
