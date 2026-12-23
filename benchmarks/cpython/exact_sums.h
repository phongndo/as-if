/* The C code that statistics.patch adds to CPython's _statistics module.
   tests/kernels/python_statistics.py checks that both hold the same lines. */

/* Exact sums of x and x*x.

   In units of 2**-1074 every finite float is an integer m * 2**k with
   m < 2**53 and 0 <= k <= 2045, and an int is one with k == 1074.  With
   k == 32*b + s, the number m * 2**s has three digits of 32 bits, which are
   added to columns b to b+2.  The digits of its square, in units of 2**-2148,
   are added to columns 2*b to 2*b+5.  A term adds less than 5 * 2**32 to a
   column, so that the columns take 2**29 terms between carries. */

#define SUM_COLUMNS     68      /* 2046 + 64 + 63 bits */
#define SQUARE_COLUMNS  136     /* twice that */
#define CARRY_INTERVAL  ((Py_ssize_t)1 << 29)

#define LOW(p)   ((p) & 0xffffffff)
#define HIGH(p)  ((p) >> 32)

typedef struct {
    int floats;                         /* true if there is a float */
    uint64_t sum[2][SUM_COLUMNS];       /* positive and negative terms */
    uint64_t squares[SQUARE_COLUMNS];
} exact_sums;

static void
carry(uint64_t *columns, int n)
{
    for (int i = 0; i < n - 1; i++) {
        columns[i + 1] += HIGH(columns[i]);
        columns[i] = LOW(columns[i]);
    }
}

static void
carry_all(exact_sums *sums, int squares)
{
    carry(sums->sum[0], SUM_COLUMNS);
    carry(sums->sum[1], SUM_COLUMNS);
    if (squares) {
        carry(sums->squares, SQUARE_COLUMNS);
    }
}

/* Return 0 if an item is not a finite float or an int of 64 bits. */
static int
add_items(exact_sums *sums, PyObject **items, Py_ssize_t n, int squares)
{
    for (Py_ssize_t i = 0; i < n; i++) {
        uint64_t m;
        unsigned int k, negative;

        if (PyFloat_CheckExact(items[i])) {
            double x = PyFloat_AS_DOUBLE(items[i]);
            memcpy(&m, &x, sizeof(m));
            negative = (unsigned int)(m >> 63);
            k = (unsigned int)(m >> 52) & 0x7ff;
            m &= ((uint64_t)1 << 52) - 1;
            if (k == 0x7ff) {
                return 0;
            }
            if (k != 0) {
                m |= (uint64_t)1 << 52;
                k--;
            }
            sums->floats = 1;
        }
        else if (PyLong_CheckExact(items[i])) {
            int overflow;
            long long v = PyLong_AsLongLongAndOverflow(items[i], &overflow);
            if (overflow) {
                return 0;
            }
            negative = v < 0;
            m = negative ? 0 - (uint64_t)v : (uint64_t)v;
            k = 1074;
        }
        else {
            return 0;
        }

        unsigned int b = k / 32, s = k % 32;
        uint64_t low = LOW(m) << s;
        uint64_t high = (HIGH(m) << s) + HIGH(low);
        uint64_t d0 = LOW(low), d1 = LOW(high), d2 = HIGH(high);
        uint64_t *c = &sums->sum[negative][b];
        c[0] += d0;
        c[1] += d1;
        c[2] += d2;
        if (squares) {
            uint64_t p00 = d0 * d0, p01 = d0 * d1, p02 = d0 * d2;
            uint64_t p11 = d1 * d1, p12 = d1 * d2, p22 = d2 * d2;
            c = &sums->squares[2 * b];
            c[0] += LOW(p00);
            c[1] += HIGH(p00) + 2 * LOW(p01);
            c[2] += 2 * HIGH(p01) + 2 * LOW(p02) + LOW(p11);
            c[3] += 2 * HIGH(p02) + HIGH(p11) + 2 * LOW(p12);
            c[4] += 2 * HIGH(p12) + LOW(p22);
            c[5] += HIGH(p22);
        }
        if ((i + 1) % CARRY_INTERVAL == 0) {
            carry_all(sums, squares);
        }
    }
    carry_all(sums, squares);
    return 1;
}

static PyObject *
columns_as_int(const uint64_t *columns, int n)
{
    unsigned char bytes[4 * SQUARE_COLUMNS];

    while (n > 1 && columns[n - 1] == 0) {
        n--;
    }
    for (int i = 0; i < 4 * n; i++) {
        bytes[i] = (unsigned char)(columns[i / 4] >> (8 * (i % 4)));
    }
    return PyLong_FromUnsignedNativeBytes(bytes, 4 * (size_t)n,
                                          Py_ASNATIVEBYTES_LITTLE_ENDIAN);
}

static PyObject *
_statistics__exact_sums_impl(PyObject *module, PyObject *data, int squares)
{
    exact_sums sums = {0};
    Py_ssize_t n;
    int ok, z = 0;

    if (!PyList_CheckExact(data) && !PyTuple_CheckExact(data)) {
        Py_RETURN_NONE;
    }
    Py_BEGIN_CRITICAL_SECTION_SEQUENCE_FAST(data);
    n = PySequence_Fast_GET_SIZE(data);
    ok = add_items(&sums, PySequence_Fast_ITEMS(data), n, squares);
    Py_END_CRITICAL_SECTION_SEQUENCE_FAST();
    if (!ok || n == 0) {
        Py_RETURN_NONE;
    }

    /* Skip low columns that are zero, but keep e >= 0.  The squares can have
       digits below those of the sum: 2**31 + 2**31 is 2**32. */
    while (z < 33 && !sums.sum[0][z] && !sums.sum[1][z]
           && !sums.squares[2*z] && !sums.squares[2*z + 1]) {
        z++;
    }
    PyObject *sx = columns_as_int(sums.sum[0] + z, SUM_COLUMNS - z);
    PyObject *negative = columns_as_int(sums.sum[1] + z, SUM_COLUMNS - z);
    PyObject *sxx = columns_as_int(sums.squares + 2*z, SQUARE_COLUMNS - 2*z);
    PyObject *result = NULL;
    if (sx != NULL && negative != NULL && sxx != NULL) {
        Py_SETREF(sx, PyNumber_Subtract(sx, negative));
        if (sx != NULL) {
            result = Py_BuildValue("OnOOi", sums.floats ? &PyFloat_Type : &PyLong_Type,
                                   n, sx, sxx, 1074 - 32 * z);
        }
    }
    Py_XDECREF(sx);
    Py_XDECREF(negative);
    Py_XDECREF(sxx);
    return result;
}
