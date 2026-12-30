#include "cyclic.h"
#include <string.h>

typedef uint64_t word;
#define CAP WORDS(MAX_BITS + 1)

static int degree(const word *p, unsigned len) {
    while (len && !p[len - 1]) --len;
    if (!len) return -1;
    return (int)(64 * len - 1) - __builtin_clzll(p[len - 1]);
}

static int padded(const word *p, unsigned bits) {
    return bits % 64 == 0 || (p[bits / 64] >> (bits % 64)) == 0;
}

/* Precondition: degree(b) + shift fits a. */
static void cancel(word *a, const word *b, unsigned db, unsigned shift) {
    unsigned off = shift / 64, r = shift % 64;
    for (unsigned i = 0; i <= db / 64; ++i) {
        a[i + off] ^= b[i] << r;
        if (r && i + off < (db + shift) / 64)
            a[i + off + 1] ^= b[i] >> (64 - r);
    }
}

int cyclic_rank(unsigned n, size_t count, const word *sensors, word *g) {
    if (!n || n > MAX_BITS || !g || (count && !sensors)) return -1;
    unsigned w = WORDS(n), len = WORDS(n + 1);
    if (count > SIZE_MAX / sizeof(word) / w) return -1;
    word tmp[CAP], *a = g, *b = tmp;
    memset(g, 0, len * sizeof(word));
    g[0] = 1;
    g[n / 64] |= UINT64_C(1) << (n % 64);
    int da = (int)n;
    for (size_t j = 0; j < count; ++j, sensors += w) {
        if (!padded(sensors, n)) return -1;
        if (da == 0) continue;
        b[len - 1] = 0;
        memcpy(b, sensors, w * sizeof(word));
        int db = degree(b, w);
        while (db >= 0) {
            while (da >= db) {
                cancel(a, b, db, da - db);
                da = degree(a, (unsigned)da / 64 + 1);
            }
            word *p = a; a = b; b = p;
            int d = da; da = db; db = d;
        }
    }
    if (a != g) memcpy(g, a, len * sizeof(word));
    return (int)n - da;
}

int cyclic_encode(unsigned n, const word *g, const word *state, word *label) {
    if (!n || n > MAX_BITS || !g || !state || !label ||
        !padded(state, n) || !padded(g, n + 1) || !(g[0] & 1)) return -1;
    unsigned w = WORDS(n), d = degree(g, WORDS(n + 1));
    memset(label, 0, w * sizeof(word));
    for (unsigned j = 0; j < n - d; ++j) {
        unsigned r = j % 64;
        word x = 0;
        for (unsigned i = 0; i <= d / 64; ++i) {
            unsigned t = i + j / 64;
            word v = state[t] >> r;
            if (r && t + 1 < w) v |= state[t + 1] << (64 - r);
            x ^= v & g[i];
        }
        label[j / 64] |= (word)__builtin_parityll(x) << (j % 64);
    }
    return (int)(n - d);
}
