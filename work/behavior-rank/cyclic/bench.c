#define _POSIX_C_SOURCE 200809L
#include "cyclic.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t word;
enum { LIMIT = 1024, BATCH = 24, W = WORDS(LIMIT) };
static word basis[LIMIT * W], inputs[BATCH][4*W], states[BATCH][W];
static word generators[BATCH][W+1];
static volatile word sink;
static word seed = UINT64_C(0x5d30a64a222baa79);

static word sample(void) {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
}

static word top(unsigned n) {
    return UINT64_MAX >> ((64 - n % 64) % 64);
}

/* Same width problem. Generate rotated rows on demand and insert by
   leading pivot, short circuit at full rank. No matrix of all probes. */
static int eliminate(unsigned n, unsigned count, const word *src) {
    unsigned w = WORDS(n), rank = 0;
    word row[W], v[W];
    memset(basis, 0, n*w*sizeof(word));
    for (unsigned i = 0; i < count; ++i) {
        memcpy(row, src+i*w, w*sizeof(word));
        for (unsigned t = 0; t < n; ++t) {
            memcpy(v, row, w*sizeof(word));
            unsigned j = w;
            while (j) {
                if (!v[j-1]) { --j; continue; }
                unsigned p = j*64 - 1 - __builtin_clzll(v[j-1]);
                word *b = basis+p*w;
                if (!b[j-1]) {
                    memcpy(b, v, j*sizeof(word));
                    if (++rank == n) return (int)n;
                    break;
                }
                for (unsigned h = 0; h < j; ++h) v[h] ^= b[h];
            }
            word carry = row[w-1] >> ((n-1)%64);
            for (unsigned h = 0; h < w; ++h) {
                word next = row[h] >> 63;
                row[h] = (row[h] << 1) | carry;
                carry = next;
            }
            row[w-1] &= top(n);
        }
    }
    return (int)rank;
}

static void prepare(unsigned n, unsigned m) {
    unsigned w = WORDS(n);
    for (unsigned i = 0; i < BATCH; ++i) {
        for (unsigned h = 0; h < w; ++h) states[i][h] = sample();
        states[i][w-1] &= top(n);
        for (unsigned j = 0; j < m; ++j) {
            word *p = inputs[i]+j*w;
            for (unsigned h = 0; h < w; ++h) p[h] = sample();
            p[w-1] &= top(n);
            switch (i % 4) {
                case 0: memset(p, 0, w*sizeof(word)); break;
                case 1: {
                    memset(p, 0, w*sizeof(word));
                    unsigned a = sample()%n, b = (a+n/2)%n;
                    p[a/64] |= UINT64_C(1) << (a%64);
                    p[b/64] |= UINT64_C(1) << (b%64);
                    break;
                }
                case 2: break;
                case 3: if (j) memcpy(p, inputs[i], w*sizeof(word)); break;
            }
        }
        int k = cyclic_rank(n, m, inputs[i], generators[i]);
        if (k < 0 || k != eliminate(n, m, inputs[i])) abort();
    }
}

static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) abort();
    return t.tv_sec + t.tv_nsec * 1e-9;
}

static double run(unsigned n, unsigned m, int mode, unsigned repeats) {
    word buf[W+1], sum = 0;
    double start = now();
    for (unsigned z = 0; z < repeats; ++z) {
        for (unsigned i = 0; i < BATCH; ++i) {
            if (mode == 0) sum += cyclic_rank(n, m, inputs[i], buf);
            else if (mode == 1) sum += eliminate(n, m, inputs[i]);
            else {
                sum += cyclic_encode(n, generators[i], states[i], buf);
                sum += buf[0];
            }
        }
    }
    sink = sum;
    return (now()-start)*1e9/(BATCH*repeats);
}

int main(void) {
    unsigned sizes[] = {32,120,256,512,1024};
    puts("n,sensors,trial,gcd_ns,elimination_ns,encode_ns");
    for (unsigned j = 0; j < sizeof sizes/sizeof *sizes; ++j) {
        unsigned n = sizes[j];
        for (unsigned m = 1; m <= 4; m *= 4) {
            prepare(n, m);
            unsigned reps[3] = {1,1,1};
            for (int f = 0; f < 3; ++f)
                while (run(n,m,f,reps[f])*BATCH*reps[f] < 3000000)
                    reps[f] *= 2;
            for (int r = 0; r < 7; ++r) {
                double t[3];
                for (int i = 0; i < 2; ++i) {
                    int f = i ^ (r%2);
                    t[f] = run(n,m,f,reps[f]);
                }
                t[2] = run(n,m,2,reps[2]);
                printf("%u,%u,%d,%.3f,%.3f,%.3f\n", n,m,r+1,t[0],t[1],t[2]);
            }
        }
    }
    return 0;
}
