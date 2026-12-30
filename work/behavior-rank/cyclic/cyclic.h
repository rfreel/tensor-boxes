#ifndef BEHAVIOR_CYCLIC_H
#define BEHAVIOR_CYCLIC_H
#include <stdint.h>
#include <stddef.h>
#define MAX_BITS 4096
#define WORDS(n) (((n) + 63u) / 64u)

/* Little-endian uint64_t limbs, zero padding, disjoint buffers.
   sensors: count * WORDS(n), g: WORDS(n+1). Returns width or -1. */
int cyclic_rank(unsigned n, size_t count, const uint64_t *sensors, uint64_t *g);
/* g must be the divisor returned above. State and label: WORDS(n) each.
   Label bits j are dot products against X^j g, not raw sensor probes. */
int cyclic_encode(unsigned n, const uint64_t *g, const uint64_t *state,
                  uint64_t *label);
#endif
