/* Enumerate the composition permutation for the backward pair (p,1-p).
   An H-bit integer, H=p-1, marks the partial sums at bit positions sum-1.
   The highest bit is always 1. No prefix of the greedy sequence is stored.

   Example: clang -O3 -o orbits checks/orbits.c
            ./orbits 2 3 4 5 8 9 27
   Build with -DINVERSE to traverse the cycle in the opposite direction,
   with the bit order reversed. This provides a numerical cross-check.
   The optional NO_HEADERS macro is for the minimal Windows Lean toolchain.
*/
#ifdef NO_HEADERS
extern int printf(const char *, ...);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long U;

static unsigned first(U n) {
#if defined(__clang__) || defined(__GNUC__)
    return (unsigned)__builtin_ctzll(n) + 1;
#else
    unsigned x = 1;
    while (!(n & 1)) { ++x; n >>= 1; }
    return x;
#endif
}

static int cycle(unsigned p) {
    if (p < 2 || p > 57) return 2;
    const unsigned h = p - 1;
    const U single = 1ULL << (h - 1), ones = (1ULL << h) - 1;
    U steps = 1, span = 2*h + 1;
#ifdef INVERSE
    /* The rightmost part is at the low end. Read y trailing separators,
       then x zero bits. The sentinel also handles an empty middle word. */
    U z = 1;
    while (z != ones) {
        unsigned y = first(~z) - 1;
        unsigned x = first((z | (1ULL << h)) >> y) - 1;
        span += x+y;
        z = (z >> (x+y)) | (1ULL << (h-x)) | (1ULL << (h-x-y));
        if (++steps > single) return 3;
    }
#else
    U z = ones;
    /* The singleton -> ones transition is already counted. */
    while (z != single) {
        unsigned x = first(z);
        U rest = z >> x;
        unsigned y = first(rest);
        span += x+y;
        z = (rest >> y) | (ones ^ ((1ULL << (h-y))-1));
        if (++steps > single) return 3;
    }
#endif
    return printf("%u,%llu,%llu,%llu\n", p, steps, 2*steps, span) < 0;
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    printf("p,orbit,gap_period,span\n");
    for (int i=1; i<argc; ++i) {
        int rc = cycle((unsigned)atoi(argv[i]));
        if (rc) return rc;
    }
    return 0;
}
