// Uses ssize_t, which is POSIX's, from <sys/types.h>: a hosted target has it, a freestanding one
// stops with the printer's error.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#if __STDC_HOSTED__
#include <sys/types.h>
#else
#error "ssize_t is POSIX's, from <sys/types.h>, which a freestanding target does not have"
#endif
#endif

ssize_t back(ssize_t n);

ssize_t back(ssize_t n) { return n - 1; }
