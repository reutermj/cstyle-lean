// Divides 128-bit integers, which compilers do with a call to their runtime library.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#endif

uint64_t quotient(uint64_t hi, uint64_t lo, uint64_t d);

uint64_t quotient(uint64_t hi, uint64_t lo, uint64_t d) {
  unsigned __int128 n = ((unsigned __int128)hi << 64) | lo;
  return (uint64_t)(n / d);
}
