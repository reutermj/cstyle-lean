// Calls a function that is neither defined here nor a platform function.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#endif

uint32_t helper(uint32_t x);
uint32_t twice(uint32_t x);

uint32_t twice(uint32_t x) { return helper(x) + 1; }
