// Calls Lean's runtime: declared, and even listed as a platform function, it is still Lean's.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#endif

void lean_inc(void *o);
void retain(void *o);

void retain(void *o) { lean_inc(o); }
