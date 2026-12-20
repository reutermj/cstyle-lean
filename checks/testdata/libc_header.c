// Includes a header only a libc has: a freestanding target has no <stdio.h>.
#include <stdint.h>
#include <stdio.h>

uint32_t answer(void);

uint32_t answer(void) { return 42; }
