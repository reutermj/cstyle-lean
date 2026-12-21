// Calls bcmp and __stack_chk_fail, which hosted compilers call themselves: Clang makes bcmp of a
// memcmp compared with 0, and the stack protector calls __stack_chk_fail. Called here directly, so
// the object needs them with any compiler and any flags.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#endif

int bcmp(const void *a, const void *b, size_t n);
void __stack_chk_fail(void);
void check_same(const uint64_t *a, const uint64_t *b);

void check_same(const uint64_t *a, const uint64_t *b) {
  if (bcmp(a, b, 8 * sizeof(uint64_t)) != 0) __stack_chk_fail();
}
