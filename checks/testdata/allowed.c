// Calls a platform function, and copies a struct, which compilers do with memcpy.
#ifdef __KERNEL__
#include <linux/types.h>
#else
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#endif

struct big { uint64_t words[64]; };

uint32_t plat_read(uint32_t fd);
void copy_big(struct big *dst, const struct big *src);
uint32_t read_twice(uint32_t fd);

void copy_big(struct big *dst, const struct big *src) { *dst = *src; }

uint32_t read_twice(uint32_t fd) { return plat_read(fd) + plat_read(fd); }
