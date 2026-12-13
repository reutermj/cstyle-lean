// The platform `CStyleTest.Implements` calls: a driver whose devices have two cores each,
// numbered from 5, where the model numbers them from 0, so a test can tell which one ran.
#include <stdint.h>

static uint32_t reserved[2];

int32_t nh_drv_reserve(int32_t fd, uint32_t *slot) {
  if (fd < 0 || fd >= 2 || reserved[fd] >= 2) return -1;
  *slot = 5 + reserved[fd]++;
  return 0;
}

uint32_t nh_drv_free(int32_t fd) {
  if (fd < 0 || fd >= 2) return 0;
  return 2 - reserved[fd];
}
