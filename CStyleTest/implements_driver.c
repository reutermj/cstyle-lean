// The platform `CStyleTest.Implements` calls: a driver whose devices have two cores each,
// numbered from 5, where the model numbers them from 0, so a test can tell which one ran.
#include <stdbool.h>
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

// The calls taking and returning structs, which count themselves, as their model `nh_bus` does.
typedef struct { int32_t x; int32_t y; } nh_pt;
typedef struct { uint32_t r[3]; bool dirty; } nh_regs;
typedef struct { uint8_t data[300]; } nh_page;
typedef struct { nh_pt at; uint64_t base; bool ro; } nh_view;

uint32_t nh_drv_calls;

nh_pt nh_drv_add(nh_pt a, nh_pt *b) {
  nh_drv_calls++;
  b->x += a.x;
  b->y += a.y;
  return (nh_pt){.x = a.y, .y = a.x};
}

nh_regs nh_drv_bump(nh_regs a, nh_regs *b) {
  nh_drv_calls++;
  b->r[2] += a.r[0];
  b->dirty = true;
  a.r[1] += 1;
  return a;
}

nh_page nh_drv_fill(nh_page a, uint8_t v, nh_page *b) {
  nh_drv_calls++;
  b->data[299] = a.data[0] + v;
  a.data[150] = v;
  return a;
}

nh_view nh_drv_shift(nh_view a, nh_view *b) {
  nh_drv_calls++;
  b->at.x += a.at.x;
  b->base = a.base + 1;
  a.ro = true;
  return a;
}
