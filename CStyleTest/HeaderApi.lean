module

public import CStyle

/-! An API whose C header `c_header%` generates (see CStyleTest/Headers.lean): its exports use
structs, enums, typedefs and an incomplete struct. -/

open CStyle.Ext.Api

typedef struct {
  int32_t x;
  int32_t y;
} hd_point;

struct hd_rect {
  hd_point min;
  hd_point max;
};

-- Another name for `struct hd_rect`: the header declares the struct first.
typedef struct hd_rect hd_box;

typedef enum { HD_RED, HD_GREEN = 4, HD_BLUE } hd_color;

enum hd_shape { HD_SQUARE = 1 << 2, HD_CIRCLE };

typedef uint32_t hd_flags;

-- Constants of a type the header declares: in it, by value.
const hd_flags HD_ALL = 0xff;
const hd_flags HD_NONE = 0;

-- Of a type it does not declare: not in it.
const uint32_t HD_LIMIT = 4;

struct hd_ctx;

struct hd_wire {
  uint8_t kind;
  uint32_t len;
} __attribute__((packed));

typedef struct {
  hd_color color;
  uint16_t width : 4;
} hd_pen;

-- Declared but used by no export: not in the header.
typedef struct {
  uint8_t unused;
} hd_private;

export bool hd_contains(const struct hd_rect *r, hd_point p) {
  return r->min.x <= p.x && p.x < r->max.x && r->min.y <= p.y && p.y < r->max.y;
}

export hd_box hd_grow(hd_box b, int32_t by) {
  b.min.x -= by;
  b.min.y -= by;
  b.max.x += by;
  b.max.y += by;
  return b;
}

export hd_color hd_mix(hd_color a, enum hd_shape s, hd_flags f) {
  if (f == 0) return a;
  return s == HD_SQUARE ? HD_GREEN : HD_BLUE;
}

export void hd_open(struct hd_ctx *ctx, const hd_pen *pen, struct hd_wire *w);

-- `char` is spelled `int8_t`, as the core reads it: C's `char` is unsigned in the kernel and on
-- ARM64 Linux.
export char hd_initial(const char name[], size_t n, char fallback) {
  return n == 0 ? fallback : name[0];
}

-- Not exported: not in the header.
uint32_t hd_helper(hd_private p) {
  return (uint32_t)p.unused;
}
