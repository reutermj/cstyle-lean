// Implementation-defined facts a compiler fixes at compile time: sizes, signedness, layout,
// character constants and where __attribute__((packed)) takes effect. Only freestanding headers
// are used, so Clang can compile it for targets this machine cannot run; run.sh reads the
// values from the compiled `facts` array. See README.md.
#include <stddef.h>
#include <stdint.h>

enum small { SMALL_A, SMALL_B };
enum negative { NEGATIVE_A = -1, NEGATIVE_B };
struct plain_bits { int x : 3; };
// Bit fields from the lowest bit up; one that would cross its type's unit starts the next.
struct cross { uint8_t a : 6; uint8_t b : 4; };
struct mixed { uint8_t a : 4; uint16_t b : 12; };
struct base { char c; int32_t i; };
struct __attribute__((packed)) packed_before { char c; int32_t i; };
struct packed_after { char c; int32_t i; } __attribute__((packed));
typedef struct { char c; int32_t i; } __attribute__((packed)) packed_typedef_body;
typedef struct { char c; int32_t i; } packed_typedef_name __attribute__((packed));
struct __attribute__((packed)) packed_bits { uint8_t a : 6; uint8_t b : 4; };
// A bit field narrower than int, of a type wider than int: whether it is promoted to int.
struct wide_bits { uint64_t a : 3; };

#pragma GCC diagnostic ignored "-Wmultichar"
#pragma clang diagnostic ignored "-Wmultichar"
#pragma clang diagnostic ignored "-Wfour-char-constants"
#define FACT(e) (long long)(e)
// Names, in order, are in run.sh.
const long long facts[] = {
  FACT(sizeof(char)), FACT(sizeof(short)), FACT(sizeof(int)), FACT(sizeof(long)),
  FACT(sizeof(long long)), FACT(sizeof(void *)), FACT(sizeof(size_t)),
  FACT((char)-1 < 0),
  FACT(sizeof(enum small)), FACT((enum small)-1 < 0), FACT((enum negative)-1 < 0),
  FACT(sizeof(struct plain_bits)), FACT(sizeof(struct cross)), FACT(sizeof(struct mixed)),
  FACT(sizeof(struct base)), FACT(sizeof(struct packed_before)), FACT(sizeof(struct packed_after)),
  FACT(sizeof(packed_typedef_body)), FACT(sizeof(packed_typedef_name)),
  FACT(sizeof(struct packed_bits)),
  FACT('ab'), FACT('\xff'), FACT(sizeof("\xff")),
  FACT(sizeof(((struct wide_bits){0}).a - 1)),
};
